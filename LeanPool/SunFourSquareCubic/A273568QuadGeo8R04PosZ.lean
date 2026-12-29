/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.PosZ
/-- Packed bitset 0 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask0 : Nat := sunMask% [
  "55f75777777fddffdf75fdf5555577f55557f55555f55555fdfddf575555dddddd5f75755f5d55f75d55ff",
  "ffff77f7f7d555f5777f7fddddff555555g14/555555f5f546ff4c46ff4ff7ff5f77fff4f6ff46c6fff4ee",
  "fffcf6ff44feffcf4eff44ceffccffffff4fffc4fffffff6ff46ffffff46ff4457ff5d46fff4c6fff4g16/",
  "4f57ff554df45544c44f777f7f754df5444447c4d4c5f44445644555eccecf44f545ffffff4f44675f555d",
  "f64e57f464474fc4c5ffffff555fdd444cf5ff4445g12/ef444f55d57566f66666666f777f7f77fff66666",
  "76f77777667ff6666766eeeeee66f666fefeefef66666f6666f66e6ef77f7f6666e766e6ef777f7f666ef6",
  "777777g18/77f77744f46444566f5d5fff7d5df456f466fcfc75ffffff6e7766ecdcfe64546cdcdcec4f54",
  "f44f5c64f75d75f4546f445ced4f54645f5f7f4454f4455464g12/ef7465f7df75d6ffc4d6444fffdfdfff",
  "4df5ee66fec65444e645fef64544fffffff67f66cecccccf4464cf4444f64f44f66446c644cdc6f4f4d75f",
  "5dc64cf5c64544g12/ef4444d7dd5544f64444464f555f5f754ff4546646cf566464f6fc6c4744fdcece44",
  "56fcffffff5f5f754ff64cf74e4ff446474466c566ff6f555f5d4446f4555755g12/ef4644f7f777ddfddd",
  "f5f5ff55ff5f75fdfdffffffddfd5dfffdddfdfdddfdfddf55ff5ddffddd5ffffdfff7fffffdfff5fd5f75",
  "f5dd75f55d57ff5f7ff7ff55f5ddg18/ddfddde6f77fc445dfd55f5ffd4df4c44556c4fd54ffffffeff554",
  "edcfdec4f574ddddddff4574cf5574f64f74f5555fd445d5ffffffd55f5dcf65f4c44554g19/5d555ddfdf",
  "d6e666f5d5f5f7ffff74c44c6cc54446c44446c4564ecccce4c7444ccffcc6f4464ff4446fe6c44ff4646f",
  "fffff4e44445f5f5d6f4cf4ff6444g12/ef6e66dddddfffffff4fc44fffffff7fedff6fe66fcfdccf6fc44",
  "fefc56feffcefffffffcfcccf4fc56fcff44fffcecfffc44f6fe7ef4fc4ff5fdf5fffffff6ffe6g13/efc4",
  "4f5fd55fcefcedcedccfffdfdfffddfdcfdcefcfdccfffffffeefdedeeddcfcedccfcedccdcfdcffcffccd",
  "fedccdfefecfcfdcfdcedccfdfdfddcefffdg18/efdecdffdddd4fffe44f4c6f5f5f7fffffffcff466cf54",
  "646fc46f6f4764efeeee6f7464ffffff5f5575cf4564ff4c64ff64764f4fef4f54645f5f7f6f54f44f4464",
  "g14/4f66ffd575effeeeefeeeg13/efefeeeffefeefefeeefefeeeffeefeffeeeefeeeeffffffefeeeeffe",
  "eeefffeefefeeefefeeeeffffffefeefeg174/55fd55757d5fffffff755ff5dffddfd55d5d755d55f55d55",
  "fddddff55d55ffffff5ffd77dffdfdf75d55f55dd75f5dd555fd55555f5d555dff755dd5g14/5dd555dd55",
  "46f456ffffff555f5f756df6fd5557c4545666767f64f556ecedde5c547effffffff55775f4476fffffff6",
  "4457444ed7ffffff5f5f5f5555fff44456g12/ef44565dd55765f44fffffff55ff5f75ffff44f44fccf6cf",
  "64f44f64f54fecfccg13/4ff46ffff45ff6fc4fffffff44f4cf44f44f55ffdf44f4ff44f46g16/55f5df55",
  "f6cfef65f5fff55ffff754ff6555ff7f5dff7f55ff7644ff6ecceff445ef6cccefe4f5ef65f5ef6f7dff7f",
  "f4ff644cef74c4ef6d55fff445ef6444ef6g12/ef4ef657fff7fffffffccfcf555fff774dff455ccff4fcc",
  "fffffffe54ddfefffcf445ccfcccfcf4f4cef4f4cdff64ccff44ccf444ccf444dcfffffff555dff54fccg1",
  "3/ef4ccfffffff5cfc4f7e46cf5d5fff7d4df45c4446fc5445ffffff7ef766feefee5c544fdccdcc5f44e4",
  "5f4444ff6ee6fc4c467e66e75c44445d5f5d7e66f65e444g15/55555dd5d5g144/ccfccd44444f557f5fff",
  "ffff4544c7ffffff6444cdf4f5cffddddf445445cccccd4f5fe54f4c45fffffff4544744f4c54f4f45575f",
  "5d64f4f5f44c45g14/46c555d55554f4447f777f555f5f754df4554446fe7676744444744f44fcccce5454",
  "44decccc5f44645f44f4f64c45fccccf5444cd5f4464555f5d5444f75f4444g14/444455d755eeffeeefee",
  "eg12/eefeefefefffeeeeeeeffffffeeeeeefeffeeefeeeeefeefeefefeefeefeeffeeeeeefeefeeeeffff",
  "ffffeeeffeg18/efeeeeffffffccfccc44464f555f5ffdcffc644f47c554546544f566f766eeeeee447444",
  "ffffff5f7575dfccccf64c44f644ff4644c5644444555f5d444ef65ff444g12/ef454477f777e4fff4ffff",
  "fff55ffff54g10/efffee4cff4e66ff6eccffef45ff4eecffcef4ff4g13/66ff6eccffdfffffff55ffde66",
  "ff6g20/cffcffffff55fffdcccfef5f5f7ffdcffccccfcec45fff644ffc66ef6efccfce445f5cffffff4f6",
  "f6e5fff4cf64f4cf44f4ef44fcd4c4f4cf55f5d644ffc444f4eg12/ef4f4f55df5g145/46f464cccdef5f5",
  "f7f754df444c4f6ffffff644ff4654d6feeecfe445464fcdcec5fd5f5fffffff64e65f7f77f5444fdfffff",
  "fd55f7d6444f444446cg12/ef4465ffffff"]

/-- Packed bitset 1 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask1 : Nat := sunMask% [
  "55f55577777fdddfdf75fdf5555557d55555755555755555fdfddf555555dddddd5f55755f5555f75d55ff",
  "ffff77f7f75555f5777f7fddddff555555g14/555555d5f546ff4446ff4ff7ff5f77fff4f6ff46c6fff4ee",
  "fffcf6ff44eeffcf46ff44ceffccffffff4fff44fffffff6ff46ffffff46ff4457ff5d46fff446fff4g12/",
  "efff4f57ff5544f44544444f777f7f754df5444447c45445f44445644545eccccf44f445ffffff4f44655f",
  "5555f64c45f444474f44c5ffffff555f5d4444f5ff4445g12/ef444f55d55566f66666666f777f7f77fff6",
  "666666f77777666ff6666766eeeeee66f666eeeeef6f66666f6666f66e66f77f776666e766666f777f7f66",
  "66f6777777g18/77f77744f46444546f555fff755df444f466f4f464ffffff667766ecdcee445464ccdcec",
  "4f54f44f5464f75d75f4546f4454e54f54645f5f7d4454f4445464g12/ef5464f5df75c6ff44c6444fdfdf",
  "dff74df4e666f6c65444e644f4e64544ffffffe67f66cecccccf4464cf4444f64f44f64446c644c5c6f4f4",
  "d75f5dc644f4c64444g12/ef4444d7d55544f64444464f555f5f754ff4444646cf564464f6f4644744ecce",
  "ce4456f4ffffff5f5f754ff644f64e4ff446464446c566ff6f555f5d4446f4555755g12/ef464477f777dd",
  "fdddf5f5ff55ff5f75fdfdffffffd5f55dfffdddfdfdddfdfddf55ff5ddffddd5ffffd7ff77ffffdfdf5f5",
  "5f55f5dd55f55d55ff5d7ff7ff55f55dg18/ddfddde6f77fc4455fd55f5ff54df4c44556c4f554ffffffef",
  "f554eccfdec4f554ddddddff4574cf4554f64d54f55557c445d5ffffffd55f5dcf45f4c44554g19/5d555d",
  "dfdfd6e666f5d5f5f7ffff64c4446cc54446c44446c4544ecccce4c5444ccffcc4f4464ff4444fe4c44ff4",
  "446ffffff4c44445f5f5d4f44f4fc4444g12/ef6666dddddfffffff4fc44fffffff7fcdff6fe66fcfdccf6",
  "fc44f6fc54feffccfffffffcfcccf4fc46f4ff44fffcccfffc44f6fe6ef4fc4ff5fdf5fffffff6ff66g13/",
  "efc44f5fd55fcefccdcedccfdfdfdfffddfdcedccfcfdccfffffffeeddcdeedccfcedccdcedccdcfdcffcf",
  "dccdfedccdfefccfcedcfdcedccddfdfddcefffdg18/efdccdffdddd4fff644f446f5f5f7fffffff4ff466",
  "cf54646f446f6f4564efeeee4f5464ffffff5f55754f4464ff4c64ff44664f4fef4f44645f5f7d4f44f44f",
  "4464g12/ef4f64ffd575effeeeefeeeg13/efefeeeffeeeefefeeefefeeefeeefeffeeeefeeeeffffffefe",
  "eeeffeeeefffeefefeeefefeeeeffffffefeefeg174/55fd55555d5fffffff755df5ddfddfd55d55755d55",
  "755d55fddddff55d55ffffff5ffd75dffdddf75d55f55d575f5dd555fd55555f5d555dff555d55g14/5d55",
  "55dd5544f456ffffff555f5f754df6f55557c4545666667f64f556ecccde445456ffffffff55774f4456ff",
  "fffff444564444d7ffffff5f5f5f5555f7f44456g12/ef445655d55744f44fffffff55ff5f75ffff44f44f",
  "c4f44f64f44f64f54fecfccg13/4ff46ffff44ff6fc4fffffff44f4cf44f44f55ff5f44f4ff44f44g16/55",
  "f55f55f44fef65f5fff55ffff754ff6555ff7d55ff7755ff7644ff6ecceff445ef6cccefe4f4ef64f4ef6f",
  "75ff7ff4ff6444ef7444ef6555fff444ef6444ef6g12/ef4ef655fff7fffffffccfcf555fff754dff444cc",
  "ff4fccfffffff644dcfefffcf445ccfcccfcf4f4cef4f4ccff64ccff44ccf444ccf444ccfffffff555dff4",
  "4fccg13/ef4ccfffffff5cf44f5c444f5d5fff7d4df45c4446dc5444ffffff7ef766feeeee5c544fdccccc",
  "5f44645f4444ff6e66fc44467e66e75c44445d5f5d7e66f65c444g15/55555dd555g144/ccfccd44444f55",
  "5f5fffffff444447ffffff644445f4f54ffddddf445445cccccd4f4f654f4445fffffff4444744f4c54f4f",
  "45555f5d44f4f5f44445g12/ef444555d55554f44477777f555f5f754df4544446f67666744444744f44fc",
  "ccce545444dccccc5f44645f44f4f64c44fcccce5444c55f4444555f5d5444f45f4444g14/444455d555ee",
  "feeeefeeefffffffffeffeefeefeeefeeeeeeeeeffffffeeeeeeeefeeeeeeeeeefeefeefeeeefeeeeeffee",
  "eeeefeefeeeeefffffffeeeffeg18/efeeeeffffffccfccc44444f555f5ffdcdfc444f46c454446444f466",
  "f766eeeeee445444ffffff5f5575cfccccf64c44f444ff4444c5444444555f5d4444f44ff444g12/ef4444",
  "77f777e4fff4fffffff55ffff54fffffffffeefffee44ff4e66ff6eccffee45ff4eccffcef4ff4g13/66ff",
  "6eccffdfffffff55ffde66ff6g18/efcffcffffff55fffdcccfcf5f5f5ffdcffccccfcec45fff644ffc666",
  "f6eeccfce445f4cffffff4f4f6c4fff4cf64f4cf44f4ef44fcd444f4cf55f5d444ffc444f4cg12/ef4f4f5",
  "5df5dg144/44f464ccccef5f5f7f754df44444f6ffffff644ff464456fecccee445464fcccec5f55f5ffff",
  "fff64c64f7f7774444e5ffffff555f7d4444f4444464g12/ef4464ffffff"]

/-- Packed bitset 2 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask2 : Nat := sunMask% [
  "fff7f7g17/7g17/5g14/dg14/dfffff5fffff7g14/dg20/dg14/d7fdg153/7f76g13/edg17/df7ffdfffef",
  "eg15/cfcdffdfdfffffeff7ffffffdfddf7g42/5fdffffff7f76g26/7f7g21/7f7ffffffefeffe6feff6ff",
  "fffefffffffff7f7g42/7ff7g25/eg30/7fddffdffffddfdffc5fdff6ffddf5ffddg10/ddg14/dfdffdg15",
  "/dffffdff7g21/dg16/ddfffff7f7g12/dfddffdfdg14/5fff5ffdfddfffffdfffffffdg11/dg20/ddfdg1",
  "91/dffffffdfffffdffdfdg15/dfffffdfffffdfffffdg14/dffffdg21/dfdg21/dg35/5ffdfddffffffff",
  "dfdg11/ddffdfd7g22/dg24/5ffffffffefeg26/effddfdffffffefeffecfffffcffffefffdfcffcffeffe",
  "dffffcg11/ddg16/effeg18/dfdg11/efffffffff7feg15/6fffffffd7g16/cdffcfcdffcfffffffdfffff",
  "c7g10/dg35/d5g14/eg47/cfddffefffffcfdg11/ddfdg12/effdg34/dffdffddfdffffffeg28/6g11/5ef",
  "fffeg29/4fffffeffffffeffffeg41/5g48/efffffefffffefefffffffffefffffffefffffffffefffffef",
  "eg195/7g31/ddg32/dfffffffdfffffdfffdfddfffffdg16/dg75/eg20/dffdfdg11/ddffcfdg23/dg21/d",
  "ffdg151/7g17/6g11/7fffff7ffffffefffffcg22/6fffff7fffffeffffffeffffeg12/effffeg23/7g20/",
  "edg35/dg14/cfefffffedg11/dg41/dg41/7g20/dff5ffffffffdffdffdg14/dfffff7g20/dg20/5g197/7",
  "g16/cg11/cg18/5ffffcg17/dg17/d7ffffddg25/6fffffffff7f6fffff6g11/efff7f7fffffeg11/6ffff",
  "f7g35/eg15/7g31/eg24/efeffeffffffeffffeefeffeffffffffeffeffeffeefffffefeg51/7g16/eg14/",
  "dff5g11/e4ffff7g12/dfdffdffddf5ffffffefdff7g11/dg26/ddfffff7f7g36/eg161/7g17/7g359/"]

/-- Packed bitset 3 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask3 : Nat := sunMask% [
  "g41/dg29/dg11/7g248/dg35/eff7g11/7g44/dg62/7g11/e6ffff6fffffeg11/7g42/7g28/eg32/dg14/e",
  "7fdff6fffff7g30/dfdg23/dff7g38/dffffffff7g14/dfffdfdg14/5g35/dg20/dg194/dffffffdg44/dg",
  "41/dg64/dg27/dfdg99/efeffeg20/cffeffffffffeg51/dfdg47/dg17/efffffffffcfffffffdfffffe7g",
  "46/d5g62/dg28/dg12/effdg41/dg37/6g11/5effffeg29/4fffffeg114/efefffffffffeg23/eg229/dg4",
  "1/dfffffffffdfdffffffdg16/dg75/eg23/dfdg15/cfdg230/7g12/efffffdg22/6fffff7fffffeffffff",
  "effffeg12/effffeg23/7g80/eg54/dg74/dffdffdg41/dg484/eg24/efeffeffffffeffffeefeffefffff",
  "fffeffefffffeefffffeg119/dg17/eg44/dfffff7g38/eg539/"]

/-- Packed bitset 4 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask4 : Nat := sunMask% [
  "g41/dg29/dfffff5fffff7g51/7fdg156/7g59/eg16/7ffffffdg47/5g11/6g26/7f7g21/7ffffffffefef",
  "feeffffefffffefffffffff7g44/7ff7g193/7g35/dg23/dg11/dg23/dg191/dffffffdg10/dg21/dg11/d",
  "g14/dffffdg21/dfdg62/dg11/dg11/dfffdg59/efeg26/eg12/efeffeg17/cffcffeffffffffcg51/dfdg",
  "11/eg35/d7g16/dg17/dfffffc7g46/d5g14/eg47/dffdg25/dg12/effdg37/dfffdfdg216/eg23/eg197/",
  "7g31/dg41/dfffffdfffdffdg22/dg75/eg25/dg11/ddffcg47/dffdg169/7g11/7g12/efffffdg22/6g18",
  "/effffeg12/effffeg23/7g57/dg77/dg62/dg14/dg17/dg26/dg20/dg319/6fffffffff7f6g17/efffff7",
  "fffffeg11/6fffff7g51/7g31/eg41/effeffeffffffffeffffffffeg108/7g35/eg50/7g578/"]

/-- Packed bitset 5 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask5 : Nat := sunMask% [
  "g41/dg29/dg47/dg14/dffdg170/eg20/7ffdg29/dfffffeg14/7g107/7g11/e6feff6fffffeg11/7g42/7",
  "g61/dfffffffffdfdffc5ffff6ffdffdg30/dfdffdg23/7g21/dg16/ddfffff7f7g14/ddffdfdg14/dfff7",
  "ffdfdffffffdg19/dg21/dg193/dg17/dg33/dg41/dg64/dfffffffffdfdg15/dfdg48/5g50/efeffeg15/",
  "dfdffcffeffffffffeg12/dg16/effeg18/dg23/7feg15/6fffffffdg21/cfcdffcg13/eg47/dg63/cfdg1",
  "1/dg11/dffdg12/effdg34/dffffffdg37/7g11/5g35/dg114/eg17/eg17/efffffeg229/dg41/dfffffff",
  "ffdfdffffffdg16/dg75/eg20/dffdg17/cfdg23/dg21/dffdg181/7fffff7ffffffefffffcg22/6g11/ef",
  "fffffeffffeg41/7g20/edg58/eg54/dg41/7g20/dg11/dffdg44/dg235/cg11/cg41/dg17/dg42/7f7fff",
  "ff7g17/7g17/7g131/eefeffeffffffffeffffffffeefffffeg85/dg33/dfdfffffdfffffffffefdg41/dd",
  "fffff7g38/eg161/7g17/7g359/"]

/-- Packed bitset 6 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask6 : Nat := sunMask% [
  "fff7f7g35/5g29/dfffff5fffff7g14/dg35/d7fdg155/77g34/7ffffffeg17/cg16/7ffffffdg47/5ffff",
  "ffff7f76g26/7f7g23/7g11/eefeffefffffefffffffff7g44/7ff7g184/dffffffff7g14/dfffdfdg14/5",
  "g35/dg23/dg191/dffffffdg10/dg27/dfffffdg14/dffffdg21/dfdg62/dg11/dg15/dfdg23/dg62/eg12",
  "/efeffeg17/cffcffeffffffffeg11/dg17/effeg18/dg13/eg11/eg23/dg21/dfeg11/dfffffeg11/dg35",
  "/d5g14/eg47/dfdg11/dg11/dffdg12/effdg34/dffffffdfdg192/eg23/eg23/eg197/7g31/dg41/dffff",
  "fffffdfddfffffdg16/dg75/eg20/dffffdg15/cfdg23/dg21/dffdg151/7g29/7fffff7ffffffefffffdg",
  "22/6fffff7fffffeffffffeffffeg41/7g21/dg50/eg20/dg41/dg473/7f6fffff6g11/efffff7g17/6fff",
  "ff7g51/7g73/eefeffeffffffffeffeffeffeefffffefeg51/7g31/dff5g11/e7ffff7g14/dg15/efdg14/",
  "dg33/7f7g36/eg539/"]

/-- Packed bitset 7 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask7 : Nat := sunMask% [
  "fff757fff7g13/5ffd577fff777ffff77fffdfdffffffffd555ffdffffff57dffdfd5ffdfd7g14/ddg18/d",
  "g15/d755g154/556g16/7dfffdffffffdffff77ffffdfefffff5fffdfffffff4fffff7ffffdffffd7fffff",
  "fdg27/ddg18/5fff75eff776fff7g16/e7f6fff7777ffff7ffffffffefff7ff777ffffffefe77eeffffeff",
  "effeffff7ffff7g44/7ff7f7g148/dfffeg14/dg41/dcfeffdffffddfffffdffffdeffffffcfffffffffdd",
  "ffffffcfffdcg18/dfffddeff7f6fff7g10/dff5fff7f7ffd7f6g17/edfd7fdffffffdfdffffffffeffcff",
  "ffff7ffcff7ffffffffdffffdffffffdfdg15/efd7f4fff7f7g23/dg11/dfffffffffdfdffffff5ffffdff",
  "fffdg21/dfffffdfffffdg14/dffffdg21/dfdffff7g19/dfdf7fffff7g19/dfffffffdg11/dg11/dfffdg",
  "23/dfdg23/df7ffffdff6fe7g14/dfd5f6ffd5f6fffffffff5f7efeffe7ff7f7ffffff6fc5feffffd6ffef",
  "dfffcf56ffffffffdddf5fffdfffffffffeffeg12/effff6dfdddfffffffffe7g22/ddg10/ddg20/5fff7f",
  "ffffdfffdfdfffcf5ffff7ffdfddff5fffdg27/c55fffffffeffdfdeg13/dffdffffffffddg20/dfdddfff",
  "ffffcfffffefffddffdffdffffdfffffffcffdg34/dfddffddddg144/eg28/efffffeg12/eg23/effffeg1",
  "8/effffeg189/d5f7g13/dffffffddfffddff7fff7g17/7g21/dfffffdfdfdffdffdffddf5g13/dfdg16/d",
  "ffffdf5feffddg21/dddg16/ddfefefffdfddg11/dffffcg11/cddfcg15/dfffffffffdfdg15/dddffffff",
  "fefffdg19/dfffdg17/dfeg17/cg15/dfffffffcfffffdfffdg37/dfffffeffff6g18/dg10/7fffff7ffff",
  "ffefffffdffff7g17/6fffff7ffffffdfffffcffffedg11/cffffeg12/effff6fffff7g27/ddffffdg11/d",
  "dg10/ddfffffffdfffffefffdg10/ddg43/effddg15/eg11/dfffffefffffddg16/efffdfdddfffdfffdfc",
  "fffffcfdg21/cfdg13/dfcfdg15/dddg298/754fff7g10/dff7fffddefff776g17/effd575ffdffcfff57d",
  "ffcff4ffefd5ffcddg17/ddg10/dg15/e57fffdf5deg25/effeg35/eefeffeffeffffffffeffeffeefffff",
  "efeg35/effefffffffffddd6ff7g13/dffff57g11/7g11/e7fff55ffffff5fff7fffffddffffd4ffffffef",
  "fdffeffdde5ffffdg33/7f7g20/dg41/dg71/cg441/"]

/-- Packed bitset 8 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask8 : Nat := sunMask% [
  "fffff7g23/7g11/7g17/7g11/dfffff5fffff7g14/ddg37/dg154/5f6g33/77ffffdg19/efffff7ffffdff",
  "fff7ffffffdg47/5fff7ffff776fff7g16/effefff777g14/effffff77fffffffefe77feffffeffeg60/7g",
  "229/dg12/dg10/dg10/ddg22/dffffff6g17/7fffff7fffff6g17/edg22/effeg21/dffffdffffffdfdg17",
  "/dffffffff7g47/dffffffdg10/dg21/dg26/dffffdg28/7g69/dg11/dfffdg23/dg25/df7fffffff6feg2",
  "0/efffffeg12/efeffe7g16/effffdfffffdfffcf5g13/dg35/dfdg12/7g34/dg31/dfffdfdfffcf5fffff",
  "ffdfddff5g31/d55g13/eg89/eg220/efffffeg12/eg23/eg23/effffeg190/5f7g33/7g39/dfffffffdfd",
  "ffdffffffff5g13/dfdg21/dfdffffddg41/dfefeg23/cg11/cdffcg27/dg29/dg41/dg35/dg17/dg48/6g",
  "29/7fffff7g12/dffff7g17/6g12/dfffffcffffedg11/cffffeg23/7g46/dg10/ddg13/eg62/dg62/dfdg",
  "41/dg15/dfdg18/dg305/7g13/7fffffefff7f6g17/effd577ffdffcfff77fffcff4ffffd5g23/dg10/dg1",
  "6/57fffdf5g27/eg38/effeffeg14/effeffffffffeg48/ddf6ff7g48/dg31/efffffeffddf5g38/7g578/"]

/-- Packed bitset 9 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask9 : Nat := sunMask% [
  "fffff7g20/dff7fffff7fffff7fffffdg14/dffffffdfffffff5fffff7g14/ddg37/dg156/6g16/7dg10/d",
  "fffff7g24/efffff7ffffdfffff7g35/dg18/dffffffff7f7fff7g23/7f77ffff7g27/7g71/7g154/eg56/",
  "defeffdfffffdfffffdg23/dffffffeffffcg24/effff6g17/7fffff7g23/eg14/dg33/dffffdffffffffd",
  "g17/dg56/dg17/dg21/dfffffdg25/dg48/dfdg47/dg11/dfffdg59/6g17/dg77/dg35/dg49/dg51/dfddf",
  "f5g31/ddffffffffefffffeg89/eg220/efffffeg258/7g20/dffffffff7g53/dffdffffffff5g13/dg18/",
  "dffffffffeffdg22/ddg20/efeg23/cg12/dffdg77/dg65/dg47/dg10/6g18/dg10/7fffff7g35/6g12/dg",
  "10/edg11/effffeg51/dfffffdg38/eg62/dg16/eg17/eg23/eg11/dg11/cg41/eg18/dg299/7f5fff7g13",
  "/7fffffffff7f7g26/dffffff5fdffcff5fffff5ffcdg19/dg27/5g34/effeg35/effeffeg14/effefffff",
  "fffeg51/eg83/effdffefffffdg617/"]

/-- Packed bitset 10 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask10 : Nat := sunMask% [
  "fff7f7fff7g13/7ffd5f7fff7f7fffff7g27/5fffffff5fffff7g14/dg35/d7fdg155/77g16/7dg16/7fff",
  "fffeg17/4fffff7ffffdfffff7g54/5ffff5fff7f7fff7g16/e7fefff7f77ffff7ffffffffeffffff7f7ff",
  "ffffefe7feeffffefffffefffffffff7g44/7ff7g293/7f7fff7g13/7fff7f7fff7g19/edfd7g19/eg12/e",
  "ff7g13/dffffffdfdg17/d7fdfff7f7g47/dffffff5g10/dg21/dfffffdfffffdg14/dffffdg21/dg26/dg",
  "37/dg11/dg15/dg25/dg33/6feg15/dfdg21/efefff7g31/cg11/dg39/dg13/e7g34/dg21/5g19/cffffff",
  "7ffdfddg34/d5g11/dffeg50/dg25/dg12/cffdg37/dfffdfdg173/efffffeg12/eg23/eg23/effffeg189",
  "/dff7g20/dg58/dfffdffdffdffdg16/dg30/dg22/ddg20/efefffdfddg11/dffffcg11/cdffcg25/dg176",
  "/7g18/dg10/7fffff7ffffffefffffdg22/6fffff7g12/effffeg41/7g27/dg29/dg14/eg62/dg443/7fff",
  "ff7g13/7fffdfefff7f6g17/effd5f7ffdffcfff7ffffcff4fffff5ffcg20/dg27/5fffffffdg65/eefeff",
  "eg14/effeefffffefeg48/dff6ff7g19/7g11/7g11/e7ffff7g39/dfffffffdg33/7f7g576/"]

/-- Packed bitset 11 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask11 : Nat := sunMask% [
  "fff7f7g17/dffdff7fff7f7fffff7g15/dg11/5ffffdff5fffff7g14/dg36/7fdg155/76g16/7dg10/dfff",
  "ff7g24/4fffff7ffffdfffff7g35/dg18/dffffdfff7f7fff7g23/7f77g32/7g71/7g295/7g14/dff5ffff",
  "f7ffdg20/eg36/eg11/dffffdffffffffdg17/dffefffff7g23/dg21/dfdffffffdg10/dg21/dfffffdfff",
  "ffdg19/dg48/dg29/dfffffffdg11/dg11/dfffdg59/6g17/dg41/6g35/dg29/efffffdg37/ddg10/ddg20",
  "/7g29/dfddff5g44/dffeg13/dffdffffffffddg22/ddffffffffcfffffeffffdfffffdg12/dffdg34/dff",
  "dfffdfdg173/efffffeg12/eg23/effffeg213/dff7g13/dffffffdffffddg56/dffdfffffdg16/dg30/dg",
  "22/ddg20/efefffdfddg16/cg11/cdffdg25/dg51/dg23/eg17/dg71/dg10/7g18/dg10/7fffff7g35/6g1",
  "2/dg11/dg29/effffefffff7g27/dfffffdg11/dg11/dffffffffdfffffeg59/effdg16/eg11/dfffffeg2",
  "3/efffdfdfffffdfffdfcfffffcg41/cg18/dg299/7fffff7g13/7fffffffff7f6g17/effffffffdffcfff",
  "7ffffcff4fffff5ffcg20/dg26/e5fffffffdg65/eefeffeffeg11/effeeg43/effefffffffffdffeg16/d",
  "g29/eg23/dfffffdg15/dffdffffdg56/dg41/dg513/"]

/-- Packed bitset 12 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask12 : Nat := sunMask% [
  "fff7f7g18/5fd7f7fffff7ffdff5g12/dfdffffffffd5ff7fdg11/7fffffffff7g20/7fd7f5g14/dff55ff",
  "ff7g30/efffffeg10/effffff6ffffefffffeg11/eg18/6ffffeg12/effffeg18/7ffffffff7f7g18/5fd5",
  "f7fffffffffef7ffcdg20/4fc5ffdfdfffffeef7ffe6f7dfdff7g38/ddff5ff5f7fffff7g12/7fffff7f7f",
  "fffffff7g18/6ffff6g11/e6feff6fffffeg11/77fffffff7fffffffff7f7ff7g18/7g23/7g14/eg11/7fe",
  "ffffff7ffffffffcfedffefc5ffff6fffff5fff7fffffefffffcf5g12/5ffff5g15/df5fffff5g20/7g17/",
  "5dffff55f5g14/ddffdf5ffdffffffff7ff5ff77ffdfddfddffdf5ff7g12/df5g18/dffdfdfff7ffffffff",
  "dg13/77ffeff6feeffefefff7fdffffffff5ffeg12/dffffeff5fffffffffcf76g10/7ffdffffffdf5ffdg",
  "14/7ffdfff7g14/dg26/dfdfffdfdffffff7g10/dg27/5fd7ffdfdg12/5ffffdg18/dffdfdg24/dfdfffeg",
  "31/dfffff77ffcfdfffff5fffff77ffdfddg10/7g11/5g24/5g26/dfddffeffefeefeffeffcdffffffffcf",
  "fffefffffdfffcfeffcffeffeffdfffeffffffffcfccfcfffffdffffffffeefeg18/dg23/7fefffffffffe",
  "ffeff6fccffffcg18/eff4fcdffcfffffffcfffffeffffff7ff4fdg18/eg16/dg42/eg22/dfffffddfdcfd",
  "ffffffffdffdefdfffeffeffeffcffcfffffffdg26/dffffffdfdg12/dg11/dffff7fffff7g18/7ffff7g1",
  "1/ddffff5fffff5ffffffdfffff5g17/dffff5g54/effffeg18/effffeg12/effffefffffeffffffefffff",
  "eg196/7g21/dg10/5ff5g14/dff7ffffff7ffdfffffffdff5ff5ff7ff7df5df55ffdf5ff7g11/7ff7g36/d",
  "fffffff6fffff5dg26/df5g11/5dffdfcg11/6effcfdg11/7g11/4dg16/7fffdffdg151/7g18/dg10/7fff",
  "ff7fffff6ffffffcffffefffefeg11/6fffff7fffff6fffff7effef6g12/dffff7g18/dffff7g12/dg11/5",
  "ffffffffeg11/dg20/6fffff5ffffffffeg11/cff6g38/dg32/dffff7fff7f7g11/6ffffffdffffffffdfe",
  "dffcfffffffefffef6fffef6fffffffffefeg12/dffcg17/df7dffdg158/dg11/5f55ffffffff6f5cfffff",
  "dg10/5g15/cg17/cff4ffff4fffff7g11/4g17/7fff7ff7g35/6f7ff6ef7ff6g11/7ff7ffffffff77ffffe",
  "ff7ff7ff7ffeg11/6ef7ff7g11/6g17/7ffffff7g37/eg23/efffefeefeefeffffffffefffffeefeeffeff",
  "efeeg70/5ff7effefe7f5df5fff7f6ffffff4f7ff6ffffff5f75fddfdg12/6ffef5ff5ffffffff7ffdffff",
  "ff5ff5f4g23/7g35/eeg10/7g23/eg17/6eg89/6f6ffeffeffeffffff6f7ffeffffff6ffffe7fffffff6ff",
  "efffffeff7fff6f7fffff7fffffffff6f6ffeg14/7g297/"]

/-- Packed bitset 13 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask13 : Nat := sunMask% [
  "fff7f7g29/7fffff5g24/dffffdg44/dffdg14/dffdg60/eg41/6g50/7g40/dg29/dg17/dg41/ddg26/7g1",
  "6/7g18/6ffff7g35/7g66/7g14/eg20/7ffffffffcffdffefd5ffff7fffffdfffffffffefffffcf5g12/dg",
  "20/dfdg44/ddfffff7f5g14/ddffdfdg14/dfff7ffdfddfdfffdf5g15/dfdg57/efffffeg16/dg15/dffff",
  "fffdfffffffffcffeg13/dffffffdfdffdg17/dg53/dg17/dg27/5fdfffdfdg104/dfffffffffdfdg15/df",
  "dg23/dg189/7g14/eff6ffeffffcg18/effcfcdffcg20/7ff7fdg35/dg65/dfffffffffcfdffffffffdffd",
  "ffdfffeffeffeffeffcfffffffdg26/dg44/7g47/dg12/7g101/eg17/eg17/efffffeg229/dg17/dg23/df",
  "ffffffffdfddff7ffdg112/ddg17/effcfdg23/ddg175/7g29/7fffff7g12/cg22/7g11/7ffffffeffef7g",
  "12/dg62/eg32/eg26/cffeg38/dg62/dg11/dffcg17/eg26/dffdg226/dg36/6ffffcg17/dg234/effefee",
  "g17/effeffeffefeeg82/dff5fff7f7ffffffcg35/efdff5g11/dg11/dg60/eg53/eg107/6g11/efffff7g",
  "359/"]

/-- Packed bitset 14 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask14 : Nat := sunMask% [
  "fff7f7g35/5g12/dg11/7ff7g13/7g54/5ffff7g54/eg10/eg11/eg18/6ffffeg36/7ffffffff7g62/4ff5",
  "g20/dg44/dff5ff7fffffff7g12/7g16/7g18/6ffff7g11/eefeffefffffeg11/7g42/7g23/7g35/7g11/d",
  "ffffc7ffff6fffff5g15/df5g33/dfffffff7g147/7g29/7fefffffeg14/dg20/effdfffffffffcff7g13/",
  "dg33/7g49/dg17/dg27/dfdfffdfdg39/dg64/dg11/dg15/dfdg95/dfffffffffeg19/cfffffeg15/dfdg3",
  "9/dg23/7g17/6fffffffdg21/4fefffefffffffdfffffeffffff7ff5fdg101/dfffffffffcfdffffffffdf",
  "fdffdg12/cffdg41/dfdg198/eg17/eg17/efffffeg229/dg27/7g13/dfffffffffdfddff5ffdg98/dfdg1",
  "2/dg20/cfdg45/dffdg151/7g29/7fffff7g12/cg22/6fffff7fffff6ffffffeffff6g41/7g66/eg26/dg4",
  "1/dg473/7f7g33/7ffffeff7fffff7ffeg11/eff7g107/eefeffeffffffffefffffeffeefffffefeg83/dd",
  "f5fff7f7ffffff6ffff7fffffffff5ffffdg15/efdffdg11/dg35/7g36/eg53/eg485/"]

/-- Packed bitset 15 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask15 : Nat := sunMask% [
  "fffff7g35/5g12/dg119/efffffeg17/6g41/6g91/dg27/dffffffffeffffffffdfdg42/dg43/7g18/6fff",
  "f7g36/7g80/eg29/cffdffeg23/eg88/ddg22/ddffdfdg18/7ffdfddfffffdg74/effeffeffeg32/dg17/c",
  "ffeg13/dg75/dfdfffffdg17/dg27/5fdfffdfdg104/dfffffffffdfffffff5fffff77ffdfddg10/7g213/",
  "effeff7fddffffcg18/effcfcdg23/7ff7fdg101/dfffffdffdcfdffffffffdfffefdfffeffeffeffeffef",
  "ffffffdg71/7g18/7ffff7g30/dfffff7g77/eg23/eg41/eg196/7g32/5ff5g14/dg12/dfffffffdff5ffd",
  "ffffffdf5df57ffdf5g96/df5g11/ddg20/cfdg11/7g188/7g29/7fffff7g12/eg22/7g11/7ffffffeffef",
  "7g108/eg29/eg94/7ffffffdg11/dffdg17/ef7fffffffffeg224/7f7g17/5g15/cg17/cff4ffff4fffff7",
  "g246/effefeeg20/effeffefeeg74/effeffff5ff5fffff7ffffffcg35/ef5ff5ffffffff7ffdg72/eg53/",
  "eg485/"]

/-- Packed bitset 16 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask16 : Nat := sunMask% [
  "fffff7g35/7g12/dg11/7g107/eg23/eg41/6g86/efffffdg20/4g14/efffff7ffdg44/dg26/7fffff7g10",
  "/7g18/6ffff7g117/eg11/7ffffffff7g11/dffefd7ffff7g15/efffffff5g198/dg13/77ffeffeffeffeg",
  "16/7g33/cf76g10/7ffdg81/dfdg17/dg27/5fdfffdfdg72/eg41/efdg11/7fffdfdg11/7g213/effeff7f",
  "ffffffdg21/4fcdg23/7ff6fdg101/dfffffddfdcg10/dfffefdffffffeffeffeffeg242/eg17/eg23/eg1",
  "96/7g32/7ff7g14/dff7g17/dfffffdff7ff7ff5ff5fffff7ff7g51/dg14/dg26/dfdg12/dg20/cg202/7g",
  "18/dg10/7fffff7g12/effffffffeg13/7g11/7fffff7effef7g54/dg32/dg20/6fffff7ffffffffeg14/7",
  "g347/dg11/5f75ffffffff6f7efffffdg10/5g15/eg20/4ffff4fffff7g246/effefeeg16/efffeffeffef",
  "eeg70/7fffefffffff7ff7fff7f7ffffffef7ff7ffffffdff5g17/7ffefdffdffffffff7ffdg72/eg10/7g",
  "42/eg485/"]

/-- Packed bitset 17 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask17 : Nat := sunMask% [
  "f5f7f7fff7ffffffff7ffff7d5f5f7f7f7f7f7fff7fdfdffffffffdffdfffdfdfdfff5ff7ffff5f7fff7g1",
  "2/dffff5g33/5f755fdf7feffff6g16/7fffffeeefff6fffffffefff6feffffeefffffefffeffffff6ffff",
  "6g11/7ffffff7ffff77g35/7ffff7fff5fffff7g20/dffffff6fffffefdffeeg16/4ff5ff7ff7fff6fffff",
  "6f7ff7g11/dg32/5ffdffdfff6f7f76f77ffffffff7fffff6f67fef777f766fff6fe67f6feeffe66f7f7fe",
  "ffffef67f6efeffef6fffeffffff66e7g44/77f7fffff5ff4ff7ffffffff7ffff777f7f7fcfdfdfffffffe",
  "f7f6eeffff64f5fffcfffe4ff5f46ffff4fffff5f5f5ff44fdff7ffdf55g32/5f7f7fff5g145/6f7f7cf67",
  "g13/7f667f7cf57f4e6fffeffffffffeffec557g17/7fcf7g10/c4e7ffffffffd55ffdg27/7f6f7f7f7g43",
  "/dfdfdffffff75fffffffffdg21/dfffdfdff7ffdfdf7g34/ddfdfff6ffffcf4g15/d4eff6ccfff4g11/6f",
  "fffffc4fff7fdfffdff6ff6ef5ffcfffff4f57fffd44g46/5fff7ffffff6f6fffffffff7fffff4c4fffdc5",
  "g10/c4fffeeefffeg11/6f4g17/4fffffffffdf5fff5f5g27/ef6fffdg13/e7ffffffff7g11/dfddff7fff",
  "ffffdg21/5fc5g16/cfff7fe7ff5fddff5fdg33/dffdfffefdfdcg17/dfdfffcfddg21/eddffffddfdcffd",
  "ffeffffdfffffdfeffffefffffdffdg34/dffffffdfdg168/effffefffffeeffffeffffffefffffeg10/ef",
  "fffffeffffefffffeg205/dfdff7g17/dffdffdd5dffff7g17/5fffffffff7g18/d5fff5ffdff5ffdff5d5",
  "g29/5dfffffdfffffdg22/ddg17/dffefefffdfddg10/ddffffcg11/cdffcfcg11/dg184/dfff7dg17/d5f",
  "ffff5fff7f7fff7ffffffeeffffc4fff7fcfffecffff6fffff6f7fff7ffffffc5ffffdffff7d5g28/effff",
  "6d7fff7g25/5fdfff4fdfffffffffdfdffefffff74fdfffcffff4ffdff6ffffff7fffff5fdfff4fdg38/ef",
  "fdg297/cfdfd4f4g15/4545f7ffffff6ffffffffdffffffff4455fffccdfd4f5fff6f6ff5ffffffffdfff4",
  "5f5ffff5ff5575g29/57f7f7f7f7f6f7ffff77g13/7f745f6fe77f6ffffffff7ffffefffef655f7ffcdfcf",
  "f67f6ff4ff4fffff5fecdg10/5df5f75ffdg26/65f6f7fff5g36/eeeg16/effffffeffeefeffeefeffffef",
  "fffffeffeeeg42/effefffffffcfdfd6f47g15/44fffd55ff7777ff7fef7ffefeffe6c7ff7ffffff5f75f7",
  "ffcffcfffffff645fffecfff7f5df5ff5ffdg31/7f7f7fffff7g25/efffeeeeffffeeffeefeffefffff7fe",
  "effeefcffeg18/eeeg11/dg333/dg11/7ffff7g12/6ffff6fdffffeffffefffffffdfffd5g12/7fffdf7ff",
  "ff55g10/dffffdg24/eg11/"]

/-- Packed bitset 18 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask18 : Nat := sunMask% [
  "fff7f7fff7g14/dff5f7g11/7g12/dffffffffdfffff5ff7ffff5fffff7g12/dffffdg33/7g200/eg17/4f",
  "fdff7g65/dffffffff7f76ff7g16/e7fefff7f77ffff7ffffffffefff6ff7f7fffffffff7feefeffefffff",
  "efffffffff7g44/7ff7g293/7g23/7fffff7g19/ecfd7g19/eg12/cff7g13/dg27/7fffff7g47/dfdfffff",
  "f7g10/dg27/dff7ffdfdg36/dffdg26/dg49/dg15/dfdg75/dfcg17/dfffefefffeg31/eg11/dg39/dg14/",
  "7g23/dff7fffffffdg21/5feg17/effffff7ff5fddg50/eg26/dg22/dfffffffffcfffffeffffdfffffdg1",
  "2/dffdg41/dfdg173/efffffeg12/efffffeg17/effffeg237/dfffffdg56/dffdff5ffdg70/ddg20/efef",
  "ffdfdg12/dffffcg11/efffcfdg200/7g18/dg10/7fffff7ffffffefffffcg22/6fffff7g17/7g41/7g27/",
  "dfffffdg11/dffeg17/eg26/dg41/dg449/7g19/efff7f6g17/effd7f7ffcdfcfff7ffffcff4fffff5ffeg",
  "14/7fffffdg27/5g73/eefeffeg14/effeeg59/7ff7g16/dfffffffff7ffff7g11/e6ffff7ffffff5ff5ff",
  "ffdg17/dffffffdf5fffffdg33/7f7g90/eg485/"]

/-- Packed bitset 19 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask19 : Nat := sunMask% [
  "fff7f7fff7g14/dffdf7fff7f7fffff7g12/dffdg11/5ff7ffff5fffff7g17/dg33/7f7g216/4ffdff7g17",
  "/7g47/dg440/7f7fff7g13/7fffff7fff7g19/eg23/dg12/cff7ffffffffdffffdg27/7f6g51/dfdg17/dg",
  "21/dg11/dfdg36/dffdffffffffeg17/dg29/cg19/dg15/dg59/6g17/dfdfffffdg11/dfffffffffeg11/6",
  "fdg17/dg15/dg29/efffffdg37/ddff7fffffffdg21/5g19/dfff7ffffffffdff5g35/dffdfffffdffeg25",
  "/ddg22/ddffffffffcfffffeffffdfffffdffffffeffffffffdg34/dffffffdfdg173/efffffeg12/effff",
  "feg10/effffffeffffeg213/dff7g20/dffffddg52/dfff5ffdfffffdg47/dg22/ddg20/efffffdfddg11/",
  "dffffdg11/ddffcg202/7g18/dg10/7fffff7ffffffefffffeg22/6fffff7ffffffdg10/7dg29/effffeff",
  "fff7g27/dfffffdg11/dffeffffffffdffffffffcfffffeg14/dg44/eg446/7g19/7fffdfefff7f6g17/ef",
  "fddffffdffcfff7ffffdff4fffff5ffdg20/dg27/5f6fffff5g65/eeg22/eeg46/efffffffffdg22/dg26/",
  "eeg11/dfffffffdffeffffffffddg11/dfdfffffdg41/7g29/eg17/eg11/eefdg399/7ffff7g23/dg17/df",
  "fffff5g11/dffffdg36/"]

/-- Packed bitset 20 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask20 : Nat := sunMask% [
  "fdf7f7fff7g17/7f7g11/7g12/dffffffdfdfdfff5ff7ffff5fffff7g53/75dfdf7feffff6g22/eeefff7g",
  "11/6ffffffeefffffefffeg11/eg18/7ffff7g36/7ffff7fffffffff7g20/dffffff6fffffefdg20/4ff5f",
  "ffffffff6fffff6f7ff7g44/dffdffdg152/6ff7g14/77f7f7fcfdfdfffffffef7feffffff64f7fffcffff",
  "cfffff6ffff6fffff5f7ffffeeffff7ffff5g33/df7f7fff5g145/6f7ffefe7g15/7f7ffcffffce6g16/quadGeo8R04PosZ_c5",
  "g21/cg12/c4f7fffffffff5fffdg29/eg49/dfdfdffffff77fffffffffdg30/7ffffdf7g41/6ffffeg17/d",
  "4ffffccg23/4fffffdg10/efdg10/7ffffdcdg46/5g157/7g20/dffdff7fffffffdg21/5feg21/7ff7ff7f",
  "fdg38/dffdfffeffffeg48/edfffffddfdcg10/dfffffdfeffffeg50/dfdg168/effffeg24/eg10/efffff",
  "feffffefffffeg260/dg46/dg67/dg26/dfdg12/dffffcg218/7g18/d5fffff5fff7fffff7g12/ecfffffd",
  "fffeg11/6f7fff7ffffffe7fffffffff7fdg28/effffef7fff7g31/efdg11/dg15/effff6fffff7g18/efd",
  "g38/eg469/eg29/dfffffddg10/cffdfffffdg15/dfdg97/effffffeffeefeg10/efffffffffeeg46/efff",
  "ffffdfffffff7g15/6g10/77fff7fef7ffffffff6cfff7ffffff5ff5ffffdg10/6f7fffedffffffdf5ffff",
  "fdg31/7fff7fffff7g25/efffeeeeffffefffeg13/efffeefcg21/eeg376/6ffff6g19/dg17/7fffdf7fff",
  "f55g40/eg11/"]

/-- Packed bitset 21 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask21 : Nat := sunMask% [
  "fff7f7fff7g14/dffdf7g11/7fffdffffffffdffdfffffffdfff5ff7ffff5fffff7g17/5g33/5f7fffffff",
  "effff6g24/efff7g11/7feffffeefffffefffeffffffeffffeg23/7g36/7ffff7g37/6g28/4ffdff7fffff",
  "f6fffff6ffff7g47/dffdg152/6ff7g14/77f7f7fcfdfdg13/effffeffdfffcfffe4ff5fffffffcfffff5f",
  "7ffffccfdg41/5fff7fff5g145/ef7fffff7g15/6f7fffff7fff7g15/eg21/7fdg12/dcf7fffffffff5fff",
  "dg27/7feg49/dfdfdfffffffdfffffffffdg25/dfffffffffdf7g34/dffdfffeffffefdg15/d5fff6fcfff",
  "4g18/ccfffffdfffdffffffffdffcfffffff7ffffdddg46/5fff7g153/7g26/7fffffffdg21/5g23/7ff7g",
  "44/dffdfffeffffeg17/dg30/eddfffffffdcffdffeffffdfffffffeffffeg50/dfdg168/effffeg18/eff",
  "fffeg10/effffffeffffeg242/dg70/dg43/dg44/efffffdfddg11/dffffdg214/dfff7g18/d5fffffdfff",
  "7f7fff7ffffffeeffffecfffffefffecg10/6f7fff7ffffffeg10/7f5g28/effffef7fff7g25/dfdfffcfd",
  "g11/dffeffffffcfffffcffff4fffff7g18/eg343/dff6fdg15/6ff7f7ffffffeffffffffdffffffffcfdd",
  "fffffffd5fdfff6ffff5g15/7fffffff5g33/7f7fff7f7g27/dfefffffeg13/efffffeddfffffffcffffff",
  "ffdffcfffffdfeg13/dfdg33/dfefffffdg36/eeg17/efffffffffeeg12/efffffffffeeeg45/eg14/d7g1",
  "5/cg10/7ffff7fff7fffffffeecg10/5ff5ffffdffeg13/edffffffdf5fffffdg33/7f7fffff7g25/efffe",
  "feg10/effffeg11/eefdg21/eeg376/7ffff7fdg17/dfffd5g16/df7ffff5dg15/dg36/"]

/-- Packed bitset 22 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask22 : Nat := sunMask% [
  "57f7f5f397f1ffffff5fd7f5139ff13fb3f337bff3f3b3f57ff7f79bfbfffb9ff9f393f17fd7f5f3fbf313",
  "fff57ff7fff39ff913f3f51f97f3b397f113b3f133b3f71f93f113f3f5g144/77ffff26f8f0fffffff3fbf",
  "5cefffc1ffdf0f2faf2f3g10/aafafafafff803f8f02ffaf0f2faf002fff04ffcffffffffaafaf612fcf0a",
  "2fcf002f8f0fffaf6ffffff8af9fc64c4f4f2c5f0ffffff99f9ff028ff05fc5f522aaf2f991f12aaaf28f8",
  "af9f88eff0180ffafeafaf0f2f80194f0fcc4fff080f000caf00f84f02084f0f0f0f022a6f6ffc4ff00f1f",
  "644c4fc44c4f4ffffff55d7f55fdff54ff5f4g12/6ee6f6ccccfcfccffec5c4f4efcefcf4f6f444c4f44cc",
  "4ffffc4ff44c4f4f4fff465c4f4ffffff6ef6f6cfc4f454fff454c6f454c5f4ffffff1191f5ffffff0fa1f",
  "022aaf2f5d5f52aaaf2fffffffa8efa0080f03fd3f1f8faf800fff0g13/4c4f400f4f020a4f008a0f02ea6",
  "f6ff80f002f5f446c5f6d195f5ffffff119ff5008ff10f85ff22bef2f195f16fe6f2fffffffccefc4084f0",
  "3ff7fbf8fef800f4f1ccc4fff0a6f000a4f08884f0208cf2aaaefb62a6f61f84f080f5f4ffffff0084f9ff",
  "ffff55d5fd119ff9g13/5d5fdeaaefa888ff9f99ffdffffff2fcef8f8fef80285fc4cdcfff084f80084f82",
  "2a6faf0a5f802a4f8aaaefe0ffff888fdff66e6f644c6ffffffffdddffd44cff44fc7f666eeffffffff6ff",
  "ff6cfcefcfddffdf4c6f4ffc6f4fff6fe44d6f54fc6fff4c6f4ffffff4cc6f464c6f446e6f4eeeefe4fc6f",
  "444f7f75dd5f50c80f8ffffff3bb3f74cdff40ff1f0fffffffd91f13bb7f3c88cf8ffffff4881f02fc2f0f",
  "ff2f80884f0fffffff880f48888ff0a84f03aa7f229afff6ae2f60f80f00af1f45cfff611f9f3ffffff119",
  "ff7108ff21f89f232aaf2ff99fbbaaaf29988faf88efa10fff27fcbf2f1faf2ffffff5eccffff88f21098f",
  "2ff8cf2308df218f8f232aaf6ffffff90fdf644c4fe44f4fcffffff1f95fd119ff90f85fcf2affaffffff2",
  "aa6faac8cf8fccffc00a4f82fc6f8ffffff0294ff4cc5fff0a4f85fcffcffffff2084f824a4f922a6feffc",
  "ffcf8f5fc57d5f55395f1ffffff1191ff999ff91f93f133bbf3ffffff3bf3f39bfbf9f99ff91191f1ffd3f",
  "9f1f3f11195f15dd5fff191f1ffffff1195f13195f511b1f133bbf73fbff3f1f1ff44f4fcf0f0f8ffffff1",
  "1f1fd41fffc1ff1f822fafaf1f1f92af2fa88f8f8f8fef840f0f9affaf8ffffff00f4f85ff5fff1f1fbcaf",
  "ff820f6f8f0fff800f0ff22f2fe1ff1f900f5fcfcccfcf1f1f1fffffff1d1f5f08ff8ff91f1fffffff195f",
  "1faaff6f8aff8ffcefcf888f8fffaf0f0f3f0f0ccf5fcc4fff0f2f6f19ff1ffb7f3f2a7f2f4a1f0f2fafff",
  "f90f0f0f1f454c4ff54c4ffffffff1191ff10ffff1f81ff32aafff1b1fffaa6ffbaaafff88effffffff7ff",
  "2fff5f3ff918fff5cf4fff180fff080ff519dfff0c4ffffffff32a2ff1f80fff6f5ff47c4f50380f0fffff",
  "f9b9ffd0f8ff00f93f0f3baf2f1d1f9bbaafa8988f8fd8fff01a0f06fcaf0f1f2f02f84f0cdccfff1c2f42",
  "fe2f21f95f93fddf123a2f6g12/abfbfef4c4f40880f8ffffff5191f501aff01f81f12aeaf2f591f12afff",
  "2f999f9faaefa4fc4f52fe2f2f1f3f100c4f04fc4fff084f00280f0fffffff08ff29af8f862aaff1f80f00",
  "0f1f444fcf6g12/9b99ff008ff20f89f322aaf2ffffff2aabf28888fefaaefa2aaaf2ffcaf2f0fef2808cf",
  "25ddfffffc8f20088ff008cf2208cf200a9f3aaaafe0ff8f262fbf664f4f54cf0f1ffffffddfdfdf1fff14",
  "ff1ff66fff7f3f1f12af2f3a8f8fff8fff908f0f12ff2f1f3faf300f4f1fef6ffffffff80f2f100f4f1fff",
  "ffff2f2f32ff2ff1ff1f10af5f54cc4f408c0f0ffffff9999ff2aaff20f83f0fffffff991f16fe6f68989f",
  "8f88ef80c8ff02fc2fcf8f2f0ffffff4fc4ffffffff0884f04884f03aa6ff08a0f02aa2f70fa0f00af1f44",
  "4fff412fff0ffffff11fff562fffa0ffff222fff2f1fff32afff2fdfffcf9fff801fff06ffff8f8fff809f",
  "ff97ffffff4fff000fff080fff131fff108ffff22fff60ffff008fffcefeefe6fe6f6ffffffffb3f72faff",
  "22fa3f22faaf2ffb3fb3fb3f3afaaffffaefa2fa2f22fe2f2g12/6fe6ffffa2f23fa2f22fa6f2ffffff2fa",
  "ff22fa2f62fb2f22ff3f6d5f4f432a6f3ffffff1f95f5ffffff3fa5f0fffffff195f9faaefe988cf8ff9ff",
  "91284f03fc6f0f0f7f45084f05fcffff084f11084f0519ff138f5f112b6f032a7ffffc5f410f5f4ccccfcg",
  "12/9999fd988ff8ff89f8aaaafaf99df9bfbbfb8888faf88efc8988f8bfcaf8fcfefca88cf8cccefff8c8f",
  "8f888f8888cf8a89cff88a8f8aafafe8f8af8c8f9fc4fc4f40f80f0ffffffdfddfd0f9ff01f91f16faff2f",
  "f91ff3fa2f2af88ffff8ef81f80f02fcaf0fff2f00f8cf05fd5ffff88f00f80f00f8cf02f84ff0fa0f06fe",
  "6f6ffffff0ff1f544c4f40a84f0ffffff5fd7f5ffffff8f89f8f2abf2f99df96fe6f688a8f8fbaefa8888f",
  "82fe2f0f2f3f6ffffff4cc4fff2a2f28f80f022f6f2g12/aaaafeff80ff00f1f4g144/67f4f4c5fcf4ffff",
  "ffd9dffd14fff01f95f122aaf2f391f16aa2f28c88f8f8cef94080f82fc3f0f0f2f80884f0ccfffff8f0f0",
  "0480f0888df820f4f0ececfc33b3f71f80f000f1f4ffffff9191f1ffffff1393f5ffffff1f91f133bbf3f1",
  "91f1bbbbfbfffffff9dff91993f1ffd3fffffbf93195f15dd5fff1d1ff1f91f111d5f93195f111bff133b3",
  "f71f91ff11f1fd"]

/-- Packed bitset 23 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask23 : Nat := sunMask% [
  "57d7f5f393f1ffffff57d7f5139ff13fb3f333bbf3f393f17ff7f79bfbfffb9ff9f393f17fd7f5f3f3f113",
  "f7f17ff7fff39ff113f3f11f97f13397f113b3f133b3f71f93f113f3f5g144/77fff702f8f0fffffff3f9f",
  "5cefffc0ff9f0f2faf2f3g10/aafafafafef802f8f02ffaf0f2faf002fcf04efcffffffff22faf202fcf02",
  "2fcf002f8f0fffaf6ffffff8af9fc44c4f4f080f0ffffff99f9fd008ff04fc5f422aaf2f191f12aa2f28f8",
  "8f8f88eff0080ffafcaf8f0f2f00084f0fcc4fff080f00080f00f84f02084f0f0f0f022a2f6ffc4ff00f1f",
  "444c4f444c4f4ffffff55d5f555dff54ff5f4g12/6ee6f6ccccfcfccefc44c4f4efcefcf4f6f444c4f44cc",
  "4ffffc4ff44c4f4f4fff464c4f4ffffff66e6f64fc4f444fff444c4f444c4f4ffffff1191f5ffffff0f81f",
  "022aaf2f5d5f52aa2f2fffffff88ef80080f03fd3f1f8faf800fff0g13/4c4f400f4f02084f000a0f022a2",
  "f6ff80f000f1f444c4f41195f1ffffff119ff5008ff00f85ff22aef2f195f12aa6f2fffffffccefc0084f0",
  "3fd7f1f8fef800f4f04cc4fff084f00084f00084f02084f0aaaefa22a6f60f84f000f5f4ffffff0084f8ff",
  "ffff55d5fd119ff9g13/5d5fdaaaefa888ff8f99ff9ffffff2fc6f8f0f6f80084f84cc4fff084f80084f82",
  "2a6faf084f800a4f8aaaefe0ffff888fdff66e6f644c6ffffffffdddffd44cff44fc7f466eeffffffff6ee",
  "ff6cccefcfddffdf4c6f46fc6f4fff6f444c6f44fc6fff4c6f4ffffff44c6f464c6f444e6f4eeeefe4fc6f",
  "444f7f45dd5f50880f0ffffff3bb3f74ccff40ff1f0fffffff991f13bb3f38888f8ffffff0880f02fc2f0f",
  "ff2f00884f0fffffff880f08888ff0884f02aa6f208afff2aa2f60f80f008f1f454fff611f9f3ffffff119",
  "ff7108ff21f89f232aaf2ff99f33aaaf29888faf88efa10fff23fcaf2f0faf2ffffff5cccffff88f21088f",
  "2ff8cf2308cf210f8f232aaf6ffffff10f9f644c4fc44f4fcffffff1f95fd119ff90f85f8f2aefaffffff2",
  "aa6fa888cf8fccefc0084f82fc6f8ffffff0084ff4cc4fff084f84fcffcffffff2084f800a4f822a6feffc",
  "ffcf0f5fc55d5f51191f1ffffff1191ff999ff91f91f133bbf3ffffff3bb3f399f9f9f99ff91191f13fd3f",
  "1f1f3f11195f15dd5fff191f1ffffff1195f13195f111b1f133b3f73fbff3f1f1ff44f4fcf0f0f8ffffff1",
  "1f1fd00fff80ff1f822fafaf1f1f92af2fa88f8f8f8fef800f0f8affaf8ffffff00f4f85df5fff1f1f988f",
  "ff800f4f8f0fff800f0ff22f2fe1ff1f900f1fcfcccfcf1f1f1fffffff191f5f08ff0ff91f1fffffff191f",
  "1faaff2f88ff8fccefcf888f8fff2f0f0f2f0f084f0fcc4fff0f0f0f19ff1ffb7f3f2a6f2f0a0f0f2f2fff",
  "f80f0f0f1f454c4ff54c4ffffffff1191ff10ffff1f81ff32aafff191ff3aa2ffbaaafff88effffffff3ff",
  "2fff1f3ff108fff5cf4fff080fff080ff1195ff3084ffffffff32a2ff1f80ff54f5ff45c4f40180f0fffff",
  "f999ffd0f8ff00f81f0f3aaf2f191f1abaafa8988f8f98eff0180f02fc2f0f1f2f00f84f0cdccfff180f02",
  "fa2f21f95f13f95f123a2f2g12/abfbfef4c4f40080f0ffffff1191f5008ff00f81f022aaf2f191f12afff",
  "29999f9faaefa4fc4f42fe2f2f1f3f10084f04fc4fff080f00080f0fffffff08ff088f8f822a2ff0f80f00",
  "0f1f444fcf6g12/9999ff008ff20f89f222aaf2ffffff2aaaf28888fafaaefa22aaf2ffcaf2f0faf2008cf",
  "25dddffff88f20088ff008cf2208cf200a8f2aaaafe0ff8f222fbf644f4f500f0f1ffffffddfdfdf0fff10",
  "ff1ff66fef7f1f1f12af2f388f8fff8fef900f0f12ff2f1f2f2f300f4f16ef6ffffffff00f0f100f4f1fff",
  "ffff2f2f32ff2f71ff1f100f1f54cc4f40880f0ffffff9999fd2aaff20f81f0fffffff991f16ee6f68888f",
  "8f88ef8088ff02fc2f0f8f2f0ffffff4fc4ffffffff0880f00884f02aa6ff08a0f02aa2f60f80f008f1f44",
  "4fff400fff0ffffff11fff522fff20ffff022fff2f1fff12afff2ccfffcf8fff800fff02ffff0f8fff800f",
  "ff07ffffff0fff000fff000fff031fff100ffff22fff60ffff000fff4efeefe6fe6f6ffffff3fb3f72faff",
  "22fa3f22faaf2ffb3f33fb3f3afaaffffaefa2fa2f22fe2f2g12/6fe6ffffa2f22fa2f22fa6f2ffffff2fa",
  "ff22fa2f62fa2f22ff3f654f4f432a6f2ffffff1f95f5ffffff1f85f0fffffff195f1baaefa988cf8ff9ff",
  "91084f03fc6f0f0f6f01084f05fcffff084f01084f01195f130f4f010a4f032a6ff5fc4f410f5f4ccccfcg",
  "12/9999fd888ff8ff89f8aaaafaf999f9bbbbfb8888f8f88ef88888f8afcaf8fcfefc888cf8ccccfff888f",
  "8f888f8888cf8a88cff88a8f8aafafe8f88f888f9fc4fc4f40f80f0ffffffdfddfd0f8ff01f91f12faff2f",
  "f91ff2fa2f28f88ffff8ef80f80f02fc2f0fff2f00f84f05fd5ffff80f00f80f00f84f02f84ff0fa0f06fe",
  "6f6ffffff0ff1f444c4f40080f0ffffff55d5f5ffffff8f89f8f2aaf2f999f96ee6f68888f8faaefa8888f",
  "82fc2f0f2f2f2ffffff4cc4fff2a2f20f80f022f6f2g12/aaaafeff80ff00f1f4g144/44f4f444f4f4ffff",
  "ff9999fd00fff01f91f122aaf2f191f12aa2f28888f8f88ef80080f02fc2f0f0f2f00084f04cfffff0f0f0",
  "0080f0888cf820f4f0ccecfc33b3f70f80f000f1f4ffffff1191f1ffffff1191f5ffffff1f91f133bbf3f1",
  "91f1bbbbfbfffffff99ff91191f13fd3fffffbf91195f15dd5fff191ff1f91f11195f13195f111bff133b3",
  "f71f91ff11f1f5"]

/-- Packed bitset 24 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask24 : Nat := sunMask% [
  "57f7f5f397f1ffffff5fd7f5139ff13fb3f337bff3f3b3f57ff7f79bfbfffb9ff9f393f17fd7f5f3fbf313",
  "fff57ff7fff39ff913f3f51f97f33397f113b3f133b3f71f93f113f3f5g144/77ffff26f8f0fffffff3fbf",
  "5cefffc1ffdf0f2faf2f3g10/aafafafafff803f8f02ffaf0f2faf002fff04ffcffffffff2afaf612fcf0a",
  "2fcf002f8f0fffaf6ffffff8af9fc64c4f4f2c5f0ffffff99f9ff028ff05fc5f522aaf2f991f12aaaf28f8",
  "af9f88eff0180ffafeafaf0f2f80194f0fcc4fff080f000caf00f84f02084f0f0f0f022a6f6ffc4ff00f1f",
  "644c4fc44c4f4ffffff55d7f55fdff54ff5f4g12/6ee6f6ccccfcfccffe45c4f4efcefcf4f6f444c4f44cc",
  "4ffffc4ff44c4f4f4fff465c4f4ffffff6ef6f6cfc4f454fff454c6f454c5f4ffffff1191f5ffffff0fa1f",
  "022aaf2f5d5f52aaaf2fffffffa8efa0080f03fd3f1f8faf800fff0g13/4c4f400f4f020a4f008a0f02ea6",
  "f6ff80f002f5f446c5f65195f5ffffff119ff5008ff10f85ff22bef2f195f16fe6f2fffffffccefc4084f0",
  "3ff7fbf8fef800f4f14cc4fff0a6f000a4f00884f0208cf2aaaefb62a6f61f84f080f5f4ffffff0084f9ff",
  "ffff55d5fd119ff9g13/5d5fdeaaefa888ff9f99ffdffffff2fcef8f8fef80285fc4cdcfff084f80084f82",
  "2a6faf0a5f802a4f8aaaefe0ffff888fdff66e6f644c6ffffffffdddffd44cff44fc7f666eeffffffff6ff",
  "ff6cfcefcfddffdf4c6f4ffc6f4fff6fe44d6f54fc6fff4c6f4ffffff4cc6f464c6f446e6f4eeeefe4fc6f",
  "444f7f75dd5f50c80f8ffffff3bb3f74cdff40ff1f0fffffffd91f13bb7f3c88cf8ffffff4881f02fc2f0f",
  "ff2f80884f0fffffff880f48888ff0a84f03aa7f229afff6ae2f60f80f00af1f45cfff611f9f3ffffff119",
  "ff7108ff21f89f232aaf2ff99fb3aaaf29988faf88efa10fff27fcbf2f1faf2ffffff5eccffff88f21098f",
  "2ff8cf2308df218f8f232aaf6ffffff90fdf644c4fe44f4fcffffff1f95fd119ff90f85fcf2affaffffff2",
  "aa6faac8cf8fccffc00a4f82fc6f8ffffff0294ff4cc5fff0a4f85fcffcffffff2084f824a4f922a6feffc",
  "ffcf8f5fc57d5f55395f1ffffff1191ff999ff91f93f133bbf3ffffff3bf3f39bfbf9f99ff91191f1ffd3f",
  "9f1f3f11195f15dd5fff191f1ffffff1195f13195f511b1f133bbf73fbff3f1f1ff44f4fcf0f0f8ffffff1",
  "1f1fd41fffc1ff1f822fafaf1f1f92af2fa88f8f8f8fef840f0f9affaf8ffffff00f4f85ff5fff1f1fbcaf",
  "ff820f6f8f0fff800f0ff22f2fe1ff1f900f5fcfcccfcf1f1f1fffffff1d1f5f08ff8ff91f1fffffff195f",
  "1faaff6f8aff8ffcefcf888f8fffaf0f0f3f0f0ccf5fcc4fff0f2f6f19ff1ffb7f3f2a7f2f4a1f0f2fafff",
  "f90f0f0f1f454c4ff54c4ffffffff1191ff10ffff1f81ff32aafff1b1fffaa6ffbaaafff88effffffff7ff",
  "2fff5f3ff118fff5cf4fff180fff080ff519dfff0c4ffffffff32a2ff1f80fff6f5ff47c4f50380f0fffff",
  "f9b9ffd0f8ff00f93f0f3baf2f1d1f9bbaafa8988f8fd8fff01a0f06fcaf0f1f2f02f84f0cdccfff1c2f42",
  "fe2f21f95f93fddf123a2f6g12/abfbfef4c4f40880f8ffffff5191f501aff01f81f12aeaf2f591f12afff",
  "2f999f9faaefa4fc4f52fe2f2f1f3f100c4f04fc4fff084f00280f0fffffff08ff29af8f862aaff1f80f00",
  "0f1f444fcf6g12/9b99ff008ff20f89f322aaf2ffffff2aabf28888fefaaefa2aaaf2ffcaf2f0fef2008cf",
  "25ddfffffc8f20088ff008cf2208cf200a9f3aaaafe0ff8f262fbf664f4f54cf0f1ffffffddfdfdf1fff14",
  "ff1ff66fff7f3f1f12af2f3a8f8fff8fff908f0f12ff2f1f3faf300f4f1fef6ffffffff00f2f100f4f1fff",
  "ffff2f2f32ff2ff1ff1f10af5f54cc4f408c0f0ffffff9999ff2aaff20f83f0fffffff991f16fe6f68989f",
  "8f88ef80c8ff02fc2fcf8f2f0ffffff4fc4ffffffff0884f04884f03aa6ff08a0f02aa2f70fa0f00af1f44",
  "4fff412fff0ffffff11fff562fffa0ffff222fff2f1fff32afff2fdfffcf9fff801fff06ffff8f8fff809f",
  "ff97ffffff4fff000fff000fff131fff108ffff22fff60ffff008fffcefeefe6fe6f6ffffffffb3f72faff",
  "22fa3f22faaf2ffb3fb3fb3f3afaaffffaefa2fa2f22fe2f2g12/6fe6ffffa2f23fa2f22fa6f2ffffff2fa",
  "ff22fa2f62fb2f22ff3f655f4f432a6f3ffffff1f95f5ffffff3fa5f0fffffff195f9faaefe988cf8ff9ff",
  "91284f03fc6f0f0f7f45084f05fcffff084f11084f0519ff138f5f112b6f032a7ffffc5f410f5f4ccccfcg",
  "12/9999fd988ff8ff89f8aaaafaf99df9bfbbfb8888faf88efc8988f8bfcaf8fcfefca88cf8cccefff8c8f",
  "8f888f8888cf8a89cff88a8f8aafafe8f8af8c8f9fc4fc4f40f80f0ffffffdfddfd0f9ff01f91f16faff2f",
  "f91ff3fa2f2af88ffff8ef81f80f02fcaf0fff2f00f8cf05fd5ffff88f00f80f00f8cf02f84ff0fa0f06fe",
  "6f6ffffff0ff1f544c4f40a84f0ffffff5fd7f5ffffff8f89f8f2abf2f99df96fe6f688a8f8fbaefa8888f",
  "82fe2f0f2f3f6ffffff4cc4fff2a2f20f80f022f6f2g12/aaaafeff80ff00f1f4g144/67f4f445fcf4ffff",
  "ffd9dffd14fff01f95f122aaf2f391f16aa2f28c88f8f8cef94080f82fc3f0f0f2f80884f04cfffff8f0f0",
  "0480f0888df820f4f0ececfc33b3f71f80f000f1f4ffffff1191f1ffffff1393f5ffffff1f91f133bbf3f1",
  "91f1bbbbfbfffffff9dff91993f1ffd3fffffbf93195f15dd5fff1d1ff1f91f111d5f93195f111bff133b3",
  "f71f91ff11f1fd"]

/-- Packed bitset 25 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask25 : Nat := sunMask% [
  "f7f7f7g17/df7dff7fff7f7f7fff7fffff5g14/dffdfff7f7ffdff5f7fff7fffff5ffffffffdg30/7f7fff",
  "7f5g150/77fffff7fff7fffffff7fff7defffffffdfdg30/6ffdf76ffffff6fff7feffff7ffdg23/dg13/7",
  "ffffffdg294/ceffcffeffefffffffdfffdffffffffeffeg12/eeeffefffffffefffeefeffdfffffdfefff",
  "dg19/dg10/edfffcfffffffeefffffeffcdfffff66fff6f7fff7fffffff5dff5f7fff7ffcffff7g15/efff",
  "ffffcdffd6fcff47g10/dfdfff5ecfffffcfffe55g10/edcffeffffff66eff6ffdffff7fff7g19/5f5fdg1",
  "9/dd5fdg14/dffdg17/dffd5fffdfdffffddfff7g11/dfdfdg18/ddfdffe6effff7eg15/d4cff6ffcff6g2",
  "5/ddffdffeff6ffdff5fffffffddffddffffffeeffeg12/edfffcffffffefefffefeff6f5fff7fffdfffff",
  "7fefffffffff7ffdffffefff5f6fffffffffdg20/6ff5f6fff7g13/6g12/dg23/effffeeff5f6dffdg13/7",
  "ffffffffdff7ffcffeffcff6ffffffffddg20/7ffff67feff6fffff7ffffff7fffffffddff5g13/ddg20/d",
  "ffdf7eefdg16/ddfdfffffffffdfdg13/eg16/effdffffdffdg12/dffdfffefdg16/ddfffffffffeg13/dg",
  "146/7ff7fffffffeg17/efff7fe7ffffffff7fffffffeg11/e7ff7fffffffefffffffff7ff7ff7g32/7ff7",
  "ffffffff7ff7fffdfffff7fff7g13/5fffffff5f5g11/5g17/dg11/df7fff7fdfdf5fdf7fffdfffff5g23/",
  "7fffffffdfdfffdf777f5g15/dddffdfffffffd5ff7ffffffff7g26/7ff7fff7g10/5df5fffdfdfff5g11/",
  "dddffffffff7ff7ffffd5fff7f5ffefedg16/dfffffcg17/ddffffeg23/cg11/cdffdffdg22/ddg27/5f7g",
  "20/d5fffffff7ff7ffffffdf7g20/6ff7fffff7fff7fffffff7ff5ff7fffcffffdg12/cg10/67fffffff7f",
  "f55f7fff5fff6g14/dfffd5dff7ffcff7f7fff7fffffffeeg10/efffeeffff6ffdff6f7fff7g14/cffed5g",
  "10/eccffeffffffeeffffeffffff7g23/dfdfdfdfffffffdg11/dffeeg11/cfffdeffffdeffffdfffffffc",
  "fdfdfeg43/dfdfffdfffdfdg15/dddfffeeg23/eg10/edfffffdfffffcffffeg35/eeg10/effffffedffff",
  "ffff66fff6g13/7fff7g11/677fff7fffff7g18/6ffff7fffffefeg17/effff7g23/66fff6effff6g151/7",
  "f7f7f7f7f7fffffffff7f7ffffffffe7f7g30/7fe7f77fe7f7f7fff7ffefff7g11/77g30/e7f7f7ffffeee",
  "ffeg20/effeg35/eefeffeffeffffeffffffeffeeefffffeeg15/eeg10/eefffeefeffeffffffeffffdfff",
  "ffefffffffffdfdg29/eg17/efffffdfffffdfffffedffdfffffffedg35/dffffffdg18/dg23/dg27/eg17",
  "/dcfffffeeg27/eeefffffcfffddg299/7fff7fffffff7g23/dfff5g17/dg17/dfffff7g12/7g12/dfffdg",
  "19/5ffff"]

/-- Packed bitset 26 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask26 : Nat := sunMask% [
  "fffff7g23/7g11/7fffff7g29/7fffff7g53/7g173/7g42/efffff7g10/7g47/7g365/eeg47/effffeg17/",
  "effffffeffff6g17/7fffff7g23/eg12/7fffff7g16/7g36/6ffffeg185/7fffffeg35/efffff7g41/eg17",
  "/6g15/7g19/efffffeg30/6ff7feg17/6g41/eeff7f6g41/eg36/7g10/7g18/7g41/eg316/efffffeg30/7",
  "g10/eg48/7g11/7g185/7g35/7g71/eg209/7g59/7g11/7g10/6g23/7g11/7g24/effffeg11/7g17/eg12/",
  "effffeffffffeg89/eg506/7f7fff7g13/7g53/7fffff7g18/7g32/7f7g35/eg35/eg23/eg41/efffffeg5",
  "9/eg47/eg168/eg449/"]

/-- Packed bitset 27 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask27 : Nat := sunMask% [
  "fffff7g35/7fffff7g29/7fffff7g53/7g173/7g42/efffffeg10/7g492/6ffff6g47/eg12/efffff7g16/",
  "7g24/eg11/6ffff6g275/eg17/eg173/7g59/7g60/eg287/7ff7g31/eg17/eg11/e7ff7fffffffefffffff",
  "ff7g38/7ff7g61/7g41/7g54/7g35/7ffffffff7g26/7ff7g53/7g11/7ffeg146/7g41/7g20/7ff7g56/7f",
  "fffffff7ff7ff7fffffff6g35/7g77/eg96/eg215/6ffff6g29/efffff7g24/6g10/eg24/7g23/6ffff6ff",
  "fff6g153/7fffff7g65/7g26/7g106/eg23/eg41/efffffeg59/eg162/eg53/eg449/"]

/-- Packed bitset 28 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask28 : Nat := sunMask% [
  "fffff7g23/7fffff7fffff7fffff7g29/7fffff7g47/7fffff7g150/7g22/7g42/6fffff7g10/7ffffff7g",
  "40/7g444/6ffff7g17/7fffff7g23/eg12/7fffff7g16/7eg11/7g23/6ffffeg156/eg28/7fffff6g41/7g",
  "36/effffeg12/effff6fffff7g66/6g65/eg77/7g23/7g11/7g41/eg65/eg221/7ff7g25/efff7feg29/e7",
  "ff7fffffffefffffffff7ff7ff7g32/7g11/7ff7g182/7g35/7g17/7g53/eg146/7g29/7ff7ffffffff7g4",
  "4/7ff7g32/effffffff7ff7ff7fffffff7g23/7fffff7fffff7g24/eg59/efffffeg83/eg506/7fffff7g2",
  "3/7f7g41/7fffff7ffffff7g11/7g32/7f7g71/eg23/eg41/efffffeg59/eg216/eg449/"]

/-- Packed bitset 29 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask29 : Nat := sunMask% [
  "fffff7g35/7fffff7g29/7fffff7g47/7fffff7g161/7g11/7g48/eg10/7g492/7ffff7fffff7g11/7g29/",
  "eg18/7g16/7eg23/effffeffffff6ffff6g455/7g11/7g53/efffff7ffffff7g52/7eg287/7ff7fffffffe",
  "g23/e7ffffffff7fffffffeg11/efff7g17/7ff7ff7g32/7ff7ffffffff7ff7g182/7g35/7g17/7g35/7g1",
  "7/eg146/7g41/7g29/7g11/7ff7ff7g41/7ff7ff7fffffff7g35/7g23/eg60/efffffeg59/eg23/eg215/6",
  "ffff7g29/efffff7g35/eg24/7g23/6ffff6fffff7g153/7fffff7g62/7ff7g26/7g106/eg23/eeg35/eff",
  "ffefffffeg17/eg41/eg162/eg406/7g41/7g12/7g41/"]

/-- Packed bitset 30 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask30 : Nat := sunMask% [
  "fff7f7g35/7fff7f7g27/7f7fffff7g45/7f7g167/7g11/7eg47/eg10/7fffff7g12/eg473/6ffff6fffff",
  "7g12/7g16/7fffff7effffeg11/effffff7g16/7g11/66g11/effffeffffff6ffff6ffffffeffffeg432/7",
  "g143/eg287/7ff7fefffffeg12/7g10/e7ffffffff7fffffffeg15/7g17/7g11/7g19/effffff7ff7g23/7",
  "f7g35/7g29/7g11/7fffffffff7f7g39/7f77g35/7g35/7g53/7g17/6ff7f7g18/6g20/7g26/7ffff7ffff",
  "f7fff7g14/6g35/effffffff7f7g30/7ffff7fff7g26/6ff7g11/7f7fffffffff7f7eg23/7ffffffff7g32",
  "/eg89/eg11/efffffefffffefffffeg47/eg23/eg29/eg76/eg41/eg59/effffff6ffff6g18/6g10/effff",
  "f7g35/eg24/6g23/6ffff6fffffeeffffeg147/7fffff7g62/7ff7g11/7g14/7g23/7ff7g169/eg12/eg28",
  "/eg11/eg35/eg36/eg16/eg23/eg36/eg28/6eg35/6ffff6g377/7g12/7g35/7fffff"]

/-- Packed bitset 31 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask31 : Nat := sunMask% [
  "fffff7g35/7fffff7g29/7fffff7g215/7g11/7g48/eg10/7g1500/7ff7fffffffeg23/e7ffffffff7ffff",
  "fffeg15/7g17/7g38/7ff7g25/7g35/7g41/7g51/7ff7g35/7g35/7g218/7g41/7g29/7g50/7ffffffff7g",
  "440/6ffff6g35/7g35/eg24/7g23/6ffffefffffeg153/7fffff7g62/7ff7g11/7g14/7g26/7g169/eg41/",
  "eg162/eg65/7g437/"]

/-- Packed bitset 32 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask32 : Nat := sunMask% [
  "g41/7fffff7g29/7fffff7g215/7g11/7g48/eg1511/7g10/eg24/7ffffffff7fffffffeg33/7g11/7g19/",
  "eg71/7g29/7g11/7fffffffff7f7g39/7ff7g35/7g35/7g148/7fffff7fff7g97/7fff7g26/7ff7g11/7f7",
  "fffffffff7f7g407/eg59/eg47/7g35/eg53/efffffeg159/7g77/7g14/7g196/eg41/eg47/eg114/eg65/",
  "7g382/7g12/7g35/7fffff"]

/-- Packed bitset 33 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask33 : Nat := sunMask% [
  "g41/7fffff7g29/7fffff7g47/7g167/7g11/7g48/eg503/6g10/7g36/effffeg18/7g16/7g29/eg11/6g5",
  "88/eg287/7g10/eg24/7ffffffff7fffffffeg15/7g17/7g11/7g29/7g158/7g35/7g35/7g71/eg188/7g2",
  "6/6ff7g11/7g11/7g35/7g152/eg47/eg23/eg215/7g34/efffff7g35/eg24/7g28/6g455/eg41/eg101/e",
  "g23/eg36/eg28/7g419/7g12/7g35/7fffff"]

/-- Packed bitset 34 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask34 : Nat := sunMask% [
  "g41/7fff7f7g27/7f7fffff7g47/7g167/7g11/7g48/eg29/eg1481/7g10/eg24/7ffffffff7fffffffeg3",
  "3/7g11/7g91/7g29/7g11/7fffffffff7f7g78/7g35/7g148/7fffff7g101/7fff7g26/6ff7g11/7f7ffff",
  "fffff7f7eg32/7g224/eg29/eg76/eg41/eg59/eg47/7g35/eg53/eg165/7g62/7ff7g11/7g211/eg41/eg",
  "47/eg36/eg16/eg23/eg36/eg28/6eg35/eg382/7g12/7g35/7fffff"]

/-- Packed bitset 35 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask35 : Nat := sunMask% [
  "7ff7f7f7f7ffffffff5ffff5d7fff7fff7f777fff7f7f7f7ffffffdg10/df7f7ff7ff7f5fffff757g11/7f",
  "ffdg15/7f5ffffff7ff7f7fffff7g150/7fffff67g16/ceg40/4fffff6ffffff6ffffc6ffff7g11/eg12/7",
  "g22/ceg148/6cf7ffcdf7ffffffff55fff55ffff7fffff4g12/6ef7f6cffffffcfffec5f7fffffffcf7fff",
  "44ffff44cg10/5g12/5f7f4ffffff6ff7f6fff7f654fff4g144/7ef7f7d5f7fffffffff5fff576fff7ffff",
  "ff67fffefff7f7fff7f6fffffffcffffccffff7ff7ffffffff44f7f5ecf7fff5fff545g11/dfffeffffff6",
  "6fff6fff7f6g13/5dfffffffff55fffdg19/5d7fdfffffffdfffffffffdffffffffdffdffffff5fd7ff7dd",
  "ffffdfffdf7g11/5f7fdg18/ddffffeeffffc5dg15/c5fff6ffdff6g17/7cg12/5dfffffdff4fffffed5df",
  "f5dfdffff7fff7g13/4dff4g11/eeffff6f4fff7fdffff5ddg15/5cdg16/ddfff7g17/7cdfff7g11/5fdg2",
  "8/eg11/effffffdfff5eg10/5g11/5fdg15/7fffffffdfffffffffdfdfffffffff5fffffffdg15/7g25/dg",
  "21/dfffffeef7ffc7f7ffffffffdfdffdf7ffffffd7fdf6g11/ef7fffedffffffffdc6f7ffefd7fdffffff",
  "c6f7ffcfd7g21/7dfffffffffe6f7ffffdffffff7fdg144/6ff7g20/6ffffefff7fe6ffffefff7ff6ff7ff",
  "eg10/e6ff7ffeffffeffffffeff7ff7ff7ffffffffeg23/7ff7fffff7ff6ff7feg145/dg16/5ddfff55fff",
  "fffdfff7g35/7ffffff7ffffd5dfff5dfffff5fffff5g11/5dfffffffff77ffffffdffff7ffffefffffcfd",
  "fffffffffdfdfffffdfffffdg11/dfffffffffdddfffffffffddffffffdg11/dfffdddffffdffffeg13/dg",
  "21/effffffff7ffddg10/55fffff5fffffff7ff6efffff5f7ff6eg22/6ff7fff7ffffe4f7ff5ff7fffffff",
  "f4g23/eefffffff7ff44f7ff6dfff7g12/dfdfffd5dff7ffdff777fff7ffffffefffffeddffffffffe6fff",
  "ffffdff6f7g10/5ddffffffff755dg21/efffffeffff667fff6ffffff4g11/ddfffdf5fff7g13/7fff76ef",
  "ff7ecfffffcfffd4cffff6ffffdf7fff754fff5feg34/eg10/75efff5ecffffcddfffffffffdddfffeefff",
  "fffdg15/efffffcddffffcffffccdfffffdg27/eg12/eg10/eeffffefffffcfffff6ffff7g17/766fffeff",
  "fff66ffff6fffff76efff6g11/e67ffff6ffffeffffff6g12/7fff76g12/7fff7ffffff66fff6fffff76ff",
  "ffeefffff6ff7g13/76ffff7fff7fefffffeffffff7ff7f7eg10/e6ff7ff6ffff6g12/6ff7fffffff77g23",
  "/eff7f6eff7f66ff7f7fdg16/dfdffdg11/efffffffddffdfeg15/dffffffffdffcfefffcdcdffcdfdffff",
  "dfffddddg14/dfffffffeffffffdffedffffcfeg34/eefffeg13/efffffefffeeg12/efffeeefffeeeg23/",
  "eg10/eefffefffffeeefffeg18/dfdffdefdfffffffffeffffeffdffffffffeefdfffffffffdg10/cfffff",
  "cffdffddfdffffffffdffdg11/dfffffffffeffffeffffffcffffdedfff5g12/dfdff5g11/cfeffffffdff",
  "feff7f6fefffffffffecddfffeg17/ccd7fff7fff7cfdg21/eefffeffdfffeef7g296/ddg10/57fff5g12/",
  "7ffff7f5fff7g17/d5dg15/d75fff55dfffff5ffff5g12/5fff5ffffff7ffff7fffffff5ffff"]

/-- Packed bitset 36 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask36 : Nat := sunMask% [
  "fff7f7f7f7g15/7fff7fff7f7f7fff7g23/dfff7fffffff5fffff7g13/7fffdg35/7g150/7ffffff7g16/d",
  "eg40/4fffff7ffffff6fffffeffff7g47/dg437/7efff7f7g15/7f6fff7ffffff77g15/eg18/7g17/ecfff",
  "ff7ffff55g33/6g49/ddffdg17/dg20/dffffdfffffffffdf7g34/ddffffeefffff7g16/d5fff6ffdff6g3",
  "8/dff5fffffefddfffdffffff7fff7g30/effff6f5fff7g24/dg41/7g71/dg41/7fffffffdg21/7g23/7g4",
  "7/dfffffeeg33/dg30/cfffffeffffdg12/cg43/dffffffffdg144/7ff7g25/efff7feg29/e7ff7fffffff",
  "efffffffff7ff7ff7g44/7ff7g170/d7ffffffdg46/7fffffddfff5dfffff5fffff5g30/dffff7ffffeg25",
  "/dg17/dg29/dg11/dfffdg56/7g29/7ff7ffffffdf7ffeeg25/7fff7g10/7ff7g41/7ff5df7ffedfff7g18",
  "/d5fff7fffff7f7fff7g23/eeg10/6f7g21/7d5g28/effffff7fff7g25/dg22/eeg11/cfffdcfffffeffff",
  "dfffffffcfffffeg51/dg467/eg41/eg59/efffffffeg63/eeg12/efffffffffeeeg45/eg32/dg26/eg12/",
  "dg10/cfffffcffdg14/dg42/effff5g29/eg30/efdg22/cg42/dg333/7ffff7fdg21/dg17/dfdg16/7g36/",
  "5ffff"]

/-- Packed bitset 37 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask37 : Nat := sunMask% [
  "fffff7fff7g23/7f7fffff7fffff7g29/7fffff7g45/7f7g444/6ffffffff7g13/5dg10/4g12/effffeg11",
  "/efff7fffffffdfffff5fffff46g28/4fffffffff7ffffffff5ffffdg144/7ffff7g17/5g29/eg12/dffff",
  "f7g16/5eg11/5g16/eg11/6g35/dg20/dffdg17/dg18/5fdg14/dg17/dg18/dfffffeg31/dg41/dff5ffff",
  "feffdffddg10/7g17/dg12/effffeg72/7g71/dg25/dg53/dg15/7g25/dg21/dg25/dffdg11/dg29/ddfff",
  "ffffdffdffffffcfffffdg25/dg26/dg144/7g32/7ff7ffffffff7g19/e7ff7g17/7ff7ff7g35/7fffffff",
  "f7ff7g170/dfffffffdg39/7g17/5g25/dg27/eg19/dg23/dg41/dfffdg25/dg60/7ff7ffffffff7g26/7f",
  "f7ffffffffeff7ff5ff7ffffffffdg32/7ff5ff7fffffff7g14/dfffdfffffffdff7fffff7ffffffeg16/e",
  "ffffffffdff7g54/eg34/dg24/eg16/dg11/dffffffdffffdg53/dg20/dg11/dg41/dg69/7ffff7g17/7g1",
  "1/67ffff7g11/eg12/7g35/7g16/7g11/6g365/eg17/eeffffeeg40/efffffeg29/dg29/eg23/dfffffcff",
  "ffffdg10/dg29/effffffdg10/7g17/5g11/eg30/dg23/dg50/7g337/7g17/dg17/d7ffff7g12/7g16/dg2",
  "4/"]

/-- Packed bitset 38 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask38 : Nat := sunMask% [
  "fffffff7f7g14/d7fff7fff7f7f7fff7g23/dfff7fffff7f5fffff7g13/7fffdg193/7g58/cg12/6ffffe6",
  "g52/dg149/efffffedf7g13/7fffff7g31/cfffecff7fffffffcfffff4fffff7ecg43/7fef7fff5g149/7f",
  "5f7g13/7f7fff7fffffff7g37/7g14/edf7fff7fffff7g31/7g15/5dg34/ddffdfffffffdfffffffffdfff",
  "fffffdg16/ddffffffffdf7g34/dfffffeeffffe5dg15/c5fff6ffdff6g32/dfffffdffcfffffff7fff7df",
  "dffff7fff7g30/effffefffff7g24/dcg18/dg23/dg69/dg61/dfffffffffdg71/dffffffeffffe7f7g15/",
  "7g29/edffffffffdcff7ffeff7fdfffffff6f7ffcfd7g49/dg144/eg23/effffeg35/eefffffeffffeffff",
  "ffeg204/dg30/dg64/dfffffdg30/dfffffffffefffffffdg23/dg22/dg18/dg213/edfff7g18/d5ffffff",
  "fff7f7fff7g13/dfffffffffeg11/6f7g11/dg11/5g35/7fff7g25/7fff7g17/7fffffffdfffffcfffdcg1",
  "0/df7fff7f7fff7feg51/7g294/eff7g19/7g35/eeff7ffeffff6g15/7fffffff7g30/eff7fefffff7g35/",
  "eg41/efffffffefffeg47/eg61/efffffffffeeg12/efffffffffeeeg45/eg72/dg10/cg12/dfdffffffff",
  "dg42/eg34/eg29/eefffffeg17/eeg347/dg33/7fdg21/ddg16/df7ffffddg47/5ffff"]

/-- Packed bitset 39 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask39 : Nat := sunMask% [
  "fffffff7f7g23/7f7f7fff7fff7g29/7f7fffff7f7g11/7g31/7f7g163/7g58/dg12/6g22/eg35/cg149/e",
  "cfffffdg10/d5fffdg53/df7fff5cffff4eeg27/4g18/d5fff4g149/7fdf7g27/7fffffff7f7g18/dfffff",
  "fff7fffffffffdfffdedfffff5fff5eg24/7fff7fff7g15/7dfffffffffd7fffdg20/dffdg17/dffffffff",
  "dfffffffffdfdg14/df7g15/dg18/dfffffeefffff5dg16/dffffffdg35/dfffffdffdfffffef5dff5dfff",
  "fff7fff7g14/dff5g12/effffefffff7g24/dg59/dg53/dg23/dfdg95/dg21/dffffffefffff7g12/dffdg",
  "41/ddg10/dffffffc6f7ffcff7g22/dg10/6f7g13/dg177/7g35/7g17/7fffff7g41/7g184/dg46/7fffff",
  "5dffffdfffff5g18/dg17/dffff7ffffefffffffdfffffffffdfdg11/dg33/dfffffffdg11/dg10/dffffe",
  "g35/eg38/7g11/7g29/7fff7g55/7fff7ffffedg16/dfdfffddffffffdffff7g36/dffff7g23/5dg34/7g2",
  "2/ddfffdg53/df7fff7d5fff5feg349/7g13/7g45/7fffffff7g12/eff7fffffff7g27/7f7eff7fffffff7",
  "g79/efffffeg220/dfdffdeg19/dg21/dg10/dfffffcffffffdg10/dg29/effffffcffffdeg22/dg11/cg5",
  "4/eef7ffffffffeg35/eg437/"]

/-- Packed bitset 40 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask40 : Nat := sunMask% [
  "7ffff7f7f7f7g12/7fffff7ff7f777fff7fff7f7g24/7ff7f7fffff777fffffff7fff7g10/7ff7g15/7f7f",
  "7ffffff77g155/7fff6g12/eefffffffffeg43/6g10/eg11/eefffff6g11/efff6g12/eeg148/6cdffdf5f",
  "ff4fffffff5dffd7g10/4g12/6efff6g13/5dfffffdffdf5fff56fdff4feg27/4g18/74fffcg144/6ffff7",
  "fdfff7g18/6fffff77fff7fffff76ffff7g13/dffff7ffffffdfffffdfff7effffff5fff76fffffeg18/7f",
  "ff7g19/7dffdfffffff7dffd77g18/dffdg17/dffffff7fdffffefffc6fdffceg10/d66fffffefffffffff",
  "cfffffcfefffeeffffdeeffff6efff7f5dg16/5ffff6fdfff77g10/6ffff6g13/5dfffffdff5fffffe64df",
  "f56ffffff7fff7ffffff7cffffffdff5f6fff6ffffffefdffcffffff7g47/7g23/7g11/7g23/7g29/7g12/",
  "5g12/dffffcg10/77g11/eg24/dffff5g11/eg18/dfffffdffffcg17/4fffffedffffffffcg18/effffcg1",
  "3/efffeg11/dfeffffffdffdffffffeeg33/efefffffeg15/cffffffffdg26/dg47/dffdffdg20/dg33/7c",
  "g22/75ffff7ff7ff77fffffff7fd7efffeg15/7g15/4f7fc7ffffff5f7fffefffffeg11/6fffff6f7fffff",
  "7fdfcg149/edg22/cffff7fdfff7g35/7ffffff7fffff5dfff7efffff5g10/75dfffffdg10/effffffdfff",
  "f6ffffffdff5f7dg11/dffdffffffffdff5fffff7ffdffdg19/5fffffffff7fdffffffdffdfffffff5fff5",
  "g14/dff5f7fff7g19/cdff5fddffcg13/5ffff7fd7f57ffff7ffd7ff6eg22/7ff7fff5fff7eed7f46fffff",
  "fff7f5eedg20/dfffffffff7fff4fffcfdg18/dfff75ffff6fdfff77g10/eg25/dffff5g23/ddffffdg11/",
  "5g10/eg11/eefff7fffff5fffffffdfffdf7fffffff7g11/7fdeef7f7g13/efffffffffdf7fff7f5fff5fe",
  "g10/e6ffffe4f7fffffffff6f7f7g11/dfefffdfddff5g13/ddfffffffff7fd7f4fffffffff7f77ff7f7g1",
  "1/dfeffff7fdffdfffff4g18/7effff7cf7fffff7fffcf7fffef7fffff7fd7effff7ffff7fffffefffffff",
  "7ffff76ffff7fffff77fff7ffffff7efffeg13/7g34/76g17/efffff6fff6ffffff7g156/7g22/7ff7g11/",
  "7fffeg17/6f7ff7ff7fff6fffff6f7ff7g12/6ffff77g11/6f7fffff7g169/effffffffdfffeg19/dfffff",
  "fffeg14/dg14/eg26/dg20/effffffeg10/7fff7f4g11/5ffffffeffffcg11/dg29/dfffff6ffffffeff7f",
  "ffff7f7efffffeff7g26/eg300/ddffdfffffff7dg16/7fffffffff5g17/dffffffffdffffffffd7dfff5f",
  "ffffff5ffff7fdfff75dfffffdffdf5fff5fffff7ffdfff7ffffd"]

/-- Packed bitset 41 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask41 : Nat := sunMask% [
  "fffff7fff7f7g29/7fff7f7g27/7f7fffff7g45/7f7g180/eg77/eg185/6g10/7g12/7g10/eg12/eg34/7f",
  "ffff6g29/6g18/7ffffeg144/7ffff7fffff7g35/7g24/7g16/7eg10/76g28/7g372/7g11/7g53/7g233/e",
  "g203/7g23/7g11/7ffffffff7fffffffeg15/7g17/7ff7ffffffff7g29/7g230/7g17/7g202/7g30/7ffff",
  "7fff7g26/7ff7g11/7f7fffffffff7f7eg32/7g56/eg83/eg59/eg53/eg185/7ffff7g18/7g11/7ffff7g6",
  "0/7g28/6g455/eg12/eg28/eg29/eg47/effffffeg16/eg23/eg57/7fffff7ffeg35/eg340/7g36/7ffff7",
  "g12/7g35/7fffff"]

/-- Packed bitset 42 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask42 : Nat := sunMask% [
  "fffffffff7f7g29/7fff7f7g35/7g27/7g17/7f7g167/7g12/eg77/eg35/eg160/7g12/7g10/eg12/eg34/",
  "76ffff6g29/6g18/7ffffeg875/eg23/eg17/eg30/eg34/eg23/eg144/7g23/7g11/7ffffffff7fffffffe",
  "g15/7g17/7g11/7g29/7g194/7g71/7g154/7g60/7ffff7fff7g41/7f7fffffffff7f7eg89/eg274/eg47/",
  "eg101/7g89/eg243/7g20/7g20/7g169/eg12/eg28/eg29/eg47/effffffeg40/eg63/7f7efffffeff7g26",
  "/eg340/7g41/7g18/7g22/7ffffff7fffff"]

/-- Packed bitset 43 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask43 : Nat := sunMask% [
  "fffffff7f7g23/7f7f7fff7fff7f7g35/7f7g45/7fffffff7g155/7g71/6g10/eg11/eeg17/eg16/eg149/",
  "ecfffffdg11/5fffdg43/dg11/7fff5effff4feg27/4g19/5fffcg149/7fdg29/7fff7fffff7g37/dfff7e",
  "ffffff5fff7eg24/7fff7g20/dg14/dg20/dffdg17/dg13/effffefdffceg10/dg17/cfffffefefffeefff",
  "ffefffffeefffff5dg16/dffffffdg34/ddg14/ee4dff5effffff7fff7g14/dff5f6fff6ffffffeffffeg1",
  "70/dg16/7g41/7g11/eg24/dffffeg23/eg33/cg29/dfeg16/eeg35/efffffeg15/dg177/7fff7fffffff7",
  "g39/7f7fefffffff7f7g21/7fffff7f7fffff7g153/eg30/dg52/5fffffefffff5g18/dg22/7fffffffffd",
  "g17/dffffffffdffdg31/dg18/dffdfffffffdfffdg14/dffdg29/7g27/7f7fffff7fff7g33/7fff7fff7f",
  "7fffffffff7f7g33/7fff7fffffdg18/dffffdffffffdffff7g41/7g23/ddg16/5g41/dfffdfffffffff7g",
  "11/7fdg19/eg11/7fff7f5fff5feg11/6g17/6f7g123/eg17/eg389/efffffeg35/eg190/eg19/dg38/eg4",
  "7/effffffeg28/dg11/cg11/dg35/effffffeff7fffff7ffeg35/eg437/"]

/-- Packed bitset 44 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask44 : Nat := sunMask% [
  "7ffffffff7f7g24/7ffff7fff7f7g35/77ffffffff7g37/7ffffff7g239/eg11/eg35/eg160/7ffffffffd",
  "fff7g10/eg12/eg34/76fdff6g29/6g18/7ffffeg296/dffdg32/dffdg17/dg18/efdffceg28/cg11/eeff",
  "ffdeg313/dg95/dg179/dg26/dg47/dffdffdg54/7g23/7g11/7ffffffff7fdfffffeg33/7fc7ffffffff7",
  "g29/7fffffffdg152/dg29/dg53/dfff7g55/dg20/dffffffffdffdfffff7ffdffdg38/dffdg11/5g14/df",
  "f7g35/eg33/7g37/7eff7f7effffffff7f7eg40/eg20/dfff7fffffffdfff7g67/dg50/5g11/dg23/dg35/",
  "7fffff5g86/dffeg47/eg33/7fffff7g607/eg12/eg19/dffffffffeg14/dg62/effffffeg16/dg18/efff",
  "fcg11/dg35/effffffeff7fffff7ffeg35/eg437/"]

/-- Packed bitset 45 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask45 : Nat := sunMask% [
  "55f555f5f555d5f5557ff777d5fd55ffffff77ff77fdff5777f77755f555f5f555ffffff55f57577f7f7g1",
  "6/dd55f555f5f55g13/55f5f75ff75555fd576676ef667ff666f7e6ffffff6f7ee6667ee7667ee6fe76e66",
  "676e66676fef676e6f676e6fefefeffffff6f77f666f6f6effeee7676e6f676e6g12/6776f7ffffff67f6e",
  "7fffffff6564f66g16/defeef667e6fff544f57557fcefddff6544f46546f5755df66f66f66776f565ffff",
  "fffff46744ff6766g19/4ff44f47d44f46ff4f47ff4446ff447fff774fff4c46ff6466ff66ffff4456ff74",
  "46ff74f6ff4446ff7446ff4446ff44ffffff46fffcffffffceffffffff64g12/cefffd4fffe447ff44ffff",
  "ffc4f744c4f544ffff77c6fe44ccfcede6ff66fcf4c4d4f464e4f4f5f4f44fc6f466c4fc44c5f6c4f7ff7f",
  "ccfcfcffffccc4f444f4f444g12/c4f4f4fffe44e5f444ffffff4fc444g12/5ffdf54fec646fee66ffcfe4",
  "4ff46f4fc45fffc445dfccfdffc5444ff6446ff7664fc4fcffffff5ff5d5ffccccg12/4fc4f6fff5444fc4",
  "444474454464c44ff54cffffff646c444fec64666efffcf74f446474446cf4f46565466c645f6444g12/44",
  "64f4ffffff4466f4fcfeccg12/4664f6fff46445ec4444e44544c44444f5447ff77764ec4454ec6466fe66",
  "fcc44444cc74cdccdcf5dd55ffffff44c44444f74466ff6657d7f5efcdfcf6e666g24/5ff55547ccc6c464",
  "5fc44474c6f554ff7f77c46f74f4ecf4ef6f76fc4f54c44474c44474f44654c664f4c6447cccff54e6677f",
  "f666f6efccfcc66454ff44d4g12/d444f4ffffffc5c656g144/447ff54644f45cf5f47f7ff7666ff666eef",
  "e77fff7fecefc54f4fffffffff454f44644f4ffffffccfefc667fff44e4f5efccfc446cf4f555f5g12/444",
  "4f44ffef5cdccfc447ff544564c66f7767ff777457e44g15/4f4545464445454f455454effef6454544ff6",
  "f56677664654f4efdecc467444f47544g12/4454f65ff55545d444g144/cfeccdfffffffffdddffffffcfe",
  "ccccfecg14/cfdcecefccdcffefeeefcceccfccfccffeccefefefdffdfdffcccfffecccffccccg12/cfcdf",
  "ccffcccefdcfd446445444c4444f5f4ffffff446d44f4ec64f66e76ffffff444464fffffff44c4447ffe5c",
  "cfecc44f6f47f7777c44cf4efcccc446fc4f44445g12/4444f47ff445ddcccc4ff665fc5665ffffff7f777",
  "74e7ef56f7e657f7f77fe76674f56655cd675fd56656e56f54cd6655df7756f77674c56f5fffeedcc76f5f",
  "d5665g12/4c56ff4ff6e5cdf6e5c6644fcccccfc6ffffff777fc46c4fc46c6fee6e6ffcf44fc4446fd5555",
  "fff666ff6646ff445ffc4ff4fe6676fc46fffeffccfcf644ff4444g13/d444ffcff44fcfc44g145/44f655",
  "55fe5444f75fffffff45fe55f5ff75e6fe76ffffff44fe7464f654f4f6544ef674f6f67655f75566f77667",
  "fff6effefe54f65ff4f674g12/cffefccffedc65f674ecefcf7ee6664ff544ffffff5dff554cec6f6eeef6",
  "fcc44f4dc4645dd555fcc4445fdf755dd5d54cf6447ff777fcc4f4ffeefe4de444fcf644g12/4ec4f46ff6",
  "666fe666g144/d4ff4554ff4654ff4fffff7754ff445fff74f6ff76ffff445fff6f55ff54f4ff445fff64d",
  "cffcc74fff477ff7f54fff4ffffcc56ff44f5ff44g12/7cfff45fff4455ff4464e45d44445544f555fffff",
  "f446c75ffffff676e7fff445f444675444455ff44f557557544f45544f655eeefff44c4f5ffccdd566f55f",
  "f44d5g12/4464f54ff455e5c45544644546444654f5f47f7f77446c64456c64fffffffd4454444465ccccf",
  "cf4c44ff64464444cf44fff54666f66cffffcefccccfffffff77777g12/4444f4fff76645c4ffffffff446",
  "fc444f5d4ffffff446cfcf46ee4fffffffc64c45775f54464d4f4e4c44664e44ff4c464f6cf6f67e64466f",
  "4efecfc4c74c4f464c4g12/5664f44ff4e445e4c644e4c54644c466f7e67f77fff46ecf446cfc667ee6fc4",
  "4e44444e4ccecdcf44ff45755f54444c6ffffffe667e6444ff4fffddd5c64c4f446c4g12/4cc4fc6ff5c46",
  "7e7e65f7f57ffffff66ff66ffffffccefce446f6eeeefeffc4f46444f766f4f56f66f665e4f66ccdfce45f",
  "f4ef6ff66666ff6ffffff446f4ef44f4eg12/44cff6ffffff67ef6644efc545ff6444ff45ffff77c4ef4c5",
  "cef6466ef66fcefcc46cf65cccfdcf4cf4446cf6444cf4444ff44efffee44cfffffffff44ef44f4cf44g12",
  "/44cffc4fff4445cf4444e44544c44444f5447ff77744ec4455ee6666ef66fcc4444fe46444c454f5c4c45",
  "fd57544f44544f646ffffff44f4fcefdcccfffffff4d4c4g12/44c4f44ff44645ce4444646dd555f554f56",
  "f7f7777667ff644fc64666e66fc446f5c4464444c74f44c6546466466f66e4ff6646767664444f4ffffff4",
  "47464f44464g12/444ff44ff66445c464"]

/-- Packed bitset 46 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask46 : Nat := sunMask% [
  "55f555f5f55555f5557ff77755fd55ffffff77ff77fdff5577f77755f555f5f555ffffff55f55577f7f7g1",
  "6/dd55f555f5f55g13/55f5f55ff55555f5556676ef667fe666f7e6ffffff6f7ee6667ee6667ee6fe76e66",
  "676e66676f6f676e6f676e6fefeeeffffff6f77e666f6f6effeee6676e6f676e6g12/6676f7ffffff67f6e",
  "7fffffff6544f46f5g14/cefcef667e6ffe544f57557fcefcdff6544f46546f57555f66f66f66776f465ff",
  "fffffff46744ff6766g19/4ff44f47d44f46ff4f46ff4446ff447fff774fff4446ff6466ff66feff4446ff",
  "6446ff54f6ff4446ff6446ff4446ff44ffffff46fff4ffffff46ffffffff44g12/cefffd4fff4447ff44ff",
  "ffffc4f444c4f544ffff77c4fc44ccfcece6ff66fcf444c4f464c4f4f4f4f44fc6f464c4f444c4f644f7f7",
  "7fccfcfcefffccc4f444f4f444g12/c4f4f4fff444c5f444ffffff4fc444g12/5ffdf54fec646fee66ffcf",
  "444ff46f4fc45fffc444cfccfcffc4444ff6446fe7664fc4f4ffffff5ff555ffccccg12/4fc4f4fff4444f",
  "c4444464454464444ff544ffffff446c444f6c64666efffcf44f4464644464f4f464444664644f6444g12/",
  "4464f4ffffff4464f4fcfcccg12/4464f4fff44445e44444e44544c44444f5447ff77744ec4444ec6466ee",
  "66fcc44444c464ccccdcf5d555ffffff44c44444f64466e76655d5f5efccccf6e666g24/5ff55545c444c4",
  "645fc44454c4f554ff7f77c46f54f46cf4ef6e76fc4f54c44474c44454f44454c64474c44454c4ff54e667",
  "7fe666f6efccfcc46454ff4454g12/c444f4ffffffc5c454g144/446ff54444f444f5f47f7ff7666ef6666",
  "ef6777ff7fcccfc44f4fffffffff444f44644f4ffffffccfefc666fff4444f5efccfc4464f4f555f5g12/4",
  "444f44ff4f5cdccfc447ff544544466f7667ff777447c44g15/4f4445464445454f4544446ff6f4454444f",
  "f6f56677664454f4efdccc447444f45444g12/4454f45ff55545d444g144/cfeccdffffffdffdddffffffc",
  "feccccfecg14/cfcceccfccdcffefeecfcceccfccfccffeccefefefdffdfdefcccfffecccffccccg12/cfc",
  "cfccffccccfccfd44644544444444f5f4ffffff446c44f46c64f66e66ffffff444464fffffff4444446ff6",
  "5ccfccc44f6f47777774444f4efcccc446f44f44445g12/4444f44ff445cdcccc4ff665fc5665ffffff7f7",
  "7774c7ef54f7e657f7f77fe76674f56654c5675fc56654e56f54c56655df7756e77674c56f5fffeed4c76f",
  "5fc5665g12/4c56ff4ff6654dd665c4644fcccccfc4ffffff777fc46c4fc46c6fe66e6ffcf44fc4446fd55",
  "55fff666ff6446ff444ffc4ff4fe6676fc44fffeffccfcf644ff4444g13/c444ffcff44fc5c44g145/44f6",
  "5544f65444f75fffffff44fe54f5ff7566fe76ffffff44f67444f654f4f65446f674f6f67655f75566f776",
  "66fff6effefe44f65ff4f654g12/cffefccffedc45f654ccefcf6ee6664ff544ffffff5dff554cec6f6eee",
  "f6fcc44f4cc4645dd555fcc4445fdf755dd5554cf6447ff777fcc4f4efeefe4ce444fcf444g12/4cc4f46f",
  "f6666fe666g144/54ff4554ff4454ff4f7fff7754ff445fff64f6ff66ffff445fff6f54ff54f4ff445fff6",
  "4dcffcc54fff477ff7754fff4ffffcc54ff44f4ff44g12/54fff45fff4455ff4444645544445544f555fff",
  "fff446c55ffffff666e7fff445f444475444455ff44f557557544f45544f655eeefff4444f5ffccdd446f5",
  "5ff4455g12/4444f54ff45545c45544644544444444f5f47f7f77446c44446c64fffffffc4444444464ccc",
  "cdcf4444ff644644444f44fff44666766cffffcefccccfffffff77777g12/4444f4fff66645c4ffffffff4",
  "46fc444f5c4ffffff446cf4f46ce4fffffffc64c45575f54464d4f464c44664e44ff4c444f6cf6f67e6446",
  "4f4efecfc4464c4f464c4g12/4464f44ff4c445e4c44464c54444c466f7e67f77fff46ccf446ce4666ee6f",
  "c44c44444e4ccccdcf44ff45755f54444c4ffffff6667e6444ff4fffddd4464c4f444c4g12/4444f44ff4c",
  "467e6e65f7f57ffffff66ff66ffffffccefce446f66eeefeffc4f46444f664f4f56f66f66464f66cccfce4",
  "4ff46f6ff66666ff6ffffff446f46f44f46g12/444ff6ffffff67ef6644ef4544ff4444ff447fff7744ef4",
  "444ef6466ef66fccfcc44cf64cccfdcf4cf4446cf6444cf4444ff44efefee44cfffffffff44ef44f4cf44g",
  "12/44cff44fff4445cf4444e44544c44444f5447ff77744ec4444ec6466ef66fcc4444fc46444c454f4c44",
  "45fd57544f44544f644ffffff44f4f4efccccfffffff4c444g12/44c4f44ff44445c44444646555557544f",
  "56f7f7777666ff644fc64666e66fc446f444464444474f4446446446466f6664ff6646667664444f4fffff",
  "f446464f44464g12/444ff44ff46445c464"]

/-- Packed bitset 47 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask47 : Nat := sunMask% [
  "ddfff7g12/7g22/7g12/ddfffffdg10/5dfff5g25/dfffdfdg22/5ffff7ffffff76f7fffffffff7g13/efe",
  "66fff766fef7fefff6ffffff6efffefefefefffffffefffeg18/effefef7fffff6fff6g42/eg17/dffffff",
  "f7effff55g20/4fdfffdfdffffff6ffff77ff5f5g11/75g26/4ffcfffffffff6g10/cg17/57fff5g18/66f",
  "ff7feg17/eg10/57g21/5g43/5g16/dcfcfffffffffef7fffffffff4fffffcf4ffdffcfff4g11/7ffffdcf",
  "cg194/dcg10/dg17/cffefce6eefffcf7fffffffffd7ffeff7fffffffffdf6ffcg12/c66efdfffffff57ff",
  "dfcfffcg21/efefffffffdg11/5g11/dfdff75fdfd7ffffffdf7fdg25/7g11/7ffff77f7fdfffdfdf7g28/",
  "7ffdffffffffd47fffffffffd7g11/cfffcf4fdf6g11/4ffffffe45ff6fddfffcff5f4c65ffcfcfffcf777",
  "g10/ddfff777ffff7ff4g174/5f7g17/7fffffffffeffeff7fffffffcg17/55ff4fccg11/effff7fff5ff7",
  "ffefdcffff7dg26/4ffeg62/ccdffffcdfffcffffffcg11/effffeefeffefdefffffffdfcfffdg18/dg179",
  "/effffeeffeg20/effffeffffffeffefefffffefffffeg29/eg63/cfcfefefeg19/cfefefffffffcfffcfc",
  "fefcfffffffefefffffffcfdfffdg27/cffffffff5ff7f7g12/7f7fffcefefd6ffeffff7ff7feg11/cdff7",
  "fdffff6fd6f7ecdffdfff7fdff77ff5f57f5fffffffdfffffddg34/66fffffffffe7ffffff7ffffdfdffe4",
  "fcfffe6eg15/57fffff6efffffdfffc6g10/77ffff46fffeffcffff7dfff4eg21/effeg153/7f7f7ffffff",
  "cdg10/dffffffdfff7fffff7g12/ecfffffcf6fffff6fff6fff7f5f7fff7fff7f7fff7effefff5f7fffcff",
  "f7g18/cffeg20/cg11/ddfffffcfdfffffffffcfdffffffffddfffffccfffffffffdddffffcg11/ccfffff",
  "eg10/dg22/eg301/eg33/677eg14/667ff7ffffff7fffff66fff7f6f6fffeeffff7f6f7ffeffff77ffffff",
  "ff7g18/7ffef7g162/cdg17/cfffefffffffeeffeffffffdcfffefcfefecfecfefffffffcfeffffeffefde",
  "effefeefefffdfffeeffeg18/dffffefffffff4f7f7g12/7f7ffffffeff47fcfc777ff7fefff6ffffffccf",
  "ffefc5ffe5ff5f5g13/677f6445ff5fffffffd75fdf47ff6g18/6ffff6g18/e7g16/76fffeeefffffefff7",
  "g18/7ffff6fffffff7fffff6fff66efff7fffffff7fffff7fffeg32/efffffffffeg11/efefff7ffff66fe",
  "ff6ffeffeffffffeffffeffffff6ffff67ffff7fffffefffffe6feg20/7g18/6g12/4e7f7ffffffe7ffff7",
  "fffffecfefe55fff77feff6fcc7f4g14/c6ff5fd7f5fffffff6f6feg12/efdefcfffffffcdffcg18/4ffff",
  "6ffffff5467g14/7f7ffffefffe4ffcff77fff7ff67ffffffffccdffefc5g18/6fcf777g15/57dfffcfffc",
  "g21/ef7ffffff"]

/-- Packed bitset 48 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask48 : Nat := sunMask% [
  "g174/eg23/6g41/eg91/55g26/dffffffff6fffff7ff5fdg11/75g29/dg62/6ffff7g30/7g22/7g63/eg29",
  "/cffdffeg23/eg206/dg17/effeg38/dg17/cg16/dfffffdg123/7fffffdg98/efffffffdffffff5g28/dd",
  "ffff77ffff7g207/effeg10/cg21/4fccg20/7ff7ffefdfffff7dg94/dfffffdfffcg23/effeffeffeffff",
  "fffdfffffdg204/eg23/eg238/7g12/7f7fffdfffffeffeg32/6g10/dfffffdffffff5f5ff5g68/7ffffff",
  "dg28/7g12/dg22/7g11/7dg187/7g18/dg10/7g27/eg13/7g11/7fffff7effeg89/dg16/cg35/eg389/7g3",
  "6/6ffffefffff7g195/dg41/dffffffffeffdfecg23/effefeefffffdg68/effeg13/7ffffffcfffffffdf",
  "ffdff5fdg15/7ffcf5ff5ffffffff77fdff7ff7g77/7g42/eg107/eg11/6fffff7g218/7g16/7g23/7ffff",
  "fffffdfdfffffdg20/dfff7g16/7dfffffffdg23/7ffffff"]

/-- Packed bitset 49 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask49 : Nat := sunMask% [
  "g145/eg28/6effffeefffffeg10/6efffffeg11/eg22/eg12/eg64/dfffffff7effffddg20/4fdfffffdff",
  "ffff6fffff7ff5fdg11/75g29/cfffffffff6g28/77fff7g18/66fff7feg17/eg10/77g21/7g43/dg17/cf",
  "cfffffffffeg11/dfffffdffffdffefffcg17/eg197/dg10/dg17/dffffdg19/dg34/dffffdfffffffdfff",
  "dfdfffdg31/dg11/5g11/dfdff7dfdff7ffffffdg29/7g11/7ffff77f7fffffdfff7g75/7g11/5ffffffef",
  "fff7g11/5eg10/dg29/5g194/7g12/eff7fffffffcg21/5fccg11/effffffff5ff7fffffcffff7dg93/edf",
  "fffedfffcffffffeg11/effffeffeffeffefffffffffefffdg204/eg23/eg238/7g14/7g12/effff7ff7fe",
  "g11/edff7fdfffffffef7fcdffffffffdffffffff5ff5fffffffdfffffdg35/6g11/7ffffff7ffffdfdfff",
  "ffffffe7eg15/d7g12/dfffcg11/7fffff47g11/7ffff4eg21/effeg157/7g18/dffffffdfff7fffff7g13",
  "/dfffffcfeg13/7f5fffffffff7f7fff7effefff5fffffcfff7g18/effeg20/dg11/dffffffefdg11/dfff",
  "fffffdffffffeg17/eg11/eg40/eg335/6f7eg15/67fffffffff7fffffeg18/7f6ffffeffff77g30/eg164",
  "/ddg17/dg22/dcfffffdfeffcfeg10/cg13/effefeefffffdg39/cg28/5ffcfd777ff7fefff7fffffffcg1",
  "0/5ff5fdg13/6f7ff565ff5fffffffd75fdf47ff7g43/7g17/effffeefffffefff7g37/6fff7eg12/7ffff",
  "f7g64/7g35/7fffff7g216/6f7g14/7f7g23/6fffffffffccdffffcdg18/6fdf7f7g16/7dfffefffdg21/e",
  "f7ffffff"]

/-- Packed bitset 50 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask50 : Nat := sunMask% [
  "g145/ef7g23/efff7g11/eg19/efffffffffeg25/efff7fffff6g78/55g20/7fdfffdffffffff6fffff7ff",
  "ffdg12/5g26/4ffcfffffffffeg10/cg41/66fff7feg17/eg10/57g21/5g43/dg16/ddfcfffffffffeg11/",
  "dfffffefcffdffefffcg17/eg196/dg11/dg17/dffffdfffffffdg11/dg21/dg12/dg12/dfffdfdfffdg31",
  "/dg23/dfdff7dfdfffffffffdf7g39/7ffff7ffffffffdfff7g69/dfffdf7g11/5g21/5f5g11/dg15/dfff",
  "ff7fffffff7g207/eg10/cg17/ddffffccg23/7ffffdffffffdg29/eg62/ccdffffedfffcffffffcg11/ef",
  "fffeefeffefdefffffffdfdg22/dg179/efffffeg23/eg122/cfdg25/efefffffffffcfffdfdfefdffffff",
  "fefefffffffdg33/dffffffff5ffff7g12/7f7fffffffffeffefffffffffeg11/cdfffffffff6ff7ffffff",
  "fdg14/dffdfffffffdfffffdg36/6fffffffffefffffff7ffffdfdffe5fdg21/57fffffeffffffdfffcg11",
  "/7fffff47fffeffdfffffdfff4eg180/7f7g29/7g19/dfffffefeg13/7f5f7fff7fff7f7fff7effefffff7",
  "fffcfff7g18/dg42/dfdfffffffffcfdfffffffffdfffffecg10/dfffffcg11/eg17/dg324/eg53/7fffff",
  "ffff7ffffffefffff6f6fffffffff7f6ffffeffff7g28/7ffeg164/cdg17/dg11/eefffffffffddfffffef",
  "effdfecfffffffffcg11/dfeffefeefffffdg26/dg14/7g16/7g41/7ffffff7g15/7f7fff77g12/7fff77g",
  "45/eg34/7g42/eg55/efffffffffeg11/efeffffffff7g30/7ffff77ffff7g54/6g12/eeff7ffffffeffff",
  "f7ffffffefefff7g12/e7f7g14/e6ff7ff7fffffffff6feg50/6ffff7g36/5ffdg11/7g16/dg20/df7f7g1",
  "5/5fdfffffffdg23/7ffffff"]

/-- Packed bitset 51 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask51 : Nat := sunMask% [
  "g145/ef7g23/efffffff7fefefffefff6fffffffefffefffefffffffffeg35/efff6g68/7effff55g22/df",
  "ffffdffffff6fffff7ffffdg12/5g29/cg165/5g17/dfcfffffffffeg11/4fffffffcfffffcfff4g11/7ff",
  "fffcfdg229/dfffffffdg11/dg39/dfffffffdfffdfdfffdg31/dg11/5g11/dfdfffdfdfffffffffdf7g39",
  "/7fffff7g11/7g69/cfffdf6g11/4g11/efffffffff5f4g11/cg15/dfffff7fffffff6g207/eg10/cg23/c",
  "cg11/eg11/7fffffcfffffdg93/edfffffdg10/eg11/efffffefefffffefffffffdg209/eg53/eg93/dfdg",
  "37/dg29/dg43/7f7g14/7g12/effff7ff7feg11/cdg12/7ffffdg12/7ffffd7f5fffffffdfffffdg59/dfd",
  "fffdfdffffeg16/dffffffeefffffdfffcg25/cfffffdfffeeg24/eg155/7f7g29/7g19/dfffffffefffff",
  "7fffefffff5f7fff7fff7f7fff7fffefff5f7fffcfff7g61/dfdfffffffffefdfffffffffdffffffcg10/d",
  "dffffcg11/eeg16/dg360/7g17/7g22/6f6fffffffff7f6ffffeffff7g31/eg165/dg29/eeffefffffffdf",
  "ffffffefeffeffefffffffcfefffffffefdeeffffeefefffdfffeeffeg33/7f7g31/7fff7fffff7g21/7g1",
  "5/7f7f7f77ff7fffffffff7fff77ff7g23/7g41/eg11/7g23/eg17/7fffff7g89/efffffeg11/eg11/eg11",
  "/eg61/dfff7fffffff7g11/dg15/7fff7f7g14/d7ffffd7fffffffff7g29/ddffdg23/7fffffffeg31/dg1",
  "0/eg10/edffeffdg20/cg21/dfffefffeg21/effffffff"]

/-- Packed bitset 52 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask52 : Nat := sunMask% [
  "5df7f7f5f7fff7f7ff7ffff7d5fdf5fffffff7fff7fdg11/dfdfffdfdfdffffff75f5f5f7f7f7g17/df5f5",
  "fdg27/7ff57fff76ef7ff6e7ffffff7f6ffffffff7ef76efff76e7efffe76f6ffffff6ef6fefefeg11/efe",
  "fffffffff7f7g48/6ff6f7fffffff6f6ff67g16/defffff6fefffffcg20/4ff4fffffdfff6f6fff6f7ff76",
  "g13/4g26/eff4ffcffeg152/ccf7ffc5f5f4fffff7f7fff7ccfcfdf7fff7fef4f4ffffffe4f4fffdffffcf",
  "f4f6ecfcfcf7f6f4f7ffffccfdfdfffffdfff4f7g27/ef6fff7f4g144/5cf5fd7666ff5ff5fcffffff766e",
  "fe5ffcfc76fefffef7ffffffff557cfeg12/7f64fcg12/5464fdfffffff577fdg27/4feffffff6ff7ffc5c",
  "fff45f5ff7ffffff5edff5dfcff7ffefffdd4ffffffffeddfffffdg10/5ccfffffffff7ffff57dg10/7e6g",
  "29/5ffcffeffeeffffc4ffffc7g10/c5fff4fcfff4g11/4ffffffc4fff6fdfffdcffff4f6fffcfeg11/6ff",
  "f7fffffdg36/e7fff7g144/5fffff5f77ff5ff5ffff7g12/eff7fffffffcg21/5f44g11/effffffff5fe7g",
  "10/6cg32/dffefffefffdcefeg14/dffffdg15/cfdfffffffedcffffddfdcfffffeefcfdfffefffeffffce",
  "dcfdg42/dffffdg144/eg23/effffeeffeg20/effefefffffefffefeeffefefffefeg21/eg26/effffeeff",
  "eg151/5fe7eg10/7ff7fffffffffeffff7ff7fefefffffffffedef7fddffdff7ef7fcdefdfffff5fffff7f",
  "ffff5fffffffd7ff5g27/ef7fdfffdcefdffcccg15/ccfdffddfdfffeeeg14/ddddg10/ecfffccg10/eg13",
  "/dffffecg32/effeg146/4df7f57fffffcff7ffffffffd5fff5f5fff5g18/64f6f6fcfefc4ff7f4f6f6f6f",
  "7f7f5ffffff67fff7fffffff5f6g26/effefe65f6f4g12/6ff7f7ffffffddfff57cfdg11/5ffffffff5df5",
  "f7fcfffd5ffff57df5fdfef7f5fff7f7fcf5f5fffffffdf5f5g24/effff76ff7f7g289/df5fd4446ff55f5",
  "f5ffffff676ef7ffffff6f6effff4cffffffff5454f7ffccfd5f55f56ff4f5fefefdfefffff7e7f7fffdfd",
  "f76ff7g27/6f7e7f6f7fcffffffdffffffdfdfffffffcecfcfdfcfcfffffffdfdfdfffffffcdcfefcccfff",
  "feefefcccfcfffffcfefffefffffffffdfdg35/efdfefffffffffc6fff4df5f4g25/c64f4ffffff5c74f6f",
  "deefe4f6ff46ff4f4fef6fffff7f6cc66f5fffdfdff74g31/64df6f6fefffffe66ff7fffff7f7ffffe6eff",
  "7ffeff7f7ff7fe66fefffffffefeffffffff7f77g17/7f77e6ff7ffffffff66f7g29/6fff7f77ffff7ffff",
  "ff67fff6fffffffdffffeefffeeeeffffc4ff6ffffff6f7ff7feeffeffcffefffffff7fffff7fff76feff7",
  "fffffffdeg33/6g17/eg11/eg11/effffefffffeg11/effffffefffffeffffefffffeffffffeg41/effffe",
  "effffe5dfff5d5f7fff5fff57fffff55fff555fff777fff7fdd7fdg14/dfff5fd7ff75f7f5fff7f7g51/7f",
  "7dffffdeeffffdddfffdffdg14/ddfdfdeeeefefdccffffffffccfcfefcdffdcfdeg11/efcfffffefeeeff",
  "fffffffdfcfdg24/effeffcdffff"]

/-- Packed bitset 53 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask53 : Nat := sunMask% [
  "fdfff7g12/7g10/7g11/7fdg11/dfffffdfffdffffff7dfff7fffff7g61/eg28/6efff7eefffffefff6fff",
  "fff6efffefeg15/eg96/dffffffffefffffdg20/4ffffffffdfffffefffff7ff7g44/cg177/7fff7ccfefd",
  "fffffffef7f6ffffffe4f6fffdffffdffef6edfefefffffff7ffffccfffffffffdg35/7g175/66efedffef",
  "cf6feg15/57efeg14/6efeg12/d666fdfffffff57ffdg27/efeg31/5fdff7dfdff7ffffffdg29/7g16/77g",
  "11/7g41/eg23/5fff6fcfff6g11/4ffffffe4fff6fdfffdeffff4f7fffeg13/eg229/eff7fffffffdg21/5",
  "f45g11/effffffff7ff7g10/7g40/eg53/edeffffdffdcffffffffefffffefffeffffeffeg218/effffeef",
  "feg20/effefefffffeffffffeffefefffeg211/7g27/effff7ff7feg11/edef7g11/7fdfefffffff5g11/5",
  "fffffffdfffdg61/dfdfffdfdfffefeg15/ddg12/dfffdcg10/eg207/7g18/d5fffffdfff7g18/ecfffffc",
  "feffdffff7f7fef7f7fff7ffffffe7fff7fffffff5g28/effeg33/dfffffcfdg11/dffffffff7dfffffcff",
  "ff7fffff7dfdfffeg11/cg40/eg323/777ff7ffffff6f7eg14/7676ffffffff7f7fff6ffef7fefefffffff",
  "ff7f7f7fffffff77g30/ef7g205/efffeffeefeefeffefffffffefffffffffeffeeg43/efffffffeg24/7f",
  "ff7ffeff7f7ff7fe77fefffffffefeffffffff7f77g17/7ff7e7ff7ffffffff7g70/efffeeefffffefff6g",
  "13/efffeffdffeg13/7fff7eg342/eg42/efffffffffeefefefedg18/efcg48/effeffffffff"]

/-- Packed bitset 54 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask54 : Nat := sunMask% [
  "dff7f7fff7g19/7g11/7g15/dfffffffdfffffffff5f7fffff7g59/7eeg27/7eefff7fffffffefff7fffff",
  "ffeg21/eg11/7g53/7g30/defffff6feg26/cffcfffffdfff6fefff6g52/dg155/cff7g15/7fff7g13/ef6",
  "f7fffffffff6ffffffffcff6ffedfefef7fef4f7ffffccfffffffffdg33/ef6fffff5g144/dffdfdff66g1",
  "5/66effdffdfff7fefffef7g29/5g14/dc64fffffffff57g30/4g33/dfdg15/dfdfffffffffdg17/7g29/7",
  "g40/eeffffcg17/c5fff6fcfff4g11/7fffffffcfffffffffdfffffff7fffeg23/dg37/7fff7g150/dff7g",
  "34/dg21/df45g11/eg10/e7g10/7g33/dffffffefffdcffeg45/edcfffffffdcfffffeffcfffffffffefff",
  "feffeg49/dg144/eg23/effffeeg26/efffffffeffffffeffefefffeg215/eg33/efefffffffffedeg15/d",
  "feg27/d7g30/effffffffcffdg23/dffddfdfffffeg17/dg11/dfffdcg213/cdfff7g18/d5fffffdfff7g1",
  "9/4fef7fffffecffffff7fef6f7fff7ffffffeg12/5g31/efef7fff7g29/7fcfdg11/dfffffffffdfff7ff",
  "fffddffffffdfdfffefff5fffff7fcfdg43/7g297/dfdcf4g17/7ff7ffffffefeeffff5cg10/76ffffeefd",
  "df5fffeffcf7fffefdfffffffff7fffffffdff7g30/6f7fffff7g27/cfffffdfdg11/dfffffffefcg11/eg",
  "13/dfeg13/dfdg97/e76f7ffeefeef6g10/efffffff7ffee66g10/7g32/6g14/66g15/e6eg10/7ff7fef6f",
  "ffffffffefeg10/77g17/7f7fe6g11/7g38/7g31/efffffeeffffeg18/efffffeg10/7g10/eg485/"]

/-- Packed bitset 55 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask55 : Nat := sunMask% [
  "g145/ef7g23/efffefff7fefefffef6f6fffffffefffefffeg11/eg107/eg35/dfffffeg23/dg29/cg165/",
  "5fff5g13/cfefdfffff7fefef6fffffff4g13/ef6fcfefffffffff7fffffcfffffffffdg35/6g183/dfdg1",
  "9/dg19/dg17/dfdfffffffdg31/dg21/5g11/dfdfffdfcfffffefffdf7g27/5fcfffffffff7fffff7g11/7",
  "g31/dfffffffffeg11/7g11/dfffcfcfff6g11/4fffffffcfffeg11/4f6fffffeg228/7g12/eg10/eg23/4",
  "4g11/eg11/7g11/dg39/eg43/efdfffffffedfffffdg10/efefffffffffefffffefeg223/eg29/efffffef",
  "ffffffffefffffefeg224/7g12/efffffffffefefffffffffedg11/7efffcdeg27/dg31/eg33/cfdfffdfd",
  "ffffeeg15/dg13/dfffeeg24/dfffffdg183/df7f7g19/dfffff5fff7g19/dg13/7fffef6fff7f7f7fffff",
  "ff7fff7fffffff5f7g29/eg39/cfdg11/dg27/dfdg15/eg384/6eg10/7ff7ffffffff7ffffff6fffffefff",
  "ffffff7f7f7fffffff7g31/ef7g163/dfffdg25/cecfcfffffffcfffeffeefeffeffcfffffffefefffffff",
  "effeeg11/dg31/efffffffeg25/efffffefffffff7fef7fefffffffeg12/77g17/7f7fe7ff7fffffffff7g",
  "31/6g50/7g23/dg116/efffffeg11/eg23/eg53/efffffffdfff7g29/7fffff7fff7g16/dfffffd7fff7f7",
  "g61/7fffffffeg31/dfdffffffffeg10/effffffdffffffeg13/cg21/dg29/effffffff"]

/-- Packed bitset 56 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask56 : Nat := sunMask% [
  "fdfff7g31/7fff7g13/dg17/7fffff7fff7g17/dg37/7fff7fef7ffff7g18/ef7fefff7fefefffe76f7fff",
  "ffffef6fefffeg11/eg67/7g31/efffff6feg29/cfffffdfff6fefff6fffffeg13/cg211/7g11/7feg11/5",
  "g15/efdfffff7fff4f7g51/efffff4g149/dff66g15/eeefffffdfff7fefffef7g28/64g15/cecffffffff",
  "f5g31/4g35/dg11/efffff7g27/5fcg27/7g31/5fffffffffeg23/dfff4fcfff4g19/cfffeg11/df7g27/d",
  "g41/7g152/7g11/7g47/44g11/eg11/7g11/cg39/efffdfffeg35/efdfffffffefefffffffdfffffffffef",
  "ffffffffeffffffdeg49/dg173/eg27/efefffffefffffffffefffffeg23/eg191/eg10/7g22/efeffffff",
  "fffedeg10/7ffffddeg59/efffdg12/eg16/cfdfffdfdfffeeeg17/dg10/ecffffeg10/eg19/cg183/df7f",
  "5g19/dfff5fdfff5g19/5f7f7g15/6fff7f7f5g19/5feg29/eg39/cfdg11/dg27/dfdg15/cfdfffffffffd",
  "fdg329/7ffffe7g19/7g14/7eg10/76f7g15/6fffffeg10/e7g41/6fffffff7g296/66g10/7ffffffeg10/",
  "7ff7g15/eg10/77g17/7f7ff6g12/eg37/7g31/efffffeeffffcg12/7g11/eg34/dg81/eg17/eg23/eg59/",
  "efdg23/dg11/7g31/7fff7f7g59/7g152/"]

/-- Packed bitset 57 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask57 : Nat := sunMask% [
  "g145/effeffffffffeffeg10/efff7fff7f6fee7fefff6fffffff6fffefffeeffffffffeg15/efffffffff",
  "efef7f7fff6f6e6g69/effff7cg16/5ddfffffffffdddffffe7fffffffffdg12/c5g28/cdffffffffeff6g",
  "11/65g10/edg25/6ff7fffff6g17/75fffffff7g11/effffffff67g43/5fdg15/dfeffffff6ffefeffffff",
  "fff4fffffffc7fffffeff4fc7ffffffff7fffffcfdfffffffff6fceff5fe6g64/cfffffe6g15/dffffff64",
  "fffdg12/65ffff7efffdg17/decg22/ddg11/ddfffffffffddg16/dfffffffffdg11/dfffdg15/ddg16/df",
  "dfffffffdfffdfdfffdg21/dfdfffffffdef4ffffffff7ff6g10/cdffdfcfff7fe6ffdf6g10/efffffff5f",
  "fffffffdfdfffffffff7ffeff7dfffffddfff7ffeg28/ddg11/dg10/ddg12/cfffcf6fffff6fffff4g11/c",
  "ffffdffffff4fff5ffffffd4g11/7fffcfffff7fffffff6g207/efeffffffffeefeg14/55ffffcffeg11/e",
  "g14/ccfffffcffff57g23/eg53/efcfffffffcdfdcffdfdffffffffcdedffffffffeffeefefeffffdedefe",
  "feccfdffcg24/dg154/eg10/dg11/ceffffdg36/effffeffffffeg16/dfffffcg39/d7745g21/dcdfffcf4",
  "f77ef6g20/5e4g11/dffff6f4fff7f7fffefffffffeffffcefddedg22/dd5fffffffff775g14/777g10/ef",
  "fff7f77fefefffffffffcdffdff577fffffffffd6fffdfffffff7fffcdef5fffffffcfefffdfefdg21/efd",
  "ffffffffeg10/eg11/efdfffdfcffffeg16/dffdfffeeffffeffffcfdg23/cdffffcdfffeedg22/edg152/",
  "cf7d7g22/dffffff7g19/dffdg14/efefff5f7f7f6fff7fffff7fffefff5f6dff4f7f7g22/dg22/dcg14/d",
  "fdfffefffffcfdfffffffffdffdfffddeffffffffddddg14/eeg10/dfdcffcffcg188/cffcffffffffeffe",
  "eg17/cfffffffdffddffffcfffffecg11/eg11/dffffddfeffeefdffcg23/dcffffffffeg34/77fffff6eg",
  "10/7f7g14/6f6fff6f67ffffffff7fefffffffff6ffffffeeg23/eg165/cfdfdffffffffedfcfdfffcffff",
  "fffcedfcfffffffdffdffffcceffefecfffffffcfecfffffeefdeefdffeefefcfccffeeefeg21/cg11/7g1",
  "6/77g15/7g24/7g22/7f7fff77g12/7g64/effefffffeffffffffeff6g20/cffeg17/6ffeff7g11/eg41/7",
  "g10/6g11/eefffff6fffff6fffffeg11/eg11/6g10/e6ffffeeg17/eg29/6fffffffceg10/eff6ffff77ff",
  "eeeccfffff7ffff66fee6f6fffffff5ff5fffc6ceg13/4fe56g25/cdeccg22/d6g19/7fdfffff7g11/cfcf",
  "7fff7fff7g17/cfffffffcfffefffffffcf7f7feg13/7f4fffff6f6g21/ef5ffffff"]

/-- Packed bitset 58 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask58 : Nat := sunMask% [
  "g171/efffffff7g11/7g51/efffff7fffffff7g74/7dg46/dg42/cfffffffffeg15/dg11/dg25/6g35/7g2",
  "1/7g43/dg17/dg11/eg11/cfffffffcfffffffffdg17/cfdg227/dfffffffffdg11/dg37/dfdfffffffdff",
  "fdfdfffdg21/dfdfffffffdg25/cfffdfdfffffffffdf7g27/dg11/7fffff7fffffffdfff7g69/dfffdf7g",
  "11/7g23/5g11/dg15/dfffff7fffffff7g218/eg17/ddffffcg29/dcfffffdg29/eg63/cdfffffdg10/dg1",
  "1/efffffefeffffdefffffffdfdg355/dfdg27/eg17/efdfffffffffeg15/dg25/dg11/7g16/7g22/eg11/",
  "cdg30/7ffffdffdfffffffdfffffdg27/dffffffffeg28/dg23/dffffffeg10/dg36/eg180/7f7g29/7g19",
  "/dg23/5f7fff6fff7fffff7fffefffff7fffcfff7g61/dfdfffffffffcfdfffffffffdffffffdg10/dg17/",
  "eeg10/dfdfffdg324/eg53/7g24/6fffffffff7fefffffffff7g31/eg165/dg17/dg11/eeg10/dfffffffe",
  "ffffeg10/cfefffffffffdffffffeffffffdg41/7g16/7g41/7g22/7f7fff77g12/7g85/7g47/7g83/7g35",
  "/7g65/7fffffffeeg22/efeg15/ee7f7g14/c6g15/6feg27/edffdg23/7g39/dfdfffffffff7g37/df7f7g",
  "15/7fdg31/5ffffff"]

/-- Packed bitset 59 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask59 : Nat := sunMask% [
  "g145/eg25/efffffff7fffffffefff6fffffffefffeg29/efffffffffefffff7fffefff6g74/7cg28/ddff",
  "fffeg10/dg42/cg165/5g17/dfefffffffffefefffffffff4fffffffcfffffffff4fcfffffffff7fffffcf",
  "dg227/dfffffffffdg11/dg19/dg17/dfdfffffffdfffdfdfffdg21/dfffffffffdg11/7g13/cfffdfcfff",
  "ffffffdf7g27/dfdfffffffff7fffff7g11/7g31/dg37/cfffdfeg11/4g11/eg11/4fff5fffffff4g15/df",
  "ffff7fffffff6g207/efeffffffffeffeg14/55ffffeg14/eg21/cg29/eg53/efcfffffffcdfffffdg10/c",
  "fefffffffffefffefefefffffefefffefdfdg211/dg65/dfffffdg71/dfdg45/7fdg25/dg54/7g12/effff",
  "fffffefefffffffffcdg17/deg16/dg10/dfffffdg36/eg22/efdfffdfdg21/dffffffeeffffeffffcfdg2",
  "3/cfffffcffffeg24/eg155/7f7g29/7g19/dg17/efefff7f7f7f7fff7fffff7fffefff5f6fffcfff7g61/",
  "dfdfffffffffefdg16/dg10/dddg15/eeg10/dfdfffdg324/eg41/6eg10/7g18/6fffff6fffffffff7g11/",
  "7ffffffeg24/eg165/dg29/cedfcfffffffdfffffffcfeffeffcfffffffefefffffffefdeefdffeefefffc",
  "fffeeffeg21/cg11/7g16/7g64/7f7fff77g12/7g106/dg80/7g41/eg11/eg11/6g11/6g53/6fffffffdg2",
  "7/dg15/7f7fffffff5ffffffd7g15/7fff7g25/ddffdg23/7g39/dfdg39/efffffffcfffffeg15/cffffff",
  "feg21/effffffff"]

/-- Packed bitset 60 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask60 : Nat := sunMask% [
  "g145/ef6effffffffeffeg10/ef7fefef7fefefffef6e6fffffffef6fefff6eg10/eg13/efef6g11/7eg35",
  "/eg14/eg17/efefff67e7g14/eg18/dddff6fe7ff6ff7ff6dg12/c5g28/cg165/4ff64fffffffeffe6g10/",
  "66fcfff4fffffff5fffdffff6fffff66fcfffff7fffff7ff7ffcfffffffffdf7ff6g30/6ffff64g33/cfcf",
  "ffeeeffffecfffffffff55ffff64ffffcfffff54ffff7fcfff76efff4fdg10/dg28/75fffff4cffffddfff",
  "ffffffdfdg10/ddfffdfffffffffdffdffffffffdfdfdfffffdfffffffffddg16/dfdfffffffdg31/dffff",
  "ffddfdffcffffffff7f76ffff77fffec5ffdecfff7fe6ffdf75fffffffffeefffffd5ffffffffdccffffff",
  "fff7ff6ff7dg10/7f7g29/55fffefcffcf6dffffffff6f5g13/4fcfcfcfffff6fcffd4fffffffcfffcffff",
  "ddfff4f4f6f5fffeffdffffffff6fff7fffdfdf7f5dg35/d7g149/dfffffffffdg13/effeefeffffffffef",
  "fcg14/ddfdffeefefffffffffefcfffffffffdfdfffffffffcg34/cffcg45/efcfffffffcfedcffdfddfff",
  "feffcfedffffffffeffeeffdefdfffffdfffecg32/ddffcg147/eedfffffffffdfdffffffffececffedg23",
  "/efeffefeeffccecffcefffffefcg15/dfffffcg34/dffffdf755fffffffdf5f5g10/77f5fdf5g26/5f5ff",
  "ffffffdffdg15/ddg12/dg29/5ffddfdffffeg16/777fffffffff7efffffffffe767ffffffffcdeffff577",
  "fff7efffcdefffff77fffff7ffcdg42/eg11/eeffffffffeg11/efeefffffffffeeeg21/eeefffeeeffeef",
  "fffefffffeg19/eeg28/effffefeg146/df6f5g23/5f5fff5g19/5f7f5g13/ef6fff7f7f5fefff7fffff7f",
  "ffffff5f6g29/eg39/cedfffefffefefdeg15/cdeefffffffdddg15/ccdfffffffffdfdeg29/eeffefeeg2",
  "91/6g25/7g14/667fffffffff6677fff7fffffffff7f67ffffefffffffff7eff7fffffff7g31/6f7f7ff77",
  "fefecdfffffffcfdfdfffffffffcecfdfefcfffffffdfdfdfffffffcfcfcfffccffffeecfcfcffffffdcfe",
  "fffefffffffffdddg34/eefdg17/4g12/effeg13/ce6c4fffffff4e6d6ffe6ccffefe4fffffff6f6dffff7",
  "f6fee6f7fffffdfdf6cg28/6eefdefcefff6eg11/efff7ffffffeg18/eg10/eg10/77fffffeg11/7ffff7g",
  "12/6eg29/efffffeg27/efcg15/6f4g11/7fff7f6fffcfefffdfcfffff7fffffffff7g47/ef6ffeg11/eff",
  "eg11/eefefffeffffeefeffeefffffffefffeffffeeffffefffffeffefffeffffeffeg44/eefffffefcg11",
  "/ef767fff77fffecf7ffeef7ffff67fee667fffffff6e67fffc4cffff5fff4f4fff6ff57fffffff6g43/5f",
  "7fdcfcg145/"]

/-- Packed bitset 61 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask61 : Nat := sunMask% [
  "g145/eg25/efffefff7fefefffef6f6fffffffefffeg29/eg15/7g77/eg34/ddfffffeg10/dg42/cg165/5",
  "fff5g23/7fefff6fffffff5g15/6fcg11/7g15/dg35/7g155/dfffffffffdg17/dfffffffffdg11/dg19/d",
  "g17/dfdfffffffdg31/dfffffffffdg11/7f7g11/dfffdfcfffffefffdf7g27/dfcfffffffff7fffff7g11",
  "/7g31/5fffffffffcg11/7f7g13/cfcfefcfffffefffff4fffffffcfffefffffffff6f4f6f7fffeg23/7f7",
  "g215/eg10/eg23/eeg35/cg83/efdfffffffeffffffdg10/efefffffffffeffffffdefdfffffffffeg215/",
  "dg35/dfffffeg23/dfffffcg39/df7f5g27/df5g26/5g101/7g12/efffffffffefefffffffffcdfffff57f",
  "fff7effffdefffff7fffffffffcg43/eg33/eg12/eeg22/eeffffeefffeg31/eg183/df7f7g25/5fff7g19",
  "/dg17/ef6fff7f7f7g11/7fffffff5f6g29/eg39/cfdfffefffffefdg16/cg10/dddg15/eeg10/dfdg370/",
  "6eg10/7g18/6fffffefffffffff7g11/7g31/6g165/dg29/dfffdfffffffdg15/dg31/dg43/7g16/7g47/7",
  "7g17/7ffff7g12/7g64/eg17/6g23/eg116/efffffeg11/eg23/eg53/efffffffdg33/7fffff7fff7f7g14",
  "/d7fffff7fff7f7g59/7f7g150/"]

/-- Packed bitset 62 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask62 : Nat := sunMask% [
  "g145/ef7g23/ef7fefff7fefefffef6f7fffffffefffefff6g11/eg13/efef6g89/eg35/dfffffeg23/cg2",
  "11/7g11/7fefff5fffffff5g15/efffffff7fffff7g51/efffff4g149/dg49/dfdg17/dg17/dfdfffffffd",
  "g31/dg34/edfffdeffffffefffff7g10/eg17/ccfffffffff7fffff7dg10/7g31/5g37/4fcfffcfffffeg1",
  "3/dg15/dfff7fffeg15/7fffffdg41/7g213/eg119/efdfffffffefefeffdffdfffffffffeg16/defdg47/",
  "cg173/eg27/efefffffefffefffffefffffefcg15/dfffffcg202/7g11/7g10/efefffffffffcdfffff57f",
  "ffffeffffdefffff7fffffffffcg77/eg12/eeg22/eeffffeeffffeg10/eg19/eg183/df7f5g23/5fdfff5",
  "g19/df7f7g15/efffff7f5g11/7fffffffdf6g69/ceffffefffefefdg16/cg11/ddg15/dfdfffffffffdfd",
  "g31/efffffeg317/7g14/7eg10/66f7fff7g11/6fffffefffffffff7eff7fffffff7g31/7fff7fff7feg25",
  "/cfcfdfffcfffffffdfdfdfffffffcfcfefffcfffffefffffcfffffffcfefffefffffffffdfdg35/eg153/",
  "7g16/7g71/7g12/7g100/7fffffeg220/dg53/7f7ffffd7g11/7g63/dg148/"]

/-- Packed bitset 63 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask63 : Nat := sunMask% [
  "g145/efeeffffffffeffeg20/efefffefffeg11/efff6eg26/efeg12/eg35/eg40/eg35/dg12/7g16/c7g1",
  "94/4ff76fffffffefffeg10/76fcfffcg11/dg11/efffffff7fffff7ff7g14/7ff7g35/7g40/eg23/ecg10",
  "/dcg11/effffdg42/dfffffcfffffddg22/ddg27/dfdg15/ddg26/dg31/dffffffdfffffeffffffff7f76f",
  "fff7ffffeddffdeffff7feeffff77fffffffffeefffffd5fffffffffedfffffffff7ff7ff7dg10/7f7g29/",
  "5dfffeffffff6dffffffff6f7g13/cfdfffcfffff6g29/dfff7fffeffdffffffff6fff7fffffdf7f7g36/d",
  "g160/dg19/eg35/eg21/dfdg44/dg48/efcfffffffefefcffdfdfffffeffffedffffffffeffefffdefdfff",
  "ffdfffecg33/dg174/cffffeg24/effffefffffcfffffceg23/dg40/dffffdffdg10/dg15/dfffdg26/dfd",
  "g11/dg15/ddg42/dffddfdffffeg16/77g21/e767ffffffffedfffff577fffffffffdefffff7ffffff7ffc",
  "g77/effefffffffffeeg22/eeefffffefffeffffeg25/eeg33/efeg146/df6f5g23/dfdfff5g21/7f5g15/",
  "efffff7f7g11/7fffffffff6g69/dg13/dg18/eeffffffffddg30/eg29/eeffffeg333/eg11/eg35/eg52/",
  "efefdg21/cecfdfffcfffffffdfdfdfffffffefcfcfffcffffffedfffcffffffdcfeg13/dddg34/eg171/7",
  "g71/7g12/7g66/dg15/ef5g21/efefffffeg15/7g47/ef6g29/eg11/eg23/efffffeg17/eg56/dg13/7fff",
  "ff7fffffdg34/d5g11/5fff7g55/dfffddg147/"]

/-- Packed bitset 64 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask64 : Nat := sunMask% [
  "f546cdf5048cf5248ef508f4f564c5f50194f72fa6ff0285fffffff544f4f5f49ff723aeff0085f710f4ff",
  "ffffffac8ffd9b9dfd888ffd8084f500f4ffffffffa8f4ff0f8ef72fe6fe000dfc0014fc0404fd09f5fc20",
  "25fc4104fffffffc0007fffffffc04f4fc2444fc89adfff88cff3ff6fc8004fc046ffd99fdff888ffc8405",
  "fc0ff4fcf00ffe00f4fd115ffd0f05f4fc2ff4ff2ffcfc2g14/4fd7ff6ff2g14/6fefff4fc2ff4f8affff8",
  "2ff6fceff4f82ff6fe3ffff9bffef8aff4f82ff4f8fff4fcg15/dffaff6ff67ffff76f6ff66fffffff6fff",
  "ef6ff66feff6ef7ffe7fffffff6fff7f6ff6ff7ff6effff6ef7fff7ffff66f6ff6ffffffff6fffff6ff66f",
  "6fff6f6ff66f6fff6fffffff7ff66f6cf45fc4ff4f44f44f44ffcf66fe6fffffff66f66f4g11/5cffcf46f",
  "44f54ffcff4f44f65fc4f4cf44f44f4ffffffff44f4ff4cf44f4fff4fcff44f7dff5f64ffef54f44fff88f",
  "fff99ffffc8ffff8g11/98ffffaffffff8g10/efffffc8ffff8affff88ffff9fffff8cffffc8g10/c8ffff",
  "88ffff8fffff8fffff8fffffdcfffff8ff42405f42405ff250dfffffff42645f4250ff7f667f6f6a7fffff",
  "ff42cf5f4246fffacadffa40df63487fca405fcaccffdbd9df42c4ffcaf8dfffffff6f405f626f7f4f50ff",
  "ffffff4004ff40044f44444f519f5f42144f40144f62266f40465fffffff444f5fff544ffffffff004ff61",
  "0cff4f144f50f4ffd9fddf62afff4f8cff400f4fefaeef604f5f4294efdcfccf45445f44444f4f444fcecf",
  "cf56454fc45f4f66766g13/cccfcfffffff555fdff444cf654cff4c444f6444ffdddddf44c4ff4d444f555",
  "f5f4ff44f64ffff4454eff4f45f70f05ff0f04f40f0cfffffff46f84f4ff04f62f2ef50f25fffffff50ff4",
  "f5ff15f40ffcffff04ff3f8cf68f94g13/51f1ff48f04f72ffef4ff04f64ff4f40f4ff70f0fffffffff19f",
  "5f41cfcf418f5f478f4f63bf6f63af6f41ff5ffffffff1cf4f4fcf4f418fcfffffff618f4fffffff41cg15",
  "/499f4ff18f4fcf8fcf698f4fffffffd9ffcf68f05f68044ff8604f6c8f5f7b226f6f544f7b337ff8005ff",
  "fffff6f4f4f7f555f6a02dffa044fffffff68004f7840fffdbfdfe988ff6800ff688f4f6f226f680f4ffff",
  "fff78f04ff8fc5ff0f44ff6f76ffffffff2f6cff0f4cff3fe6ff0ff5ffffffff6ff6ff3f44ff2f6cff0f4f",
  "ff1fd5ffffffff0fcg15/8f46ff0ff4ffffeeff4ff4ff0f4fff0fc4f44407fffffff40404f448f4f4f004f",
  "62326f723f6f40005fffffff42cf4f4a486f400acff0004f61084f48244f5140ffd999ff6189ff48004fff",
  "ffff4f004f640f4f5010ef50f05f40a0ff4400ff4040fff4ffff4f10ff5050ffffffff4002ffffffff62ff",
  "ff42e0ff40fafff800ffffffff5800ff4040fffbbbffc888ff7b33ff791fffcff0ffe00fff4010ffd0f0ff",
  "cfccff4f44ffffffff408fffffffff4010ffffffff4000ffffffffc8cfff5351ff400ffff800ff6108ff59",
  "11ff4f40ffd99bffffffff4880ff600fff4ff0ff644fff4010ff54f0ffccc8dfe888cfc8cacfcf8fcfcf88",
  "cfc898cfeaafeg13/c8cfcfcfd8cfca8acff8fccfe998cfcc88dfeaeaffd9b9dff888ffc8c8cff88fcfcf8",
  "fcff88fcfc89ffffaf8cf7bb37fffbbff7373ff73bf7f7333ff73337ff33f7f7333g14/73737ff333fff33",
  "37f777f7ffb337f73f3fffbbbfff7b3ff7b337f7b3f7f7f337fffffff7373ff73f37f42045f44444f44444",
  "f608fcf53f55fc0144f622e6f4f4fffffffff404f4fffffff4006cff0064f610c4fffffff5155ffd99ddf4",
  "084ffcf8ecf53ffffcf8ccf6f4fcf4014ef50f44f40025fc0824fffffff4ccf4f73226f4412cfffffff400",
  "25fffffffe2ff6f42625f4006cff1135f63aa6f591f5f4242ffffffff4f82ff49024f62ffef4f224f600f4",
  "f62b2ef72f26f622f7f62266fffffffeaafffffffff6672ff62226f62267fffffff7a6fff63626f6222eff",
  "e6eeff36a6f6aaf6f6f62ffffffff62a2ffeef26fffffff6f2a6ffbbfff6232ff72f26g151/4410cf44444",
  "f428f4f733b7f40304feaaaef40405fffffffc26f4f6a404f4802cfff404fe9c8cf48014f6262fff999df4",
  "08fffc8104f440f4f4f104f608f5f4018ef53f07fefecdfefaaefcfcfcfcfafcfff8acfdf98cfffeeefcfc",
  "cdfffffffcfcfcfcfc8cfcf8acfff88cfeff9cfcf98efffffffdf99dfcf88ffcf88cfef8fcfefaaefefcff",
  "fcf98effff8cfcb8fdfffffff42f0ff4f8f4f4200cf62326f62226f42ff5fffffff424f4f56444f52f6cff",
  "3115f6f084f4a004fe262ffdb9fff4280ff4ef04f520f4fff004f622f6f4210ef52f44ffffffff222eff2f",
  "26ff2ef6fff226ff3337ff22a6ffa327ffffffff26g10/333fffaabefff2a6ffffffff262fffbbbfff3a2f",
  "ffa226ff22f6fffaaeff66f6ff2f2fff2f26f4f00ff4f02ff4f40ff4fffff7f11ff4f10ffefaaff4f00fff",
  "fffff6f6fff6f4fffcff2ffff8cff6f3affffffff4f40ffdfddffdf88ff6f22ff4f8fff4f4fff6f0ffffff",
  "fff5ff0ff5f11dfcf02cf4f44cfcf8fcf4f40df5f11df6f22ef6fa2ffffffffcfcfcf4f40cf5f02dfff00c",
  "f6f4fef5f11ff4ff0ffdf9fdf4f8fffff0fcf4f0fcf4f00df6f4fff4f10ef5ff4cf4f6fff4f0fffc04fff4",
  "0cfff420fff481fff7a2fff400fffffffff626ffff24fff440fffff4g15/6f6fffffffff44cffff80fffff",
  "ffffcf0fff600fff401fff58g147/"]

/-- Packed bitset 65 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask65 : Nat := sunMask% [
  "f544c5f50084f50484f508f4f564c4f50184f72fa6ff0085fffffff504f4f5f48ff722aeff0084f710f4ff",
  "fffffd8c8ffd999dfd888ff58084f500f4fffffff700f4ff0f8ef72fa6fc0005fc0004fc0404fc08f4fc20",
  "04fc0104fffffffc0005fffffffc04f4fc2404fc88acfff88cfe3ff6fc8004fc040ffd99fdff888ffc8004",
  "fc0ff4fcf00ffe00f4fd111ffd0f04f4f82ff4ff2ff4fc2g14/4fd6ff6ff2g14/6fefff4fc2ff4f82ffff8",
  "2ff6fceff4f82ff6fe2ffdf9bffcf8aff4f82ff4f8fff4fcg15/dffaff6ff67ffff66f6ff66fffffff6fff",
  "6f6ff66f6ff66f6ff67fffffff6fff6f6ff6ff6ff6effff66f7fff7ffff66f6ff6ffffffff6fffff6ff66f",
  "6fff6f6ff66f6fff6fffffff7ff66f44f45f44ff4f44f44f44ff4f66f66fffffff66f66f4g11/44ff4f46f",
  "44f44ffcff4f44f65fc4f4cf44f44f4ffffffff44f4ff4cf44f4fff4f4ff44f75ff5f44ffef54f44fff88f",
  "fff99ffffc8ffff8g11/98ffffaffffff8g10/cfffffc8ffff8affff88ffff8fffff88ffffc8g10/88ffff",
  "88ffff8fffff8fffff8fffffdcfffff8ff42405f42405ff2405fffffff42405f4250ff6f627f6f627fffff",
  "ff424f5f4240fffacadff2405f63485f4a405fcac8ffdbd9df42c0ffcaf8dfffffff4f405f626f7f4f50ff",
  "ffffff4004ff40044f40444f519f5f42044f40144f62266f40045fffffff404f4fff444ffffffff004ff61",
  "0cff4f044f40f4ffd9fddf62afff4f04ff400f4fefaeef600f4f4014efd8fccf44445f44444f4f444fcccf",
  "cf46444f445f4f66666g13/cccfcfffffff5557dff4444f654cff4c444f4444ffdddddf44c4ff4c444f555",
  "f5f4ff44f64ffff4454eff4f44f40f05ff0f04f40f04fffffff42f04f4ff04f62f26f40f05fffffff40ff4",
  "f5ff15f40ffcffff04ff1f84f48f04g13/51f1ff48f04f62ff6f4ff04f64ff4f40f0ef50f0fffffffff19f",
  "5f41cf4f418f4f438f4f63bf6f63af6f41ff5ffffffff1cf4f4fcf4f418fcfffffff618f4fffffff41cg15",
  "/498f4ff18f4fcf8fcf618f4fffffffd9ffcf68f05f68004ff8404f688f4f6a226f6f544f7b337ff8005ff",
  "fffff6f4f4f7f555f6802cff8004fffffff68004f6840fff99fdfe888ff6800ff680f4f6f226f680f4ffff",
  "fff78f04ff0f45ff0f44ff2f66ffffffff2f44ff0f44ff2f66ff0ff5ffffffff2ff6ff2f44ff0f6cff0f4f",
  "ff1fd5ffffffff0f4g15/8f44ff0ff4ffffeeff4ff4ff0f4eff0f44f40005fffffff40404f408f4f4f004f",
  "62326f622f6f40005fffffff404f4f42404f4002cff0004f61084f48004f4040ffd999df4080ff48004fff",
  "ffff4f004f600f4f4010ef50f04f4000ff4000ff4040fff0ffff4f00ff4010ffffffff4000ffffffff62ff",
  "ff4240ff40f2fff000ffffffff4800ff4040fffbbbffc888ff7b33ff511fff4ff0ff600fff4010ff50f0ff",
  "cfccff4f44ffffffff408fffffffff4010ffffffff4000ffffffffc8cfff5351ff400ffff000ff6108ff59",
  "11ff4f40ffd999ffffffff4800ff400fff4ff0ff600fff4010ff50f0ffc888dfc888cfc8c8cfcf8fcfcf88",
  "cfc898cfeaafeg13/c8cfcfcfc8cfc88acff8f8cfe988cfc888cfeaeaffd999dff888ffc888cff88fcfcf8",
  "fcfe88fcfc89fefd8f8cf73337ffbbbff73737f73bf7f73337f73337f733f7f73337g13/73737f7333fff3",
  "337f777f7f7b337f7373fffbbbff73b3ff7b337f733f7f7f337fffffff7333ff73f37f40045f40044f4044",
  "4f408f4f53f55f40144f62266f4f0fffffffff404f4fffffff4006cff0044f610c4fffffff5155ffd99ddf",
  "4084ffcf8ccf51ffffcf8ccf6f0f4f4014ef50f44f40025f40024fffffff44cf4f62226f40124fffffff40",
  "025fffffff62ff6f42424f4002cff1135f632a6f591f5f4042ffffffff4f82ff48024f62ff6f4f024f600f",
  "4f6232ef72f26f622f7f62226fffffffeaafefffffff6232ff62226f62227fffffff626fff62626f6222ef",
  "f6666ff32a6f6a2f6f6f62ffffffff62a2ff6af26fffffff6f226ffbbfff6232ef72f26g151/40004f4444",
  "4f408f4f73337f40104feaaaef40005fffffff404f4f42404f4002cfff004fe988cf48004f6262ffd999df",
  "408fff48004f400f4f4f004f600f4f4010ef50f04fcfccdfefaaefcfcfcfcf8fcfff88cfcf98cfefeeefcf",
  "ccdfffffffcfcfcfcfc8cfcf8acfff88cfeff8cfcf88cfffffffdf99dfcf88ffcf88cfcf8fcfefaaefef8f",
  "ffcf98efdff8cfca8fdfffffff42f0ff4f8f4f42004f62326f62226f42ff5fffffff424f4f46444f42f2cf",
  "f3115f6f084f4a004f6262ffdb9fdf4280ff4af04f420f4fff004f620f4f4210ef52f04ffffffff2226ff2",
  "f26ff2af6fff226ff3337ff2226ff2227ffffffff26g10/333fffaaaefff2a6ffffffff262fffbbbfff2a2",
  "fffa226ff22f6fffaaeff66f6ff2f2eff2f26f4f00ff4f00ff4f40ff4fffff5f11ff4f10ffefaaff4f00ff",
  "ffffff6f6fff4f4fff4ff2ffff88ff6f2affffffff4f40ffdfddffcf88ff6f22ff4f0fff4f0fff6f0fffff",
  "ffff5ff0ff5f11df4f00cf4f40cf4f8fcf4f00cf5f11df6f22ef6f22ffffffffcfcfcf4f40cf4f02cfff00",
  "cf6f0fcf5f11df4ff0ffdf9fdf4f8fffff0fcf4f0fcf4f00cf6f0fff4f10ef5ff4cf4f0fff4f0fff404fff",
  "408fff420fff401fff622fff400fffffffff626ffff24fff400fffff0g15/6f6fffffffff44cffff80ffff",
  "fffff4f0fff600fff401fff50g147/"]

/-- Packed bitset 66 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask66 : Nat := sunMask% [
  "fdf6fdfff6fffffffff5fff5fdf6f5fff7f6f7fff6fff6fffffffff5fefffffefff7f7fffff6f5fffef6ff",
  "fffffffefffdfffdfdfeg31/ef7fff6fef6ffff6eg13/7ff66f7fff7f6fffffffe76f7fffffffef6fffffe",
  "fefffffffffefefffffefee7f6fe7eg10/eeg17/6g19/7g37/6g29/6fefffffefff6fefff6fffffeg13/eg",
  "17/eg165/efffdg13/5fffdfffff7g13/6g23/5fffffffffcf7fff4feg51/ef5fff4g145/cf6f5ff66g15/",
  "c66f5ff67fff7f6fffef6f7g14/eeffffefffffe6fdfffffffeeffffceefffffffff56eg15/7f6g11/7g16",
  "/4g10/7fff7ff6g17/7ff7fffffff74g17/4ffff7fffffffff7ff5g10/76g40/cfff7g19/dfff4fffff4ff",
  "fff6g13/dg11/5fffffffffcg23/dg19/5g21/7g164/5g23/dg11/5eg10/5eg11/eg11/eg29/eg21/efffd",
  "fff6fffffffff7dffdfff7g16/d6fdfffffff6f6fffffffdf6f6fffff6fcfffffff6f7ffffc6fffffffdg1",
  "9/7f6g19/dg145/df6g16/5ffdfdf6f6ff67f7f767f6g13/7fef7ffeffefd46ffff46f4f7fefff7e7f6fdf",
  "7fffdffffffdg16/5f6g11/7fef5fff7g145/cfefffffefffffffffd5g11/5g10/cfefffffffffeceg10/6",
  "ffffffefff7fffff7fffffcfefffdg47/efefdffcg14/dfcfefcffdffdfefefeg13/dfffffffffcfceefff",
  "fcffcfefffffeeg10/dfffdffeeg15/dg21/eg145/df6f5ff46g15/d7ff5ff47f5f6e6f6g13/446f7fffff",
  "ffcc7ffff76f6f7fefffffffffd5g10/5ceg29/7fef7fff6fffffffffefffffffff5fff5fff7f7fffffdff",
  "fffff7f6f5fffffffefff7fffffffff6fffff7fdf6fef7f7f7f7fcf6fffffffff5feg15/5f6g19/7g296/4",
  "7g13/5ff77f7ff67feffeefeff5efdffffffff66ffffeefcfffffffff6f4fffeffffe7f6ffe7fffffffdff",
  "4eg29/7fefffff7fffefffffefffffffffdfffdfffffcfffffcfffffffdfffdfffffffcfefffffffffefef",
  "ffffefcfefffcfefffefffffffdfffdfffeg17/eg13/efffffcg152/66g10/7ff7fff6ffff77ffff76f6ff",
  "f7g10/66g10/77ffffeefeg14/67g10/7eg17/eg19/7fdg25/7fffff7fffefefff4f6fffffffff6f6fffff",
  "efffcfffffffefff6g11/cf6fffdfffffdfeg33/5g436/"]

/-- Packed bitset 67 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask67 : Nat := sunMask% [
  "fffffffff7g13/7fffff7fffffff7fff7g33/7f5fffff7g17/dg37/7fff7feg21/7fffff7fffff7fffffff",
  "ff7f7fffffffefffffffeg19/efffffffefeg49/7g69/efffffffff6fefff6fffffeg215/7fffffffff7g4",
  "7/df7fff4g53/ef5fff4g149/5fff6g15/efff7fffffff7fefffff7f7g27/7fdg13/cfefffffffff7g17/7",
  "f6g11/7g16/dg10/7g35/7dg17/dg17/dg10/7g41/eg23/dfff6fffff4g19/dg21/dg23/dg19/7g21/7g18",
  "8/dg11/dg24/eg11/eg29/eg21/efffdfff6fffffffff7g35/efffffffffdfff6fffff7fdfffffff6fffff",
  "fd7g29/6g19/dg173/eg11/eg23/efffeg19/eg33/eg173/eg22/dg22/edg34/efffffdg54/dg23/dfffff",
  "feg34/dg214/dfff7g19/dfff7fffff7g19/4fff7g17/7f7g11/dg11/5g33/ef7fff6fffffffffeg19/7g1",
  "5/7fffffffffeg13/efffff7fdfefef7fff7f7fef6g27/df6g19/7g296/d7g19/7fffffffffeffffdffdg1",
  "5/efcfffffffff7f5fffefffffffefff7fffffffdffdg30/7fefffff7g29/efffffcfffffffdfffdffffff",
  "fcg13/efffffffdfffffcfefffefffffffdfffdg35/efffffcg153/6g31/6fff7g23/7g53/eg19/7g37/ef",
  "ffffdg35/6g11/eg484/"]

/-- Packed bitset 68 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask68 : Nat := sunMask% [
  "fffffffffeg13/7fffffffff7f6f7fff6fff7g17/eg17/ef6g55/7fff6g33/7g11/7g167/efffffffff6fe",
  "fff6fffffeg31/eg165/eg17/5fffffffff7g37/dg11/7fff4g53/ef5fff4g149/7fffeg19/5fffffff7fe",
  "fffff7f7g15/eg27/dfeg41/7g16/dg10/7fff7g23/7g41/7ffdg10/7g45/7g19/dfff4fffff4g31/dg33/",
  "dg19/7g21/7g164/dg23/dg48/eg51/efffffffeg10/dffdg21/7g19/dfeg19/7ffffd7g29/6g19/dg173/",
  "efff7fff7fffeg23/efffeg15/7f7fefff7g27/7feg11/7fff7g149/eg17/ddg11/dg46/7fffff7fffffcf",
  "efffdg78/dffffffeg27/dg29/dg191/dg23/dffffffdg58/ddg10/ddg58/dfffdfffff7g15/7fdg21/eff",
  "fffffff6fef7f7f7f7fff7fffffffff7g17/7f6g19/7g311/7fffff7fffffffffeg41/efffffff7fff7g41",
  "/7fffffff7g69/efffffffffefffffeg11/dg25/eg173/eg31/eg81/eg57/eg25/efffeg11/6g11/ef6g48",
  "2/"]

/-- Packed bitset 69 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask69 : Nat := sunMask% [
  "fdf7g15/7fff7g13/7fff7g13/dg27/6g13/dfffdfdg35/7fff6fef7fffffeg17/ef7g13/ef6f7fffffffe",
  "f6fffffeg23/7f6fefeg11/eg37/7g37/6g31/efffffffff6fefff6fffffeg13/eg201/7fffffffff7g13/",
  "eg35/7fff4g53/efffff4g149/5fff6g15/efef7fffffff7fefffef7g17/eg27/cfefffffffff5feg15/7f",
  "6g11/7g16/dg10/7g36/dg22/7g12/dg10/7g65/dfff4fffff4g19/dg45/dg19/5g21/7g188/dg23/dg76/",
  "efffffffeg34/defdfffffffefefffffffdfffeg22/defffffffdg21/eg19/dg173/eg27/efffffffeffde",
  "g11/efffffffeg14/dg192/eg22/dg10/efefffffffffedeg21/7fffff7fffffcfffffdg71/eg11/efeg29",
  "/efffffffffeg25/eg183/df7f5g19/dfff5fffff5g19/df7f7g21/efffffffffdg11/dfeg37/7g29/7g15",
  "/7g41/7f7fdf7fffffffffdg17/df7g19/7g296/d7g19/7fffffffffefffffefdfffffffff6fffffefcg15",
  "/efffffffefff7fffffffdffdg30/7fefffff7fffffffffeg19/cfffffcfffffffdfffdfffffffdfeg11/e",
  "g13/cfffffefffffffdfffdg35/efffffcg153/6g29/ef6g63/eg17/eg19/7g37/efffffcg35/eg23/dg47",
  "2/"]

/-- Packed bitset 70 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask70 : Nat := sunMask% [
  "fffeg19/7g11/6f7fff6fff6g35/ef6fffffffffeg11/eg33/7fff6ffffffff7g35/77g46/7g120/efffff",
  "ffff6fefff6fffffeg13/eg187/dg13/5fffffffff7g37/dg11/7fffcg53/ef5fff4g149/5ff7g20/5ff7f",
  "fff7fffffff7g45/dg11/77g16/7f7g11/7g16/5g35/7g34/7g12/5g10/77g64/dfff4fffff4g31/dg33/d",
  "g19/7g21/7g164/5g23/dg108/eg10/dffdg20/defdg17/dfeg24/deg49/dg147/eg19/dfffffeg35/efff",
  "eg17/7fefff7g43/eg153/efffffefffffffffd5g11/dg12/eg39/7fffffcfffffdg85/eg25/efffeg35/e",
  "g37/eg145/dfff7ff5g16/dfff5ffdff5fffffeg49/d7g10/ddg32/eg25/5fff5fffff7g15/6fdg21/eg19",
  "/7fff7fffffffff5feg15/7g21/7g296/dg14/dg15/efffffeg17/efeg15/efffffffeg11/dg35/effffff",
  "fffefffffeg13/dg11/cg11/dg21/eg13/cfffffefffffffdfffdg35/efffffcg152/7eg13/7ffffffff7f",
  "fffffff6g50/7g12/eg37/7g37/efefffff6g17/efffcg11/6g11/ef6fffdfffffffeg33/7g436/"]

/-- Packed bitset 71 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask71 : Nat := sunMask% [
  "fffefff7feg11/ef6g11/6f7fff6fff7f7g15/eg17/ef6fffffffffeg11/eg11/6g11/ef7fffffff7fff6f",
  "f5ffdfd5fffff77fffd5g23/57g15/dfffdfdg23/d5ffffdfffdffdg11/5g11/7ffffdfffffdg11/7fffff",
  "efeg45/efffffffefffffffffefefff6fffffeg11/efeg11/efffefeg165/edff5fdfffffefffff45ffcff",
  "fff7g31/cfffefddg10/65ffcffdff4fe7g10/45g14/4fffffff7fff7f6fffef5fff4g145/d7ff7fd7ffff",
  "ff7g13/7ff7ffff7fff7fff7f7g13/dg23/dfff7fdfffffdffffff7g16/7f7f7f777f7f5f7g15/75ffff67",
  "ffff75ff7g13/6ffffff5ff7g17/eg13/65ffffffff6g26/dff6fffffff6fff7f6fffeffffffff5ff5fd5f",
  "fff6fffffffffefdfff4fffffff6g29/ddg16/4dff4ff5ffffffffdg14/5ff5f6fff4fffffff4fffefffff",
  "5ffdffdffdffffeg11/cfffcfffffcffffffffdffdg19/cdg14/cfedffcg37/efffefdg29/5dffffcfffff",
  "f7ffff7ffffff5g16/efeg15/75g10/e5eg22/5efffcfffff6fefffffffffdfffffedffff7defffff6ffff",
  "defdg11/cf7fffffff7g19/dfeg18/d7ffffd6g25/efef6fefefeg13/cffdfffffdg20/cfffffcfffffeg3",
  "8/dffdffffffffdg23/dffdg11/eg11/dfcfefffffffff6f7fff5fefcfdfffcfffffff7fffffff7fdg13/e",
  "fefefcfeg15/4f7fcfdfffffdfffff6g17/efefff6f6fefff7fef5g149/efeg28/dg48/efff5dffffcfeff",
  "fdg18/5g11/7efffffffff5ffffffdefdg17/cfdfffdffdffdfffefeg19/dfffcfdfeg10/dffdffdffdfff",
  "efffdfffffffeg10/defcfffefeg17/cfffff7ffffffff7g17/7ff7ffffffff77g33/77ff7fff7f7ff7g11",
  "/7g18/7f7g13/7fff7fdg12/7fffff5ffffdffffffdg47/dg10/d5g10/ddg11/7ffffdg11/dg15/dg13/df",
  "efdg21/7fdg19/cfefffffffff6fef7f5fff5fff7fffffffff4feg15/efefffffffff7fffffffff7fe7fff",
  "f77efffffffffefeg10/7ffff6fef6fff7f7g32/7ef6fefffffef6fffffffff67eg15/6f6f6fffffffff7f",
  "ff7fff7g291/efffffefffefefffffffcg11/cfffefefffffdg19/efefffffffffefffcfefffeg11/dfffe",
  "g13/cfefefefefffffefffefffffcg165/efefffffeg11/eg63/eg11/efefffefefffefeg11/efffffff5f",
  "eg27/efefffff7g17/efffcg11/6g11/cf6fffdfffffffeg11/eg21/5g436/"]

/-- Packed bitset 72 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask72 : Nat := sunMask% [
  "g23/7g11/7f7fff7fff7g37/7g47/7fffffff7g49/7g167/efffffffffeg11/eg13/eg11/efffefeg165/e",
  "fffdg13/5dffdg37/dfffffddg10/6fffcffdff4g29/cg19/5fffcg296/dg10/7fff7g23/7g31/efffffff",
  "ff6g29/efffffff6fff7feg15/7ffdg16/dg11/6g29/dg17/4dff5ffdg23/dffdf6fff4fffffffcfffeg17",
  "0/dg70/efeg22/dffffefffffefeg15/efffffffeg10/dffdg11/cf7fffffff7g19/dfeg19/7ffffd7g27/",
  "ef6fffefeg13/dg147/eg33/7g31/eg15/7f7feg33/efffff6fefff7fff7g149/efeg28/dg52/5dffffcfe",
  "fffdg18/dg12/eg17/eg35/eg29/eg35/eg43/7g39/7g33/7fff7g55/7fffffdg18/dffffdffffffdg58/d",
  "dg10/ddg28/dg29/dfffdg21/7fdg19/cfefffffffff7fef7f5fff5fff7fffffffff5feg15/efeg455/eff",
  "fffeg57/efefffffffffefffffeg19/eg15/efefffffffffeg195/eg63/eg23/efeg21/eg27/eg41/6g11/",
  "ef6g11/eg33/7g436/"]

/-- Packed bitset 73 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask73 : Nat := sunMask% [
  "fffffff7g27/7f7fff7fffff7g35/7g47/7fffffff7g155/7g61/efffffffffeg11/eg11/efeg11/efffef",
  "eg165/edffdfdg11/4dffcg43/dg11/6fffcfffff4feg27/4fffffff7fff7fffffff5fffcg367/efffffff",
  "ffeg29/eg13/eg12/dff7fdg15/eg13/6g29/ddg16/4fff5ffdg23/dff5f6fff6fffffffcfffeg31/effff",
  "fffffeg31/eg15/efefffeg37/efffeg32/dg16/7g54/dg23/dg10/7g243/dffffffffdg23/dffdg25/cfe",
  "g17/efcg13/7g31/eg15/4fffcfffffffdfffff6g19/efff6fffeg157/eg30/dg52/5fffffcfefffdg31/e",
  "g16/defdg17/dffffffffdffdg31/dfeg19/dfffffffdfffffffeg10/dffdg23/dfffff7g29/7g43/7fff7",
  "g55/7fffffdg18/dg11/dg58/ddg11/dg58/dfefdg43/cg11/7fef7f5fff5g13/4feg15/efeg39/efeg15/",
  "6fff6g41/6g19/7g17/6feg15/7g295/efffffeg57/efefffffffffefffffeg19/eg17/efffffffffeg177",
  "/eg17/eg63/eg23/efeg105/eg482/"]

/-- Packed bitset 74 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask74 : Nat := sunMask% [
  "g23/6g11/6f7fff6fff7g37/6g47/7fffffff7fff6ffffffff5g10/d5g23/57g21/dg23/d5ffffdfffdffd",
  "g23/7ffffdfffffdg73/efffffffffefefffefffffeg11/efeg183/efffdg13/4fffefffff7g37/dg11/65",
  "ffcg20/dg14/eg11/7fefffef5fff4g296/5g35/7g34/65g52/eg15/7g17/efffff4fffffffeg29/dg17/e",
  "fffeg11/dg17/df7g11/cfffffffff7g164/dffffeffffff7g11/dg46/efeg33/efeg303/dfeg15/5fffcf",
  "ffffcfffffff7g27/efdfeg19/efdfffffdg31/7fefffffef5g180/dg48/efffffffffcfffffdg30/7g38/",
  "eg17/eg23/efffeg35/eg11/efeg23/eg145/dg18/5g70/d5g11/dg28/dg29/dfffdg23/dg21/eg23/7fff",
  "ffffff4feg37/7g435/efffffeg13/cg11/cfffffefffffdg21/eg13/cfffffeg11/dfffeg13/eg17/efff",
  "ffcg167/eg17/eg63/eg11/eg11/efeg11/eg45/7g17/efffcg11/6g11/ef6fffdfffffffeg33/5g436/"]

/-- Packed bitset 75 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask75 : Nat := sunMask% [
  "g37/7g101/7g12/7g35/7g16/dfffffdg23/d5g11/dg23/7ffffdfffffdg73/efffffffffefefffffffffe",
  "g11/eg197/efffff4dg40/dfffffdg11/6g24/dg22/7fffff6fffff5g300/7ffff67ffff7dg16/6ffffff7",
  "g34/6g53/6g23/6g23/6g29/dg17/cg35/7g11/4g174/dg23/7g47/dg28/dg17/dg240/dg52/cfefffffff",
  "ffefffff5g17/7g29/efeg15/cfffffdfffffdfffffeg216/dg48/efffdfffffcfefffdg204/7g29/7g34/",
  "7g24/7g34/7g167/dfeg47/eg15/dg17/4g29/7g11/eg17/efeg10/7ffff7g43/efffffffffefeg10/7g16",
  "/7g17/7g295/eg11/eg53/eg239/eg107/eg81/cg11/6g11/eg25/eg21/5g436/"]

/-- Packed bitset 76 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask76 : Nat := sunMask% [
  "fdf7cdffdfeff7f7efffddfffdfdc5f5dff4f7fff7ffd7cfffffffffddfcffffdg14/7f5f4fffffffffdff",
  "fdffddffffeg29/cff7ffe6fef44fffdcdffefeeeff5dfffdfd75fd5g10/c5447fffffffe5ff4ff766ffdd",
  "ffdg15/7f6fe76fffffdffffdfcg17/5g14/d5f45g13/efeg15/7fffff6ff7g26/efefffffffff6fefff7f",
  "f7ff6fefffffdfffefcg186/75fffffff6fff6fffffffefff6fffffff6ff76fcg11/7dffdff7f7ffddffef",
  "ffffff6fffcf6ff7g14/6df7g18/dg11/effff74g10/dg28/eg17/efffffecffffeeg17/effffeg12/dg29",
  "/dfffffcffffdd5fffddffff7fffffffffdff55f57ffff7f77ffff7fffffffff77df5ff777ffffffdg16/7",
  "7fdfdfffffffff57dg15/7f755fffffffff55ffffffffcffcfffddeff6f6effffdfffffd4ffddffff6f66f",
  "fff77ffffffff7d4fffff54g14/7f5dff6ff7ff7dffffdfffff6feg29/d5fffffcffff44ffffffff6f6eff",
  "ffffcfdff74fdfffcfef766g15/dfdfffffffdfffdfffffff6f4dffffffff6fffffdfdddg19/7ff5dg10/4",
  "fffff45g152/ddg10/dffdfcfffcfffffefffefeffdg22/cdffcg19/dfdg31/dg13/ddffcffffffffdecff",
  "fffffffdffdg20/decdfffffffefefcffffddfefeeg17/eeffdefffffffffedecg35/dcg147/46g10/6eff",
  "f5ffefffcecff7fffff77g17/efeffffeeffdefcfffffffff4fcfff7feff55fffffdffffdcg34/5f6dfdff",
  "cffffccffffeeg14/ddg12/eeg17/cffddg22/dddg30/dg11/cffddfcffffefffffeg10/5g11/dg10/c567",
  "ffffffffedeffff777ffefefffffffff6f6fff7ff7ffcfffffdg23/7g13/77fff5g12/eeg14/efeeg10/eg",
  "15/efeffffffeffefeeffffffffeg25/eeg35/eg146/df6f7ffdeg10/5ffdfdfff5fd5ff5feg18/57f5g21",
  "/6f5ffffffff77fffdfffdffdeg19/dg17/7g10/eg17/e6fd5g10/e5567g15/767ffffeeg15/7f7ff75fff",
  "ffffff5fd6g14/7g14/6ef7ff66g296/ddcffffeeefffdfcg15/eeffdfccdfffffffffefcfffefcg15/cde",
  "fffffefffffffffdfdfddg19/ddg10/eefdffdffffecffffeeffffefffffffcfffcecfdfffcfffffffdfdd",
  "dfffffffffcfcfffffffdfeedg10/dcfffffefffffffdfdddg34/eeffffddg153/eeffffff6ff7ff6ffff7",
  "fff7ffffff6f6ffff67ffffffff76g34/76g10/7e6g29/6fff7fe6g10/eg17/5ff5g11/cff4g20/cffefff",
  "fffff6g11/6fffffdffdfffffeg32/7ff6g146/dfffffffcfffff6ffffddfffdfcfffffffff7g17/7f6fff",
  "ff4fffddg66/dfffddg147/"]

/-- Packed bitset 77 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask77 : Nat := sunMask% [
  "fdf7g37/7g39/7f6g13/dg41/7fff6fef6fffffeg19/7g13/e76f7ffffffff7ffffffeg25/efef6g49/7g3",
  "7/6ff7g38/6fefff7ff7ffeg13/eg211/7g13/eg23/dg11/7fffcffff7g17/7g30/effff74g148/d5ffffd",
  "g17/55fffffff7fffffff7fffffffff77ff7g31/dg11/57g30/7g16/dg19/5g16/77ffffffff7d6ffffffd",
  "g14/7f7ffffff7fffdg10/7g32/5g10/65g23/74fdfffcffff76g25/dg13/7dg18/dg34/5fffff77g152/d",
  "g143/dedg34/efdfffffffefefeffffddfefeg22/deg49/cg147/eg53/eg10/deg11/eg22/deg185/effff",
  "feg10/7g22/efefffffffffedeg21/7f7fff7ff7ffcfffffdg71/efeg11/eg27/efefffffffffeg25/eg18",
  "3/df6f7fffeg19/5fdfff5feg19/7f7g21/6f5g21/eg69/dg71/dg336/dg36/efdfffffffffefefffffdg1",
  "5/eg19/dffdg32/efffffffffedg22/efcfdfffcfffffffdffddfffffffffefefffffffdfeg12/dcfffffe",
  "fffffffdffddg35/eg159/eg10/7fffffff7g10/ef6ffff77fffffffffeg34/7g11/7e7g29/7ffffff6g28",
  "/dffdg11/cff5g20/cg11/eg17/dffdg41/7g146/dfffffffeg17/efffffffff7g17/7f6fffffefffdg71/",
  "dg148/"]

/-- Packed bitset 78 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask78 : Nat := sunMask% [
  "g35/6f7fff7fff7g37/6g55/7fff6fff7ffffdfdfffffffff5fffffff7dg14/575g20/dg19/7g16/dfdg32",
  "/dff7g38/6ff7g38/efffff7ff7ffeg11/eg188/75g19/efff6g26/dg10/ddg10/7fffcffff7g15/df7g30",
  "/effff74g149/5ffffdg18/5ff7ffff7f77ffff7fffffffff7fff7g28/77fdg11/57g16/7f75g10/7fffff",
  "ffffeffffffdg19/5ffffffff6ff7fffff7ffffffff7dfffffffdg14/7ffffffff7fffdg10/6g32/5g11/7",
  "g18/effff74fffffcfeff77g25/dg14/dg18/dg19/7ff5g11/5fffff75g152/dg11/dffffeg18/dg22/cdg",
  "70/dg12/dedfffffffffdffdg20/defdg17/dfefeg22/deg49/cg147/eg16/dffefffefcg35/effdeg19/e",
  "g14/dg186/efffffeg10/5g11/dg11/defffffffffedg22/efefff7ff7ffcfffffdg23/7g14/7g34/eg11/",
  "eg29/eg35/eg183/df7f7g14/5ffdfffff5fffff5g47/5ffffffff7g11/dg68/7g15/777g41/7fff7fffff",
  "ffff5ff7g29/7fffff77g311/cg15/efffffefdg15/efeg15/efffffffeg11/dg35/efffffffffeg19/cg1",
  "1/cg10/ddg19/dfeg13/cfffffefffffffdfffdg35/eg159/eg13/6ffff7fff7ffffff6f6ffff77g44/7g1",
  "2/e7g36/6g28/7g17/5g20/cg11/6g11/efffffdffdg38/7g157/eg27/7g17/7fffffffefffdg71/dg148/"]

/-- Packed bitset 79 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask79 : Nat := sunMask% [
  "g27/dg31/eg19/7f7fefffffffffdfffdg41/7fffffef66ffffeg22/7g11/777fffffffff7fffff766g24/",
  "efefeg12/eg35/eg38/6ff7g38/6fefff7ff7ff6fffffffdfffffdg186/77g19/efffeg10/76g14/dffdff",
  "fffffddg10/7ffffffff7g14/6ff7g30/effff7g11/dg52/ecffffeg18/eg17/dg29/dfffffeffffff7fff",
  "ddg17/ddfffffff7ff7ffff7fffffffff77df5ff777g38/dg31/57ffffffffeffefffddeg16/dcffdfffff",
  "6feeffff77ffffffff7d4fffff55g20/6ff7ff7dffffdfffff6g31/d5g10/6eg24/cfdfffcfffff6g25/dg",
  "13/7dffffffff6fffffdfffdg40/cg153/ddg15/efffefffffeg31/eg23/dfdg45/ddg11/decg34/efffff",
  "ffffefefcfffffdfefeeg21/defffffffffeffcg184/eeg22/ceg28/effffffefffdeg11/eg17/dg40/dfe",
  "g10/ddg20/dg32/dffdg24/ddg42/dffddfdffffefffffeg10/7g22/e767ffffffffedfffff777ffefefff",
  "ffffff6f7fff7ff7ffcfffffdg55/eeg16/eeg10/eg24/effffeeg35/eg35/eg148/eg25/dfdfffdfeg43/",
  "efdg70/eg20/dg13/dg18/eg28/dg12/eg29/eeffffeg299/eg136/eg23/ceefffffcfffffffffdfdfffff",
  "ffffcfcg10/eg11/dcfffffefffffffffdddg34/eeg160/efffffffff7g18/ef6ffffeg10/eg34/7g13/eg",
  "29/efff7feg29/dg17/4g23/eg29/dg41/6g154/dg17/dfffffffff7g17/7f7fffff5fffdg67/dfffddg14",
  "7/"]

/-- Packed bitset 80 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask80 : Nat := sunMask% [
  "g13/7f7g19/efffffffff7g35/7feg55/7fffeffffffffdfdfffffffff5ffffffffdff5g11/575ffffffff",
  "fdfffff777ffdg36/dg34/dff7dg13/eg23/6g41/eg11/eg200/77fffffff7fff6fffffffefffeg26/dffd",
  "ff7ffffddg10/6fffcg19/6ff7g30/effff7cg10/dg52/edffffeg36/dg29/dg12/7ffffdffff7g13/dff7",
  "ffff7fffffff7fffffffff77ff5ff777g38/57g16/7f755fffffffff77g15/dffff6g14/dffffffff6feff",
  "ffff7ffffffff7dfffffff5g14/7g12/dg10/6g32/5g10/67ffffffff6f6fffffffefffffcfffffcfff7f6",
  "g25/dg13/7dffffffffefffffdfffdg19/7ffddg10/5fffff7dg152/dg16/eg41/eg71/ddg294/6g11/7g1",
  "1/effff7fffff77g28/deg11/6g58/5f7g11/dffffeg16/dg31/dffddg23/dg43/dffddffffffefffffeg1",
  "0/5g11/dg11/defffffffffedfffff777g16/6fffffffffcfffffdg23/7g31/eg17/eg11/eg29/eg238/df",
  "fffffffdffdffdfeg45/dg20/dg182/eg305/efffffdg23/dg11/eg29/eg11/dg23/dg11/efffffffffeg1",
  "1/efffffffcg11/cg10/ddg11/cg23/cfffffeg10/ddg35/eg167/6fffff6g15/6f6ffff7g45/7g11/7f7g",
  "33/7ffeg46/5g20/cg11/6g17/dffdg38/7g163/7g21/7g17/7fffffff7fffdg71/ddg147/"]

/-- Packed bitset 81 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask81 : Nat := sunMask% [
  "g10/efffffeff7fffeg11/ef7ffffffffeg14/7g21/eg22/eg24/effffeef7fffeg10/ddfffffffd5g13/d",
  "fffffffff5f5g15/7f5dfdg17/dffdffd5fffffdffdffdfdfffff7g15/7ffffdfffffdfffffcffefffffef",
  "feffeg20/effeg26/dg11/efffffdffeffeg11/effeff6ff6g26/dffffffff77g29/7g28/7g18/7g40/7ff",
  "ffff7g16/75fffffdfefffff55g40/77f7ffddg10/67ffcg19/65f7g20/7fff7f6fffef5fffcg145/dff75",
  "g26/7fdff7ff77g19/77f7g14/77fd7ffffddfdg11/57g16/7ff55f77ff7ffff7ffffffffeffefffdfeff6",
  "7g19/eff6ff6fff7f7g17/4g14/67fffffffdfff7fffffdfdffffffffeffeg20/6ff4g10/e65ffffcdf6fe",
  "effffffeg13/6ff67g25/dg17/cfefffffffffdfffdfffffff6fe6efffffff7ff55fffffff4fffffffffdg",
  "152/dg10/ddg23/dg22/cdg22/edeg33/efefffffffffddg151/edffdfcg23/cfffffefffdg37/ddffffff",
  "ffdg38/effffcfffdffcfffeg12/efff5ffcffffffff7fefffffffff7f7g17/eeffdeg19/dff5fffffdfff",
  "ffdffffffeeeg14/7ffefffffeff5g11/dfdffffeefffdg11/dg31/cffddg16/dffcffcdg34/efeffffffd",
  "ffddg12/edffffffff55g11/dfdfffffffffdedg14/77f5g16/edffdffdffcfffffdg23/7ff5fff7ffffff",
  "f5fff5g13/eg77/eg17/efffffeg176/dffffffdg11/dffdg10/ddg46/ddfffffffddg11/dfdg26/dffdg1",
  "7/effffffff7fff6g23/dg21/eg15/dg17/4ff6ff6fe6eg19/7ff7ff7fffefffffffffeeg23/eg10/eeg34",
  "/efefffefffffeg18/eeg321/eeg10/efffffffcg10/ecfffffeffffddg21/eg13/cffffceg11/dffffeff",
  "ffeg17/effffffeefffffdg153/eefff7ffffffff6ffffffff7ff7fffff6ffff67g44/7g13/6ffffeeeg14",
  "/7efeffffffff7ffeg19/6g14/dg26/6fffffcg11/6g11/efffffdffdffffffff6ff6g26/5g151/efffffe",
  "fffffefff7g17/7g25/efffdfeg33/ddffffffeg15/7fefffdfffff5dg147/"]

/-- Packed bitset 82 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask82 : Nat := sunMask% [
  "g35/ef7g45/eg55/7fffeg10/dffffffffd5g13/dfffffffff7f5g15/7f7ffdg33/dffdfdg26/dfffffdff",
  "fffeg11/eg23/eg41/eg11/eg11/eg188/75fffffffefffff5g42/7f7ffddg10/67ffcg20/df7g26/6fffe",
  "fffffcg145/dff75g26/7fdff7ff7g21/7f7g26/dg11/57g16/7ff5g27/dffff67g22/6ff7fff7f7g17/5g",
  "14/67g11/7fffffffdg32/7ff5g11/75ffffdff6fffffffffeg13/eff77g25/dg33/dg19/7ff5ffffffff4",
  "fffffffffdg152/dg10/ddg46/cdg22/edeg45/ddg155/dg74/dffffffffdg47/dffdfffeg19/cg41/efff",
  "eg227/edg21/dfdg27/7f7g16/edffffffffcfffffdg23/7ffdg11/5fff5g292/dffffffdg11/dffdg11/d",
  "g68/dg86/dg21/eg33/4ff7g26/7ff7g442/eg11/efffffffcg11/cfffffeffffddg21/eg13/cfffffeg11",
  "/dg35/efffffdg153/effff7ffffffff6ffffffff7ffffffff6ffff7g45/7g13/7g36/eg34/dg32/cg11/6",
  "g11/efffffdffdg38/7g157/efffffeg21/7g25/efffdfeg63/dfffffdg148/"]

/-- Packed bitset 83 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask83 : Nat := sunMask% [
  "g19/7g17/7g23/7g77/7g23/d5g13/dg11/5g15/7ffffdg23/d5g11/dfffffff7g15/7ffffdfffffdg17/e",
  "g23/eg41/eg11/eg11/efffff6g182/7g15/5g41/7f7g15/7g23/dg340/67g22/6ff7fffff7g17/7g14/67",
  "g11/7fffffffdffffffffeg23/6ff5g11/7ffffffff6g23/6g29/dg17/cg23/6ff7ffffffff7ffdfffffff",
  "f4g173/ddg70/edeg33/efefffffffffddg181/dg47/dfffffffffdg47/dffffffeg65/eg41/eg52/dg11/",
  "dg31/dffddg16/dffdffcg44/dffddg35/dg28/77f7g16/efffdfffffcfffffdg23/7ff7g11/7fff5g454/",
  "7g49/eg15/dg17/6ff7ff6feg21/7ff7g16/eg35/eg35/eg11/eg341/eg11/eg30/dg22/eg18/dg40/eg17",
  "2/7g17/7g13/7g45/7g70/6g14/dg26/6fffffcg11/6g20/dffffffff6ff7g26/5g436/"]

/-- Packed bitset 84 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask84 : Nat := sunMask% [
  "g37/7g45/eg55/7fffeg11/dffffffff5g25/5g15/7f7ffdg36/dg34/dfffffeg11/eg23/eg41/eg11/eg1",
  "1/efffff7ff7g179/77fffffdg50/7ffffddg10/67ffcg19/6df7g26/6fffefffffcg149/7g26/7ffff7g2",
  "4/7f7g15/7fdg20/57g16/7ff55g10/7g20/6g23/6ffffffff7g17/7g14/6g29/eg23/7ff7g10/e7ffffff",
  "ff6fefffffffeg13/efff7g25/dg29/dfffdfffffff6ff7efffffff7ffd5fffffff4fffffffffdg152/dg1",
  "1/dg70/edeg45/ddg155/dg74/dffffffffdg47/dffcfffeg16/5g11/7g35/deg22/5g47/5g18/eg48/dff",
  "ddg23/dg43/dffddg12/eg10/5g41/7f5g16/edffffffffcfffffdg23/7ffdg11/5g315/dffdg11/dg47/d",
  "g20/dg108/eg33/efffffeg33/eg435/eg11/efffffffcg11/cg10/ddg35/cfffffeg11/dg35/eg164/7ff",
  "ffffff6g17/7ffff7g45/7g13/7ffffffeg26/7ffeg67/cg11/6g17/dffdffffffff6ff7g26/7g185/7g29",
  "/dg65/dfffffddg147/"]

/-- Packed bitset 85 in the quad geo8r04pos z certificate. -/
noncomputable def certificateQuadGeo8R04PosZMask85 : Nat := sunMask% [
  "g37/7ffffffffeg59/eg32/7g24/dg13/dg11/5g17/7ffdg30/dfffffdg28/dfffffdfffffeg35/eg41/eg",
  "11/eg11/efffff7g29/dg152/7g15/5g41/7g17/7g23/dg187/7g27/7fdff7ff7g21/7f7g15/7fdfffffff",
  "fdg11/5g17/7ff5g11/7g20/77g19/eff6ffefffff7g17/6g14/67g11/7g16/effeg20/6ff6g10/e7fffff",
  "fff7g23/eg29/dg17/eg23/6ff6ffffffff7ffdffffffff4g174/dg70/edeg35/efffffffffddg181/cfff",
  "ffeg51/dg47/dffffffeg16/5g13/eg11/7g17/efffdeg22/5g19/eg15/7g79/cfffdg22/cg44/dffddg12",
  "/eg24/dg27/7f7g16/edffffffffcfffffdg23/7ffdg11/5g113/efffffeg388/eg33/6ff6ff6g23/7ff7f",
  "f7g13/eg24/eg11/eg34/eg11/eg18/eg322/eg30/eg11/dg82/effffffeg165/7g31/6g45/7g13/6g21/7",
  "g49/dg32/dg11/7g17/dffdffffffff7ff7g26/7g215/dg59/7fffffdfffffdg148/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R04PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R04PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R04PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R04PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R04PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R04PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R04PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R04PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R04PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R04PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R04PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R04PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R04PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R04PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R04PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R04PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R04PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R04PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R04PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R04PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R04PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R04PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R04PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R04PosZMask23
private noncomputable def m22c450 : Nat := certificateQuadGeo8R04PosZMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R04PosZMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R04PosZMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R04PosZMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R04PosZMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R04PosZMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R04PosZMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R04PosZMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R04PosZMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R04PosZMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R04PosZMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R04PosZMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R04PosZMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R04PosZMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R04PosZMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R04PosZMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R04PosZMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R04PosZMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R04PosZMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R04PosZMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R04PosZMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R04PosZMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R04PosZMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R04PosZMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R04PosZMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R04PosZMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R04PosZMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R04PosZMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R04PosZMask52
private noncomputable def m50 : Nat := certificateQuadGeo8R04PosZMask53
private noncomputable def m51 : Nat := certificateQuadGeo8R04PosZMask54
private noncomputable def m52 : Nat := certificateQuadGeo8R04PosZMask55
private noncomputable def m53 : Nat := certificateQuadGeo8R04PosZMask56
private noncomputable def m54 : Nat := certificateQuadGeo8R04PosZMask57
private noncomputable def m55 : Nat := certificateQuadGeo8R04PosZMask58
private noncomputable def m56 : Nat := certificateQuadGeo8R04PosZMask59
private noncomputable def m57 : Nat := (sunMask% ["g4320/"])
private noncomputable def m58 : Nat := (sunMask% ["g4320/"])
private noncomputable def m59 : Nat := certificateQuadGeo8R04PosZMask60
private noncomputable def m60 : Nat := certificateQuadGeo8R04PosZMask61
private noncomputable def m61 : Nat := certificateQuadGeo8R04PosZMask62
private noncomputable def m62 : Nat := (sunMask% ["g4320/"])
private noncomputable def m63 : Nat := certificateQuadGeo8R04PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo8R04PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo8R04PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo8R04PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo8R04PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo8R04PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo8R04PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo8R04PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo8R04PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo8R04PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo8R04PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo8R04PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo8R04PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo8R04PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo8R04PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo8R04PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo8R04PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo8R04PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo8R04PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo8R04PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo8R04PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo8R04PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo8R04PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [111274, 60, 63067, 9986, 34410, 157769, 94143, 43601, 27035, 124436, 123054, 78932, 161797,
    205598, 37637, 69848, 44568, 94038, 199446, 34745, 100695, 100791, 53429, 68224, 64648,
    208662, 123082, 94190, 27003, 157871, 315972, 10295, 139845, 100758, 27325, 94470, 79063,
    107093, 129733, 148650, 139328, 157951, 79174, 254, 34696, 247743, 27517, 79436, 346676, 686,
    161291, 161274, 168407, 39365, 27626, 208168, 193444, 205530, 39015, 27502, 114954, 369526,
    285670, 79477, 94935, 128598, 48867, 160781, 211425, 125673, 166963, 70327, 70359, 80036,
    129934, 46126, 35086, 49401, 150581, 27468, 161433, 209411, 66982, 70996, 129782, 28289,
    150525, 302310, 158065, 221055, 11458, 272429, 44646, 199345, 39050, 267643, 220391, 104227,
    236088, 375419, 359965, 101234, 11632, 277817, 321884, 44755, 208759, 11538, 64005, 196422,
    111341, 101222, 28366, 280353, 64729, 261040, 199751, 45381, 70981, 11075, 12315, 1765, 39547,
    112548, 70765, 100997, 1382, 11058, 107968, 43944, 169237, 160784, 28350, 266628, 150774,
    140098, 95638, 70855, 40556, 28417, 64797, 53880, 151070, 206232, 64891, 281642, 71076, 12035,
    150927, 1282, 129948, 205857, 53796, 14705, 200004, 13486, 180445, 368893, 114987, 270005,
    28064, 35925, 158270, 30750, 3769, 62121, 250171, 38164, 180418, 170679, 217651, 81699,
    112959, 147444, 200901, 205718, 270870, 205733, 211757, 81795, 310213, 2574, 13639, 12812,
    81289, 14821, 300581, 43984, 325032, 68652, 178097, 335531, 39770, 227813, 160933, 158695,
    180648, 158347, 407602, 193934, 260211, 54109, 196491, 140218, 28764, 243629, 40649, 42881,
    39916, 2556, 252819, 96284, 124651, 187062, 81869, 163909, 69033, 304212, 54122, 13817,
    116252, 43981, 151451, 74310, 71733, 250156, 74323, 371271, 13346, 101892, 38387, 272104,
    201725, 242427, 14966, 304103, 31095, 35458, 111394, 211648, 12789, 206349, 261342, 12934,
    271562, 267030, 242317, 164226, 272885, 151592, 143769, 280473, 143215, 101970, 123716, 73337,
    189774, 112774, 244269, 362064, 126149, 152427, 149208, 162195, 153257, 74476, 292957, 73528,
    255752, 164596, 15267, 377891, 130928, 304822, 147791, 4645, 159470, 85737, 4773, 15589,
    55911, 140892, 267096, 259759, 161009, 56042, 327218, 229790, 310256, 189904, 98236, 117854,
    322646, 17337, 15891, 290107, 247143, 15923, 118131, 17481, 147866, 74013, 45588, 153553,
    30474, 260633, 385433, 132729, 189949, 269638, 68580, 186377, 96510, 201161, 54508, 101437,
    29873, 229112, 72234, 222204, 97683, 218242, 137084, 247195, 117506, 136796, 115054, 294555,
    294333, 167445, 113167, 5382, 317687, 338250, 123763, 181427, 255409, 159282, 116971, 396684,
    73687, 152504, 65169, 273122, 180697, 5467, 50963, 270411, 16960, 127113, 200448, 267064,
    117067, 55862, 5532, 300660, 206057, 291694, 304531, 212592, 321411, 190444, 403206, 331720,
    288228, 3461, 43271, 139135, 98189, 152031, 209334, 229815, 17242, 14582, 334605, 175841,
    152868, 14638, 190284, 144431, 261445, 147542, 38507, 113489, 233820, 267188, 220569, 132770,
    117922, 85550, 137681, 153569, 30667, 284787, 5243, 259627, 128985, 84296, 97259, 48976,
    400917, 281020, 128888, 131689, 31197, 292492, 152293, 143891, 127094, 83205, 223388, 53096,
    299543, 300342, 189848, 244049, 105538, 41015, 262091, 43188, 4465, 66843, 14493, 132077,
    67286, 31464, 72648, 131021, 152588, 45559, 152619, 193799, 51064, 270580, 294851, 259760,
    152717, 69061, 315045, 131241, 153455, 181568, 83944, 205787, 136897, 98325, 226961, 201415,
    211051, 294969]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [56222, 124901, 56235, 200745, 141087, 62042, 337380, 194348, 330389, 152076, 74183, 250765,
    147894, 118180, 273820, 218623, 406850, 141121, 123934, 341169, 144726, 331769, 132989,
    295307, 390781, 357714, 126493, 5693, 142462, 352179, 223735, 213167, 262678, 343785, 145017,
    56732, 341384, 256166, 5803, 398663, 423860, 230242, 256202, 344345, 321761, 206867, 305341,
    209768, 423112, 305377, 201811, 316042, 188644, 262809, 249043, 262824, 267275, 376206,
    425777, 6167, 341577, 423146, 86884, 396806, 380374, 19375, 327575, 213557, 182365, 87012,
    41502, 57115, 357991, 195559, 196276, 355607, 389825, 327619, 369756, 383701, 244991, 213751,
    354762, 230664, 20029, 263236, 425806, 332102, 20087, 254090, 182619, 213830, 388347, 251412,
    349062, 305855, 388367, 311758, 372706, 271089, 148323, 365864, 274680, 333921, 41549, 359948,
    414140, 333950, 373986, 358131, 182798, 390417, 336064, 358192, 194733, 207306, 274782, 20513,
    420232, 352534, 20629, 269076, 425813, 381937, 371158, 230912, 230929, 407128, 361317, 403257,
    296278, 224430, 224497, 310985, 408896, 417088, 88042, 420515, 154095, 191718, 344912, 88168,
    425827, 258747, 392234, 301009, 331406, 306257, 296507, 393103, 343990, 418614, 318277,
    364588, 58102, 416482, 88302, 199319, 323808, 401283, 251764, 338580, 88420, 119590, 88441,
    338640, 417168, 425855, 326465, 423512, 323880, 425857, 7557, 172664, 278386, 58330, 414274,
    256932, 7725, 220936, 316426, 67940, 364663, 306472, 58541, 202827, 275315, 423623, 179699,
    363052, 384934, 165093, 7798, 316950, 88924, 425880, 363092, 289142, 328119, 289163, 340460,
    341812, 425899, 404447, 425904, 356087, 272223, 207430, 425935, 257137, 58877, 419641, 154756,
    386788, 380711, 33183, 89270, 183722, 33193, 376604, 124246, 59107, 120124, 214926, 106415,
    7984, 203290, 264251, 376648, 75908, 41845, 296989, 203378, 328320, 186516, 59315, 373006,
    347271, 399835, 91755, 424622, 307933, 350684, 331257, 174765, 284253, 290597, 24786, 356485,
    238577, 297918, 285242, 185113, 134425, 301699, 409324, 351391, 414621, 403720, 342679,
    216528, 371024, 141505, 257870, 326843, 51968, 379315, 238696, 325455, 255400, 370378, 150211,
    390316, 278841, 278849, 372387, 329271, 373714, 390682, 232813, 129076, 78289, 350068, 422801,
    370410, 156933, 78320, 160304, 25349, 148899, 148488, 247795, 386150, 248532, 400065, 419367,
    146639, 216804, 374608, 366629, 324751, 78470, 315530, 277258, 366730, 424636, 289855, 33984,
    265791, 356545, 62894, 176727, 394102, 185532, 425945, 279029, 239146, 425953, 93145, 342969,
    135648, 357416, 329444, 210581, 425969, 141826, 205034, 258299, 389713, 205046, 403986,
    226268, 394178, 234913, 417406, 324868, 52466, 205109, 324880, 124335, 356677, 379398, 208047,
    220066, 419287, 284523, 359864, 129660, 136144, 175663, 279182, 123005]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26586, 39, 37518, 26603, 69619, 34351, 93965, 93922, 34509, 68982, 127260, 301585, 279242,
    284606, 266336, 160676, 10401, 26955, 63097, 107767, 10139, 34421, 260271, 161377, 94351,
    220097, 285985, 103054, 299006, 34568, 282294, 768, 270378, 266459, 38853, 94310, 106967,
    272239, 266355, 34616, 150384, 125511, 308868, 266400, 136277, 351616, 112182, 179060, 111303,
    125596, 248593, 403186, 259368, 79098, 115568, 104553, 104395, 64036, 37935, 179933, 150372,
    34807, 136307, 45865, 128563, 205457, 287357, 10848, 70550, 369109, 222461, 70884, 112530,
    94629, 114902, 70471, 299958, 28021, 49856, 28513, 70800, 107957, 70611, 205689, 320629,
    260681, 70577, 95005, 35396, 104534, 139345, 163821, 300282, 11031, 96128, 11493, 115766,
    268474, 11435, 37969, 268504, 211627, 189711, 81745, 52933, 29562, 250230, 12179, 267651,
    266581, 115860, 10930, 1121, 28238, 95138, 95660, 28402, 61809, 112334, 199762, 12164, 103318,
    49981, 1720, 260893, 12083, 220402, 200837, 294052, 49157, 221477, 29577, 37945, 327187,
    116239, 104858, 12894, 294192, 13803, 168888, 39967, 242942, 206586, 158673, 81571, 161838,
    72316, 144015, 357817, 15446, 98116, 197726, 85462, 357855, 3647, 84205, 126413, 5161, 5280,
    101539, 80583, 1169, 1099, 49609, 1638, 189549, 80389, 112561, 158404, 1782, 53903, 205855,
    208176, 150941, 103338, 40577, 3805, 54095, 294126, 142203, 193963, 101664, 208879, 200884,
    201582, 71117, 81835, 223537, 151426, 158475, 206446, 209548, 221168, 312888, 142970, 175895,
    371565, 13266, 400634, 217684, 50159, 130505, 31041, 136592, 81564, 180639, 50619, 212455,
    286682, 375276, 239666, 136783, 96730, 273380, 117591, 273027, 290881, 170290, 130765, 130860,
    72539, 381020, 147500, 31390, 181485, 339897, 166378, 317468, 3367, 255854, 206687, 267129,
    152697, 105756, 273223, 387363, 233679, 53156, 15784, 242455, 3542, 97121, 72670, 171113,
    29218, 261486, 223062, 82798, 244177, 348133, 200705, 201501, 383034, 220864, 30637, 50391,
    365543, 352057, 368439, 110539, 240850, 148834, 62622, 62639, 397463, 74598, 318121, 420658,
    355830, 110696, 75271, 58223, 7336, 340124, 278382, 381042, 7481, 410850, 372288, 231340,
    401336, 289082, 263874, 108604, 202841, 245537, 88901, 231732, 396173, 159908, 219332, 302798,
    128119, 380068, 409279, 134111, 390669, 24732, 240206, 354291, 358965, 175102, 425998, 93881]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [78784, 48221, 208505, 108714, 100749, 79079, 310418, 314902, 49251, 377, 69795, 178917, 63108,
    27195, 279879, 61780, 266620, 63136, 269881, 150539, 94286, 61576, 95454, 310445, 150882,
    125789, 293777, 208122, 267937, 236142, 260835, 54060, 112282, 38961, 95198, 70521, 70530,
    180332, 1155, 79617, 79653, 80077, 96167, 151244, 35529, 315574, 239, 34531, 111565, 70798,
    291517, 79951, 124917, 43758, 158132, 123231, 38006, 2629, 101325, 344106, 212206, 105422,
    270022, 126016, 201356, 50223, 65661, 158822, 38068, 131529, 364113, 202124, 108538, 244872,
    379011, 47374, 51287, 7394, 249832, 183393, 418103, 335026, 183837, 410574]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43579, 85, 48221, 100741, 49251, 112113, 108721, 63136, 128514, 314902, 63108, 69795, 178917,
    34467, 303824, 266620, 94016, 61576, 27195, 95454, 61780, 35293, 360375, 49286, 61607, 78980,
    10420, 208122, 27642, 267937, 254492, 125789, 226737, 149158, 239, 94286, 34530, 189455,
    61750, 97341, 95198, 270044, 1155, 43758, 79653, 28578, 54036, 199538, 38006, 302524, 344106,
    261401, 212206, 152278, 117522, 212263, 144074, 294614, 304852, 201356, 315574, 364113,
    206182, 48695, 202124, 108538, 244870, 379011, 332164, 32562, 374902, 7394, 249832, 183393,
    361941, 265222]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo8R04PosZ_c5` for the quad geo8r04pos z case. -/
noncomputable def quadGeo8R04PosZ_c5 : List Nat :=
  [208505, 108714, 100749, 79079, 310418, 108721, 178917, 314902, 26826, 69753, 377, 150327,
    69795, 272142, 48837, 70071, 269881, 310445, 180332, 79617, 125789, 226737, 293777, 10420,
    112282, 70530, 80077, 266876, 101325, 315574, 97190, 43758, 169225, 123231, 104097, 294128,
    208862, 340034, 222772, 151416, 389756, 327253, 250288, 80888, 270022, 237137, 74559, 126016,
    201356, 50223, 344254, 335409, 65661, 38068, 131529, 364113, 379451, 202124, 108538, 416363,
    47374, 365117, 7291, 75493, 249832, 365935, 32964, 335026, 410575, 204631]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) quadGeo8R04PosZ_c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [43579, 85, 48221, 10005, 208505, 112113, 108721, 49251, 69753, 63136, 128514, 63108, 69795,
    61576, 310418, 78980, 272142, 49286, 61607, 10420, 290019, 199538, 226737, 78781, 61750,
    95198, 125789, 266876, 322537, 101327, 149158, 315574, 34530, 1155, 43758, 79653, 61854,
    344106, 212206, 237137, 73787, 74559, 126016, 132082, 65661, 38068, 48695, 108538, 416363,
    379011, 32562, 47374, 51287, 172251, 21688, 361941]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 37518, 298901, 26603, 69619, 85, 48221, 43579, 93922, 78781, 34509, 160676, 266336, 94016,
    103054, 284606, 205412, 107767, 26955, 94408, 94351, 94310, 94224, 37611, 61576, 34467,
    299006, 64036, 128563, 112107, 63136, 63108, 34568, 282294, 61605, 112113, 108721, 220097,
    285985, 27195, 34616, 43849, 260747, 78980, 53488, 266355, 128514, 49251, 115527, 266400,
    37994, 150384, 70111, 128547, 360375, 28021, 279565, 53473, 37819, 236290, 239, 94980, 115608,
    10503, 400348, 61750, 199538, 43960, 34530, 189455, 136277, 70886, 10357, 267945, 221354,
    45865, 243562, 11435, 129466, 10420, 179933, 49856, 79090, 70577, 94997, 104542, 293908, 1169,
    139345, 1299, 123214, 68531, 163894, 200091, 346720, 260681, 94512, 35396, 80583, 54070,
    300282, 95148, 125789, 272171, 256044, 226737, 12894, 344106, 206446, 177964, 159152, 152233,
    101539, 115860, 95198, 163821, 270044, 79951, 189549, 95660, 112561, 48918, 79653, 11260,
    12164, 49949, 1720, 128747, 1335, 269949, 95711, 193963, 169878, 136670, 286934, 299355,
    43031, 163090, 52933, 13803, 68634, 243795, 149158, 130040, 161943, 72316, 229897, 190359,
    196181, 137368, 237137, 241363, 73787, 15446, 196234, 250529, 291709, 166055, 162017, 54705,
    105184, 131364, 311693, 223524, 150745, 39843, 1121, 193500, 291517, 12324, 11031, 108876,
    1155, 80389, 37969, 286168, 28737, 200837, 294126, 142203, 294052, 239758, 200884, 379812,
    71117, 223541, 200114, 71625, 116239, 84381, 158527, 250290, 158334, 108947, 142970, 400634,
    292505, 142295, 158673, 206599, 212206, 223352, 226868, 282546, 131739, 273027, 165868,
    170290, 311608, 299266, 159254, 233758, 127584, 394216, 170827, 83337, 102128, 226667, 153246,
    236684, 128937, 320667, 111926, 244331, 102152, 241288, 163228, 130860, 72539, 147500, 159369,
    15439, 389169, 51002, 142412, 317468, 288363, 3367, 131103, 304906, 15784, 97121, 72670,
    123450, 262235, 31900, 212130, 223062, 144527, 84205, 220864, 5161, 3656, 313147, 5280, 48695,
    404927, 113649, 181925, 108513, 369694, 145433, 368394, 315275, 244870, 230575, 269047,
    365772, 118859, 240850, 57649, 148834, 379011, 207168, 182714, 219090, 397463, 87634, 68889,
    419744, 74675, 245162, 365101, 396915, 420240, 377911, 281123, 6931, 6971, 7000, 331153,
    224699, 167778, 418793, 110696, 45634, 258808, 306405, 41722, 58523, 21676, 202841, 7747,
    334389, 263940, 278428, 7945, 219332, 361941, 380068, 302251, 319888, 397347, 391086, 219832,
    359020]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69361, 108348, 100741, 63097, 301585, 49286, 260671, 43719, 10401, 303824, 10139, 112182,
    79868, 222547, 242278, 61671, 12083, 94830, 70026, 308868, 299040, 269881, 287357, 128733,
    136307, 12179, 11493, 70550, 35293, 269933, 302524, 106967, 79285, 254492, 266581, 70798,
    44050, 107957, 61780, 205689, 2609, 194047, 236439, 228369, 98116, 200705, 100909, 267651,
    136935, 10930, 97341, 1117, 35971, 70611, 103318, 150941, 103338, 211627, 96231, 80774, 81223,
    158475, 221477, 104858, 189197, 209548, 96526, 161838, 250326, 117522, 112733, 273380, 143853,
    117591, 290069, 83312, 44263, 96878, 140414, 329650, 357817, 294614, 113367, 304860, 201356,
    132155, 4878, 159502, 105756, 334342, 387363, 56019, 304547, 137617, 123909, 261486, 136915,
    315574, 294738, 383034, 126413, 149089, 206182, 50391, 126467, 380317, 108538, 426006, 416403,
    224686, 7394, 7432, 251792, 313779, 183393, 426017, 347011, 409279, 134111, 265222, 232766,
    243103, 259020, 26404]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26586, 37521, 69361, 49274, 34794, 100741, 49286, 10471, 63097, 260671, 169403, 43719, 303824,
    94198, 303805, 48846, 242278, 157798, 308868, 161228, 35293, 802, 124499, 272142, 136307,
    221067, 106967, 12179, 129981, 260874, 44050, 43682, 302524, 236439, 179095, 228369, 17180,
    30513, 200705, 79285, 100909, 136935, 136412, 61780, 280396, 115833, 126966, 290804, 211627,
    96231, 188307, 282399, 170135, 80774, 111369, 200977, 2609, 189197, 198195, 300615, 96526,
    250326, 17833, 117522, 180672, 30046, 117826, 65609, 41105, 113367, 304860, 201356, 132155,
    105756, 137617, 123909, 250577, 315574, 149089, 380317, 198923, 87725, 416040, 119062, 7394,
    367730, 313779, 183393, 347011, 26404]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26586, 10005, 26702, 49274, 49286, 63097, 301585, 34421, 127260, 94198, 10401, 272142, 287357,
    10848, 308868, 34807, 115568, 150372, 136307, 377862, 290019, 106967, 12179, 28677, 70550,
    28567, 266620, 209438, 194047, 242942, 179095, 98116, 136915, 315574, 200705, 267651, 254492,
    266581, 35244, 70611, 211627, 300396, 151426, 200977, 2609, 29577, 37945, 50159, 180835,
    152280, 36466, 72402, 50956, 357817, 117006, 105756, 387363, 304547, 244177, 84233, 383034,
    126413, 50391, 380317, 392078, 32562, 172251, 251792, 380261, 332660, 159908, 379159, 409279,
    92015]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26586, 26702, 27271, 49274, 34794, 49286, 10471, 220087, 157798, 43719, 94198, 10401, 287357,
    303805, 272142, 150372, 43902, 115576, 136307, 79285, 157914, 100909, 104431, 12178, 377862,
    43682, 28677, 48908, 28386, 70611, 28567, 115833, 221067, 194047, 300615, 179095, 299309,
    129981, 205698, 70550, 169218, 150608, 44831, 290804, 188307, 80660, 282399, 80774, 1957,
    280905, 200977, 2609, 1995, 96526, 250326, 229503, 117520, 36466, 143243, 72402, 50956,
    357817, 30046, 117006, 294614, 41105, 304860, 201356, 132155, 387363, 304547, 181113, 123909,
    250577, 136915, 84233, 149089, 50391, 182628, 392078, 426006, 7394, 67852, 410768, 313779,
    58681, 332660, 214942, 324017, 379161, 409279, 92015]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26586, 39, 69619, 108714, 93922, 34334, 127260, 68982, 78813, 301585, 63097, 270378, 10401,
    220097, 310418, 69753, 10139, 68243, 61607, 34568, 34421, 266459, 161381, 79098, 94351, 480,
    108721, 272239, 106967, 38853, 208505, 260669, 10357, 26826, 283, 136277, 243482, 150272,
    49336, 94980, 229294, 250109, 150372, 266400, 70071, 28513, 319341, 115568, 205457, 287357,
    125596, 104395, 272142, 128563, 45865, 48837, 317566, 109357, 161228, 290019, 70404, 299958,
    28021, 37998, 39238, 266581, 322455, 107849, 10420, 37819, 94605, 37935, 70317, 403186, 61750,
    267651, 49856, 70530, 49609, 205689, 188168, 70884, 101539, 27944, 35244, 107957, 300282,
    28677, 36014, 70558, 28402, 70611, 142805, 104553, 107125, 52933, 1103, 53986, 196082, 95138,
    1782, 115826, 199780, 266876, 211666, 111892, 29562, 206446, 50463, 268185, 158737, 357817,
    50188, 159516, 139198, 85505, 84205, 95258, 1638, 112561, 61809, 11260, 12164, 272171, 39650,
    28719, 28436, 304140, 180514, 193963, 61854, 254921, 340034, 177019, 223537, 126983, 235531,
    221477, 37945, 116239, 101327, 243716, 301811, 209548, 96568, 175895, 371565, 348664, 242942,
    147402, 206586, 158673, 81564, 268591, 14362, 389398, 123380, 111916, 267871, 115100, 187793,
    346752, 381020, 237137, 31390, 181485, 126016, 261643, 325053, 317468, 267129, 167538, 252898,
    98116, 65661, 197726, 181117, 29218, 3598, 85458, 244185, 201481, 31915, 84233, 383034,
    223488, 39843, 28238, 35971, 163825, 266478, 293882, 49981, 1315, 28578, 39881, 199739,
    266604, 150941, 205906, 3805, 35476, 46743, 142203, 14735, 208862, 2511, 261125, 300396,
    151426, 158475, 389756, 277926, 327253, 84381, 383288, 28901, 221168, 71953, 159142, 168550,
    217684, 50159, 80877, 136592, 108983, 130577, 152233, 46437, 124697, 179462, 280808, 261923,
    96730, 152280, 96738, 131743, 117591, 96781, 85661, 72402, 130765, 54623, 74518, 188508,
    30023, 282201, 117006, 117801, 151751, 15438, 74559, 367389, 335619, 43254, 371598, 31448,
    181051, 344139, 166378, 3367, 55946, 55958, 387363, 152796, 309183, 110342, 261484, 200705,
    38068, 50391, 295008, 153602, 365543, 149456, 402402, 327431, 311209, 408474, 426032, 182158,
    105954, 206886, 413454, 287528, 262797, 206935, 396820, 426054, 65873, 6430, 171781, 368439,
    416363, 191209, 191324, 148834, 62622, 219090, 296092, 6828, 134010, 399750, 426078, 47374,
    51287, 172251, 396915, 318121, 296249, 365117, 191614, 75271, 7291, 278382, 75493, 172600,
    249832, 365927, 251961, 367772, 159908, 120092, 219332, 335026, 231769, 173331, 89627, 324106,
    409279, 24640, 77625, 51868, 246557, 240206, 249331, 351362, 378258, 121925, 92015, 390163,
    25330, 185276, 424549, 204631, 126816, 157097, 321637, 298396, 108681, 363682, 205149, 350246,
    363755]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [37518, 102993, 34351, 9962, 26684, 78784, 266336, 299006, 279242, 68213, 768, 150327, 64036,
    160676, 308868, 248593, 180332, 64536, 69795, 285985, 79162, 357733, 142189, 70800, 112530,
    114902, 250230, 320629, 260681, 282294, 377, 136307, 112282, 11152, 163821, 70821, 11493,
    115766, 43758, 199762, 42741, 189279, 70471, 111353, 103338, 39967, 30637, 43849, 266355,
    28043, 1121, 310445, 11031, 163894, 63301, 11435, 158298, 200837, 208879, 222772, 327187,
    104850, 168888, 400634, 302532, 375276, 273027, 170290, 212317, 72531, 255854, 344254, 179613,
    233679, 171113, 357855, 200673, 16330, 323067, 202124, 19379, 381344, 274847, 420658, 371663,
    378323, 58223, 410848, 32964, 88901, 188858, 390669, 387105, 333688]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [37518, 48114, 26603, 34351, 26702, 10005, 78781, 48221, 85, 299006, 49274, 112113, 128514,
    284606, 64036, 111303, 79166, 282294, 63136, 160676, 308868, 260681, 52611, 287327, 369109,
    114902, 320629, 49286, 157828, 136307, 163894, 48918, 125789, 199762, 70471, 103338, 268504,
    149158, 233679, 136915, 43849, 266355, 80583, 139345, 115860, 1121, 163821, 70800, 11031,
    67005, 63301, 11435, 103320, 200837, 294126, 200884, 71117, 327187, 12894, 344106, 108947,
    142970, 290171, 180835, 36466, 273027, 130860, 73787, 368304, 415018, 255854, 344254, 72670,
    223062, 5161, 16330, 352057, 74598, 420240, 426080, 202841, 21688, 275816, 361941, 390669,
    333688]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [48114, 102993, 34351, 9962, 26684, 78784, 78781, 279242, 64528, 205443, 111317, 160676, 52611,
    150327, 79754, 308868, 248593, 180332, 44579, 79166, 104340, 142189, 357733, 70800, 112530,
    61626, 114902, 1931, 250230, 302532, 266355, 260680, 282294, 111565, 157828, 287327, 136307,
    163821, 124577, 28096, 293968, 34989, 103338, 208879, 168888, 54580, 209619, 43849, 27212,
    1413, 70821, 310445, 67005, 158298, 103320, 205855, 851, 11311, 111353, 200837, 2436, 222772,
    35327, 104850, 13257, 211909, 162138, 143819, 36466, 273027, 50668, 84533, 212317, 144047,
    139486, 190401, 132020, 370712, 200505, 369561, 179613, 200673, 248075, 323067, 202124, 19377,
    420658, 410848, 283552, 32964, 183837, 275816, 59217, 390661, 409748, 373884, 326422]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [48114, 102993, 9962, 26702, 26684, 78784, 78781, 10005, 85, 205420, 94198, 112127, 128524,
    103054, 79166, 52611, 79188, 346699, 111565, 107813, 150327, 142189, 158923, 104572, 63136,
    287327, 95527, 114902, 111353, 1931, 27212, 248593, 136307, 286885, 163894, 103338, 108947,
    209619, 139486, 73793, 368304, 137645, 3656, 43849, 157828, 28043, 80583, 115866, 1413,
    193502, 29278, 70821, 28096, 108876, 67005, 63301, 158298, 103320, 70655, 34989, 112032,
    65293, 35327, 35390, 36466, 273027, 278135, 212317, 144047, 273180, 344254, 288124, 109036,
    249600, 326506, 262841, 19379, 422001, 331484, 341615, 420240, 75425, 58479, 202843, 275816,
    361941, 59225, 232652, 64319, 333688, 326422]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26586, 26603, 69619, 48114, 26702, 10005, 78781, 85, 127260, 160676, 103054, 260669, 205420,
    220087, 10401, 94198, 94310, 43781, 49274, 34568, 61607, 112113, 79098, 312788, 299006,
    108721, 63136, 480, 79166, 49286, 157828, 128563, 43849, 78980, 243482, 42760, 142032, 34949,
    111305, 128514, 38929, 115568, 333727, 293807, 287357, 37998, 287327, 163894, 199538, 28021,
    272142, 37819, 61750, 1099, 35244, 70550, 11512, 158923, 199669, 10420, 39238, 45865, 286842,
    27852, 270746, 150745, 193500, 48918, 46003, 361591, 409793, 10357, 322201, 290019, 28677,
    125779, 12178, 43902, 67005, 11260, 150608, 70317, 271481, 226737, 340034, 108947, 371565,
    149158, 242942, 104429, 80583, 139345, 1121, 95148, 108876, 112561, 63301, 28567, 272171,
    1220, 1335, 127061, 197562, 52933, 194047, 206446, 300615, 142970, 17088, 291709, 83991,
    131338, 327353, 85458, 3656, 357496, 233645, 270044, 35971, 1155, 109659, 254921, 209444,
    200884, 3850, 101280, 200091, 12845, 200977, 327187, 116239, 344106, 206423, 68632, 84381,
    243716, 158334, 136468, 241133, 236629, 304073, 158673, 212237, 212246, 36466, 159236, 163188,
    72402, 273084, 237137, 126016, 273180, 218395, 301996, 17358, 109910, 102240, 290841, 325060,
    144355, 54696, 206089, 117224, 54719, 63800, 131364, 139194, 312942, 84233, 295008, 5280,
    115860, 293882, 39646, 49981, 28719, 161367, 12624, 2423, 35476, 54191, 65293, 180545, 272602,
    221477, 81918, 285695, 163851, 205747, 139417, 147402, 206586, 136592, 108983, 81564, 164253,
    180835, 143158, 152280, 14420, 290881, 111916, 281667, 278135, 85661, 212482, 130860, 50956,
    357819, 50188, 117801, 46490, 74559, 368304, 43254, 158789, 229753, 3367, 288124, 109036,
    233679, 137511, 4914, 261752, 153464, 322379, 217914, 123450, 143639, 17557, 220864, 152114,
    124807, 113649, 212934, 302697, 191085, 230575, 267390, 227065, 416853, 305699, 227103,
    322090, 207029, 327676, 352396, 20012, 148268, 336025, 406711, 365772, 182628, 392078, 207168,
    219090, 172012, 87632, 195604, 331484, 421101, 399758, 423688, 417858, 426078, 187847, 420240,
    365113, 361690, 399802, 7352, 345056, 415825, 365939, 306407, 41722, 380261, 426103, 332660,
    379978, 356032, 202991, 306535, 126717, 360719, 7945, 376624, 219332, 361941, 317192, 225111,
    332813, 409279, 375113, 257791, 399359, 351362, 92015, 232701, 246791, 403140, 411750, 289803,
    204631, 378647, 392557, 233119, 319057, 108681, 390465, 426117, 267817, 242765, 217213,
    210593, 350246, 139266, 234949, 377249, 333688, 337149, 208075, 413863]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 48221, 43579, 37518, 34509, 93922, 94351, 208505, 64036, 63097, 94224, 34421, 266400,
    266355, 282294, 107767, 161228, 106967, 104553, 317566, 285661, 320145, 125596, 270378,
    205457, 94980, 136277, 94997, 28402, 260681, 34530, 115527, 136307, 300282, 79951, 200958,
    52611, 150372, 236143, 70884, 103320, 199780, 211627, 193963, 322537, 136670, 37945, 201021,
    159152, 130577, 179095, 73787, 98116, 284606, 220097, 243562, 267651, 35396, 163821, 291517,
    123214, 11031, 95660, 70611, 11435, 142203, 14735, 169878, 201578, 80772, 71117, 300396,
    151426, 12894, 256055, 50159, 206623, 131739, 273027, 165868, 31390, 335619, 294846, 344139,
    382933, 65661, 304906, 162017, 62524, 311693, 223062, 200705, 38068, 383034, 124571, 368439,
    148834, 62622, 296092, 283201, 397463, 172251, 396915, 110696, 426080, 45634, 202841, 21688,
    173341]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 48221, 43579, 93918, 37518, 69658, 34509, 94351, 157798, 64036, 175717, 94224, 266400,
    107767, 27271, 69990, 285661, 34530, 178045, 94997, 199433, 34467, 267945, 157914, 1169,
    28386, 221067, 179095, 260681, 115527, 150372, 272035, 150830, 300282, 79951, 1957, 177964,
    299309, 284606, 220097, 243562, 35396, 291517, 123214, 11031, 169218, 70611, 11435, 34979,
    247869, 188307, 282399, 136670, 71117, 35327, 266726, 163090, 12894, 317645, 96526, 159152,
    273027, 83246, 144015, 322784, 117006, 241363, 15439, 73787, 294846, 166055, 327079, 240850,
    148834, 182714, 283201, 397463, 172251, 110696, 45634, 258808, 67852, 202841, 44471, 59225,
    173341, 307887, 24709, 329191, 220002]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48221, 69658, 26684, 37518, 34334, 63179, 94351, 208509, 34421, 69990, 107813, 266400, 104572,
    205457, 320145, 34845, 320052, 317566, 205566, 248802, 42936, 161228, 125596, 48837, 69753,
    52611, 34530, 247942, 346699, 248593, 70071, 178045, 161510, 142805, 158298, 104553, 107125,
    211077, 29562, 196161, 220097, 150372, 39192, 28043, 272035, 27944, 196082, 150830, 300282,
    70611, 61809, 169878, 151426, 37945, 140151, 242293, 348664, 50159, 73787, 84056, 383034,
    327079, 115921, 163825, 129985, 95258, 95020, 103320, 199780, 28436, 70655, 34989, 142203,
    14735, 193963, 61854, 104650, 80772, 286934, 116693, 35327, 327253, 201021, 280449, 71953,
    82411, 96568, 217684, 130577, 273349, 72347, 180908, 82553, 97763, 54623, 288314, 209619,
    322784, 31390, 31448, 209306, 139137, 84041, 299996, 14646, 325250, 62524, 244185, 201481,
    84205, 426032, 241502, 57352, 300012, 172251, 318121, 330043, 119069, 45634, 75425, 278382,
    202843, 21688, 22050, 196996, 89283, 59225, 8156, 378258, 64319, 265642]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [69662, 37510, 93918, 26684, 27271, 63179, 208505, 34421, 34942, 69990, 175717, 64036, 284606,
    266400, 34845, 104572, 281561, 94997, 317566, 285661, 199433, 107813, 346699, 53921, 248802,
    34530, 267945, 178045, 236143, 28386, 127412, 37714, 205566, 52611, 27792, 161510, 11435,
    11331, 168593, 137645, 150372, 64076, 272035, 169218, 70724, 158298, 103320, 28436, 38184,
    163090, 151426, 44159, 126072, 286223, 242293, 136783, 179095, 73787, 226526, 327079, 38109,
    163825, 129985, 95020, 158404, 49725, 70655, 34989, 107298, 14735, 188307, 97383, 71117,
    35327, 71163, 193666, 348506, 81873, 209070, 12894, 71953, 140151, 294081, 253536, 286682,
    101966, 180908, 288314, 209619, 322784, 15438, 175963, 53137, 166055, 181567, 14646, 325250,
    132742, 62060, 132922, 262549, 426032, 236057, 425696, 320892, 274599, 330926, 20096, 138122,
    182714, 224239, 397463, 191401, 172251, 75425, 318310, 202841, 426132, 409020, 59225, 336964,
    64319, 308295, 239329]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [26586, 37510, 160676, 78781, 34509, 284606, 43849, 100770, 94310, 205412, 208488, 10071,
    124438, 27271, 115404, 64648, 208662, 26836, 175717, 27003, 199433, 26826, 34745, 205429,
    38791, 334, 299006, 79090, 27168, 272142, 94198, 108721, 37637, 78980, 10311, 69862, 448,
    61605, 10420, 112113, 34942, 37819, 293807, 267945, 303805, 128514, 45867, 186642, 100924,
    338050, 205478, 27882, 46095, 189105, 281561, 53565, 311417, 314918, 258416, 199465, 217618,
    289948, 52732, 158065, 35268, 222562, 221067, 285661, 196009, 107056, 193500, 1299, 95148,
    317548, 267635, 229036, 199538, 150525, 236088, 100997, 44036, 361591, 37714, 317571, 104396,
    266568, 11767, 319323, 11458, 61750, 12178, 129981, 260874, 43682, 1638, 70851, 49949, 1718,
    11591, 287245, 123214, 28386, 115833, 359965, 49872, 49578, 101539, 150745, 1335, 43902,
    35421, 66982, 125779, 150608, 35396, 139345, 193456, 48918, 199762, 11512, 158370, 35086,
    321874, 95198, 70954, 291517, 1155, 286842, 169218, 293890, 195351, 67005, 112561, 1220,
    272429, 70724, 261040, 158404, 142117, 228323, 226737, 282399, 136670, 205733, 12785, 124651,
    344234, 74310, 43984, 189735, 198672, 201081, 67179, 159122, 241320, 319440, 14119, 28737,
    351031, 3769, 250140, 109631, 208214, 188307, 256036, 61849, 243625, 271550, 112959, 180545,
    12765, 3850, 320461, 80774, 29494, 200091, 312062, 282493, 243709, 36222, 111369, 104822,
    223541, 185793, 228087, 304675, 12894, 346720, 178097, 404019, 186676, 198541, 2945, 195858,
    236583, 54448, 168514, 292373, 81410, 54473, 304019, 381001, 151497, 351903, 72016, 220810,
    148998, 205747, 96636, 108983, 161566, 164253, 211918, 170215, 228235, 162109, 95965, 239666,
    143853, 179095, 4365, 291035, 159369, 48663, 126330, 109910, 38468, 31703, 211051, 302667,
    123450, 181608, 55511, 3656, 124807, 223524, 30750, 193917, 211571, 126966, 253901, 12624,
    136529, 222759, 209452, 71117, 266726, 163090, 81918, 81265, 250242, 68632, 236104, 317645,
    101174, 266964, 272766, 71829, 53006, 2248, 189163, 13102, 151202, 161914, 5331, 16409,
    340883, 255741, 74333, 300615, 13192, 29771, 294081, 254929, 261401, 286223, 149158, 36338,
    63744, 72109, 244013, 139417, 242317, 326523, 161943, 201725, 244019, 206599, 158347, 239855,
    143158, 303242, 189357, 84438, 280473, 46894, 229877, 136783, 110110, 151620, 143862, 292492,
    127862, 159236, 190359, 84554, 137192, 109859, 175937, 41056, 5444, 153305, 4371, 340086,
    407636, 248973, 152516, 137368, 147500, 126243, 73787, 161982, 113264, 266789, 83655, 4760,
    55236, 196234, 309134, 143460, 132135, 250529, 131103, 166055, 152773, 370723, 315045, 360538,
    330374, 325800, 343442, 17358, 117165, 247143, 164403, 351017, 54696, 132529, 294675, 123861,
    381659, 299597, 404904, 113489, 116570, 163268, 18118, 105184, 270966, 363941, 102331, 181182,
    144488, 299309, 262235, 144527, 82794, 132770, 312942, 62060, 117941, 5168, 30667, 330389,
    247225, 167633, 97295, 107298, 195360, 81021, 149151, 114974, 114987, 211762, 116212, 177313,
    209070, 341059, 299221, 96526, 29811, 96585, 317604, 160851, 268591, 180835, 158719, 73183,
    40774, 14420, 233895, 389146, 83180, 284768, 65183, 15267, 50956, 127113, 132077, 294846,
    4545, 49198, 105059, 55192, 15558, 84987, 149276, 284889, 96934, 85759, 67528, 41163, 83695,
    177969, 218395, 193817, 259760, 98106, 144204, 304547, 236914, 98189, 229815, 138827, 36712,
    261752, 144271, 55271, 55293, 198759, 333774, 278045, 170528, 175855, 240776, 312224, 405722,
    178218, 228289, 47084]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [41237, 244142, 164766, 226710, 206096, 54705, 16140, 110342, 85458, 201469, 43305, 132742,
    85523, 72730, 16280, 348753, 188244, 71625, 292505, 272906, 170305, 212482, 228369, 30023,
    54654, 270411, 368318, 49003, 241389, 15501, 30167, 161009, 178157, 98254, 15923, 322379,
    262216, 132619, 149376, 290265, 317856, 408433, 410801, 327389, 273772, 48695, 221528, 132833,
    408054, 41377, 295165, 141121, 181918, 295233, 380133, 352072, 348868, 419841, 132961, 221555,
    302697, 351138, 98565, 415811, 425508, 398703, 423521, 368636, 305315, 376161, 105976, 288568,
    5948, 105989, 313303, 395691, 341520, 305372, 383625, 188634, 378962, 113935, 201838, 389120,
    262793, 6098, 317908, 213401, 426150, 399687, 309459, 191075, 150182, 310665, 57045, 202021,
    408765, 269008, 348968, 317981, 218902, 195559, 6566, 202198, 394511, 269047, 213724, 369756,
    400335, 202275, 148238, 400202, 305699, 409489, 223984, 352341, 288815, 218975, 32288, 320892,
    394585, 357553, 87315, 260323, 354762, 32327, 241551, 376376, 227917, 138122, 271057, 98830,
    365782, 182628, 210819, 67714, 251453, 263400, 245058, 263411, 182714, 296109, 397463, 230816,
    87664, 331484, 87695, 399758, 274751, 383843, 150016, 194735, 207306, 417858, 387705, 153695,
    245160, 362760, 341626, 318089, 365101, 396915, 172258, 415398, 365113, 405070, 179136,
    269113, 414147, 228556, 224605, 376526, 248634, 231160, 154276, 269152, 278355, 355046,
    187562, 67782, 167840, 7352, 424595, 32806, 7488, 410768, 338680, 75571, 154387, 426175,
    191995, 231336, 325396, 321543, 313779, 426176, 381071, 362989, 21582, 393126, 336179, 418859,
    202841, 7747, 334389, 365340, 51421, 278428, 245562, 328069, 418579, 172884, 202967, 202991,
    306535, 321725, 328132, 99058, 326937, 361735, 264033, 177711, 257073, 422913, 202994, 207463,
    119886, 343538, 22136, 58935, 409020, 231705, 89162, 165174, 323973, 264163, 99212, 231713,
    421148, 126751, 214841, 33193, 399821, 306653, 296851, 356749, 89360, 424668, 214974, 287341,
    155030, 361943, 317192, 59238, 155103, 348241, 8322, 120263, 59335, 339072, 89732, 22736,
    247907, 215203, 41869, 397832, 275957, 318488, 375334, 22774, 339148, 375899, 155278, 365006,
    242234, 339157, 321006, 365376, 426206, 306986, 179029, 342165, 386542, 397164, 414853, 23365,
    382258, 76808, 203431, 370032, 232011, 155842, 76922, 358721, 189007, 336575, 420568, 412269,
    41962, 215687, 69164, 23595, 381135, 162720, 195049, 168121, 368984, 276353, 111021, 195091,
    289563, 307332, 33523, 297311, 176978, 385406, 23722, 426217, 388050, 392658, 210371, 426235,
    264761, 350625, 90979, 410472, 106633, 373870, 345586, 328973, 60269, 204066, 276621, 165433,
    322290, 33683, 297555, 193120, 193164, 307568, 333204, 193239, 398538, 107723, 77109, 310854,
    424473, 47781, 248146, 297677, 417441, 349834, 204269, 403628, 45049, 184904, 336801, 372083,
    339596, 366476, 222338, 257707, 60628, 100008, 329119, 353399, 410547, 91595, 358900, 349902,
    24512, 395476, 204398, 43468, 379984, 91713, 324543, 424622, 24709, 139714, 126772, 357317,
    289716, 356487, 302431, 249331, 286574, 238577, 353416, 351362, 366553, 279994, 228824,
    297963, 426254, 77871, 354291, 252425, 25306, 185184, 280698, 33843, 25349, 371830, 52161,
    314583, 25430, 269472, 336964, 134916, 246800, 401774, 426256, 122318, 375207, 252468, 411750,
    405380, 345868, 398603, 271961, 308563, 359530, 343006, 370549, 93189, 354612, 334405, 377197,
    61216, 37408, 343035, 122566, 217175, 207915, 266039, 139799, 204861, 359259, 227683, 243107,
    211385, 138612, 308698, 426279, 149871, 61390, 150225, 351741, 314787]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1,
  0) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [68186, 399554, 337116, 100502, 363783, 236014, 363820, 277748, 48085, 350825, 353754, 147060,
    205345, 426296, 308836, 241953]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1,
  0) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [111274, 26601, 69619, 63067, 9986, 43579, 69662, 37521, 85, 107767, 48221, 78932, 43601,
    266336, 94143, 68977, 64036, 94224, 94190, 94408, 260681, 161797, 26955, 123082, 100758,
    157798, 94016, 34530, 10357, 199446, 319, 106985, 282294, 44566, 94470, 123054, 27195, 139328,
    43719, 43628, 42760, 34467, 285985, 94038, 103054, 114842, 315972, 10471, 277817, 79174,
    34616, 303824, 49307, 312788, 79285, 115527, 70111, 139862, 28289, 128547, 63136, 100847,
    45893, 27517, 333725, 161274, 243562, 39050, 43960, 269881, 94935, 205530, 44646, 189455,
    266400, 49251, 208682, 270044, 48846, 111341, 49401, 179933, 1702, 353843, 125673, 360375,
    28021, 48867, 169237, 124499, 34949, 42735, 163894, 71076, 109437, 101234, 64729, 94997,
    150830, 54070, 79951, 1833, 226556, 303710, 12071, 28417, 361611, 205718, 379812, 300581,
    84381, 158527, 250156, 236184, 221373, 229503, 304103, 17833, 70577, 28048, 269623, 104542,
    1282, 129934, 53986, 1402, 52865, 199751, 53796, 108876, 112548, 189549, 123261, 161534,
    79653, 299013, 44755, 11435, 49648, 286168, 193934, 2378, 200837, 143021, 239606, 142203,
    247869, 28764, 101664, 127061, 200884, 169878, 143051, 81795, 280980, 299355, 258462, 187062,
    206349, 353858, 81223, 250230, 116239, 206446, 177964, 300093, 82420, 39770, 96614, 81564,
    250326, 43120, 282518, 112733, 151637, 83246, 167445, 151737, 127121, 201356, 15668, 178356,
    35772, 97091, 131364, 131410, 385433, 132729, 28064, 266853, 35925, 1474, 80583, 233645,
    209411, 1169, 28217, 1121, 53880, 64891, 107968, 95660, 68531, 70996, 11260, 36036, 205857,
    11075, 42978, 96167, 44831, 290804, 111394, 292425, 54109, 96231, 2511, 42881, 103613, 255530,
    250290, 109547, 142970, 400634, 81483, 158673, 221191, 130582, 372227, 103764, 357165, 212206,
    128888, 220519, 223352, 131689, 84468, 95974, 31197, 325788, 129193, 299266, 163458, 233758,
    130860, 144015, 294787, 180672, 15439, 65609, 369356, 18030, 304860, 250520, 198749, 317468,
    288363, 300660, 206057, 132155, 294851, 301983, 65643, 63452, 304906, 47035, 31590, 17242,
    229839, 85174, 181151, 322648, 368900, 381380, 56131, 261804, 137549, 294714, 226961, 228430,
    229617, 294969, 16147, 85414, 30474, 131379, 149089, 220864, 141087, 16328, 259627, 206835,
    41331, 305073, 85922, 113649, 389568, 181925, 391552, 390751, 295307, 18426, 372553, 369694,
    327575, 198923, 230575, 351169, 137986, 102460, 182507, 274496, 331388, 292645, 126535,
    244991, 213751, 406710, 388347, 194582, 240850, 148333, 207168, 41549, 87725, 383135, 230929,
    296278, 416040, 408896, 172507, 313694, 408125, 401283, 7394, 367730, 346379, 362996, 423274,
    58681, 425918, 248462, 264072, 186133, 271873, 386788, 311001, 377942, 264251, 379161, 214958,
    328320, 279486, 409324, 156820, 345803, 366629, 378647, 359553, 228946, 355147, 284523]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [48101, 39, 93918, 34410, 94223, 100695, 26802, 94980, 27573, 107841, 375413, 157769, 35293,
    139297, 94512, 242278, 93922, 169403, 239, 220097, 1150, 61780, 95638, 802, 200004, 81699,
    177078, 95606, 294010, 39522, 46126, 163821, 150774, 129948, 11031, 80389, 12166, 272171,
    140218, 180418, 294052, 229390, 286934, 54537, 13346, 218242, 393646, 143891, 291650, 159254,
    196181, 273621, 98345, 294995, 315574, 74104, 31947, 421297, 269355, 146639, 26404]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48101, 41, 93918, 26685, 69990, 94223, 69637, 26702, 34340, 100695, 128504, 35293, 220087,
    169403, 44556, 139297, 242278, 93922, 37539, 303058, 64662, 1150, 802, 80059, 177078, 95606,
    239, 267656, 80542, 28322, 39522, 163821, 150774, 12324, 71089, 61780, 11031, 80389, 150977,
    1215, 74276, 127412, 54537, 229661, 117520, 190074, 159254, 4348, 125911, 113367, 273621,
    294995, 46226, 315574, 74104, 31947, 212846, 20207, 391984, 400288, 239478, 354931]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [48101, 41, 93918, 34410, 69990, 26702, 100695, 27325, 49274, 375413, 157769, 49286, 35293,
    242278, 220087, 93922, 115576, 125774, 220097, 239, 377862, 200004, 50116, 177078, 272035,
    163821, 150774, 129948, 11031, 80389, 28567, 127412, 140218, 294052, 81699, 229390, 243658,
    229661, 13346, 117520, 143891, 72402, 65209, 125911, 273621, 98345, 294995, 46230, 31947,
    407078, 269355, 320387, 146639, 142717]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [48101, 41, 93918, 52581, 103, 94223, 69990, 26702, 49274, 375419, 157769, 27150, 128504, 49286,
    115576, 242278, 37539, 220087, 303058, 377862, 271405, 351079, 177078, 160781, 272035, 64160,
    80542, 28322, 39522, 35985, 1150, 125774, 150977, 1215, 74276, 127412, 140199, 351574, 243658,
    169786, 158695, 360469, 117520, 4348, 158840, 85861, 46230, 74104, 97277, 172166, 426312,
    354931, 142717]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [111272, 48101, 41, 26601, 93918, 63067, 9990, 26685, 43579, 48221, 69662, 26702, 103, 94223,
    157798, 37539, 94016, 260681, 85, 27325, 69637, 94324, 48805, 128504, 266336, 52581, 123054,
    94190, 114842, 37521, 340521, 43628, 94224, 69990, 44566, 268030, 27150, 42760, 43719, 28289,
    375419, 34530, 315972, 195263, 319, 44646, 111341, 34616, 94625, 64036, 161274, 124499, 79285,
    136308, 28021, 267993, 79174, 48867, 103488, 64662, 94997, 64160, 269623, 129934, 189549,
    1833, 303710, 1702, 12071, 280362, 127412, 303058, 142203, 379812, 208263, 29856, 250326,
    229503, 220519, 131410, 5263, 70577, 266853, 80542, 104542, 28322, 1169, 53880, 35985, 1150,
    125774, 196129, 35133, 123261, 68531, 150977, 95277, 1782, 79653, 299013, 1469, 74276, 36036,
    28278, 111867, 11075, 140199, 351574, 96227, 299171, 12669, 112633, 169878, 143051, 12768,
    109547, 170188, 300093, 62299, 82420, 103705, 181290, 160932, 221191, 17833, 131689, 360469,
    176096, 151637, 123722, 322615, 118020, 4348, 294787, 127121, 190204, 229617, 16147, 51193,
    98363, 46226, 220878, 50377, 16328, 66626, 305073, 212899, 171378, 283149, 393882, 20207,
    194582, 197901, 313455, 41549, 305938, 279486, 401696, 391984, 265311, 400288, 174883, 240571,
    52137, 138349]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93965, 103054, 34340, 94143, 43601, 26955, 282294, 242278, 93922, 285985, 100758, 44556,
    139964, 385433, 220087, 169403, 94010, 64153, 35925, 199751, 211646, 54529, 81483, 282518,
    50697, 233758, 369356, 41265, 273621, 74104, 421497, 162832]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93965, 70216, 94010, 94085, 282294, 44556, 163042, 43601, 10547, 34340, 94143, 34671, 139964,
    242278, 17803, 94430, 169403, 64153, 70070, 70811, 49623, 802, 64989, 2511, 211646, 54529,
    229369, 140687, 97763, 72383, 74104, 421497, 204698]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [103054, 157769, 94143, 340026, 43601, 63179, 94085, 115527, 242278, 220087, 285985, 100758,
    243562, 94430, 44556, 163042, 64153, 79242, 103360, 35925, 39522, 70811, 163894, 80013,
    101234, 351079, 218242, 140687, 97763, 74104, 409324]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [93965, 70216, 94008, 94085, 44556, 163042, 10547, 34340, 34671, 103360, 70404, 94430, 108744,
    64153, 35925, 70811, 49623, 101234, 351079, 12365, 64989, 211646, 317659, 74348, 140687,
    97763, 72383, 74104, 351971, 57821, 421497, 204692, 302885]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111272, 26603, 93918, 52536, 69619, 63067, 9986, 69662, 26702, 157769, 85, 78932, 69990, 64036,
    63179, 114842, 100695, 157798, 100758, 277817, 49274, 94016, 103054, 139328, 106985, 199446,
    79166, 27325, 161797, 10357, 285985, 220087, 94173, 49286, 375419, 42760, 480, 312788, 94470,
    70111, 161274, 115846, 104227, 94038, 63136, 115576, 27517, 64076, 45895, 27792, 128590,
    10839, 178045, 28289, 271405, 34979, 49401, 205530, 272035, 111305, 287327, 94935, 39238,
    160781, 64729, 79174, 68224, 157828, 270044, 101234, 287357, 94997, 169237, 377862, 53880,
    70981, 71076, 49648, 1282, 125774, 48908, 205857, 158527, 261039, 28322, 101213, 233645,
    53986, 129985, 168478, 70996, 272171, 211648, 299355, 2586, 344106, 149017, 218266, 211143,
    5255, 48867, 80583, 1121, 1625, 199751, 46703, 70550, 299013, 44755, 11435, 28567, 12071,
    127412, 351079, 111394, 127061, 147444, 205718, 258462, 187062, 194047, 285695, 300581, 12902,
    177964, 84381, 243658, 158610, 169807, 304073, 253536, 71480, 103464, 360469, 117520, 341107,
    240500, 117854, 152868, 273684, 190284, 226526, 226697, 62486, 228430, 294969, 63800, 14703,
    141087, 259627, 3667, 327079, 97259, 42735, 35925, 28217, 64891, 107968, 53796, 45381, 49725,
    36036, 150636, 28719, 28417, 285724, 193934, 149125, 44831, 290804, 28764, 81047, 54191,
    239770, 101656, 200884, 62202, 200977, 206446, 270005, 44159, 221373, 40745, 208263, 147402,
    158695, 304299, 304103, 304695, 168441, 131689, 84474, 143881, 152293, 143891, 278135, 72402,
    167445, 273084, 170396, 158789, 5558, 385073, 109872, 294851, 291709, 321411, 3452, 15668,
    31590, 319416, 83838, 85172, 132394, 181151, 83871, 368900, 175824, 290044, 325060, 83946,
    279419, 205787, 137549, 220858, 131314, 239925, 244172, 143639, 152951, 131364, 5062, 400641,
    46230, 287257, 84233, 220864, 168684, 97277, 426332, 305073, 348830, 113649, 150150, 268778,
    182507, 331388, 47327, 383701, 87249, 344740, 274572, 207029, 274599, 20096, 242060, 356951,
    283149, 365772, 32416, 191339, 148323, 207168, 349096, 213970, 41549, 224239, 171997, 323358,
    336064, 172166, 383135, 371158, 230912, 20802, 20829, 278291, 166094, 408896, 402448, 202827,
    332660, 359429, 264072, 264251, 379161, 173258, 376648, 59225, 225111, 328320, 156737, 409324,
    24918, 52137, 324667, 219953, 400065, 64319, 216804, 204631, 284412, 277258, 321956, 426342,
    61245, 425969, 242765, 228946, 426354, 138652, 314782, 122824, 422834, 45145, 284497, 284523,
    425006, 208075, 169156, 142717]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [43579, 60, 34410, 260669, 48221, 48114, 10005, 37521, 68977, 94182, 94143, 107767, 260681,
    44566, 94224, 123082, 123054, 43628, 34467, 43719, 139862, 43601, 34530, 28021, 10471, 285670,
    124499, 38929, 34568, 49307, 34616, 333727, 243562, 115527, 266628, 35244, 353843, 361611,
    101222, 315972, 34949, 266400, 209411, 1382, 1402, 28677, 39547, 189549, 180445, 12812, 43120,
    303303, 385433, 129948, 150830, 79951, 95660, 293882, 163894, 53749, 11260, 286168, 247869,
    140218, 299171, 43031, 280905, 1995, 116239, 261342, 12934, 250156, 82420, 142970, 400634,
    371271, 13346, 218242, 152280, 95974, 123716, 163188, 83246, 189774, 294787, 291694, 47035,
    381380, 181568, 261804, 131338, 131379, 132729, 220569, 149091, 218623, 341169, 213751, 20012,
    240850, 306472, 423274, 248462, 386788, 311001, 377942, 219332, 284253, 329191, 146639,
    366629, 378647, 93145, 424761]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 48221, 34530, 43628, 68977, 37521, 340026, 123054, 94143, 100820, 94224, 210751, 260681,
    44566, 43601, 27150, 311016, 34467, 43719, 27195, 10471, 115527, 136308, 243562, 28021,
    106960, 107767, 10186, 128504, 34616, 163042, 303058, 27118, 103360, 80013, 111341, 124499,
    361611, 152050, 147577, 346699, 12112, 158209, 95104, 61780, 189549, 123575, 218242, 190074,
    83246, 284925, 266400, 70577, 267656, 28048, 64160, 268237, 1474, 1382, 42642, 1402, 70811,
    150830, 196129, 123261, 150977, 163894, 53749, 79653, 11260, 13470, 143021, 196491, 299171,
    12669, 379812, 206349, 96305, 250230, 37950, 116239, 12934, 72932, 339650, 109547, 250156,
    82420, 267032, 142968, 400634, 152165, 250326, 43120, 17833, 220519, 117506, 95974, 73316,
    294787, 158737, 201356, 132155, 47035, 152802, 98363, 131379, 132729, 220569, 16328, 249600,
    208332, 137706, 262549, 240850, 315828, 98910, 423274, 51433, 377942, 8030, 120142, 168749,
    33335, 279486, 329148, 91755, 219612, 366629, 378647, 239418, 157562]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [315673, 60, 48114, 260669, 127260, 208505, 34330, 10005, 34410, 94143, 68977, 123082, 94224,
    45170, 34847, 69848, 136308, 34568, 199669, 43601, 106960, 169454, 35244, 38929, 163042,
    333727, 293963, 108744, 346699, 161510, 158298, 63321, 158923, 236174, 27118, 107813, 209411,
    290019, 28677, 163894, 208759, 70317, 101222, 35476, 180445, 211757, 12812, 325032, 187815,
    327353, 315972, 28048, 1382, 42642, 129934, 150774, 39547, 95012, 281642, 80452, 40556,
    161367, 163770, 11198, 2421, 14735, 140218, 40661, 201586, 252823, 12845, 14821, 72915,
    243716, 43120, 218242, 152280, 168593, 95972, 123716, 163188, 85661, 83246, 107523, 291694,
    131151, 181568, 144355, 83991, 201398, 131338, 233820, 137645, 387150, 147873, 386189, 124798,
    220569, 295008, 84296, 357496, 341169, 262549, 213751, 333890, 221697, 315828, 306472, 423623,
    51433, 426132, 340460, 275443, 369883, 407217, 360719, 8030, 284253, 257791, 329191, 77935,
    378647, 426117]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [315673, 34410, 10005, 93929, 34330, 68977, 37521, 48805, 43628, 123082, 100820, 199391, 94224,
    94324, 157850, 340026, 210751, 311016, 27150, 208133, 94430, 49307, 49372, 124465, 293776,
    10471, 136308, 317526, 108744, 128504, 106960, 79346, 163042, 293963, 124499, 26974, 107813,
    169454, 70811, 39650, 267, 37675, 27118, 158298, 63321, 158927, 129777, 11198, 101222, 236174,
    29014, 64160, 158209, 97323, 1402, 163820, 80178, 211757, 112978, 261249, 190074, 187815,
    233936, 152050, 249600, 28048, 12112, 268237, 104542, 1382, 61780, 196129, 35109, 95012,
    293882, 281642, 80452, 303710, 163774, 130275, 308918, 42978, 13470, 2421, 196491, 40661,
    293488, 72915, 243716, 339650, 201161, 244219, 320039, 277960, 143756, 95972, 163188, 97763,
    65209, 166363, 31381, 55885, 107523, 291694, 322814, 248254, 137706, 221697, 315828, 306472,
    51433, 386109, 421696, 311001, 8030, 168749, 332769, 33335, 329148, 257791, 403697, 156862,
    329191, 77935, 359553, 343144]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [111272, 26601, 93918, 52536, 66879, 9986, 69662, 26702, 157769, 48805, 37521, 48221, 26769,
    69990, 157798, 114842, 199391, 268030, 44566, 27150, 128504, 49274, 94224, 100820, 340026,
    52581, 43628, 111514, 37675, 26984, 26974, 27325, 311016, 94324, 106985, 220087, 94173, 68977,
    94104, 49286, 49307, 43715, 11373, 375419, 63136, 293776, 94008, 64076, 161274, 53597, 45893,
    178045, 27792, 267, 115846, 293963, 355265, 70404, 94430, 10186, 115576, 27118, 10471, 48239,
    80013, 111341, 43817, 208699, 106960, 103360, 136308, 53815, 108744, 163042, 94625, 124499,
    271405, 49401, 317526, 316922, 95104, 70811, 303710, 111867, 11198, 101234, 28322, 260893,
    303058, 48867, 160781, 12112, 97323, 270044, 189549, 44755, 208243, 53961, 272035, 28048,
    161418, 261039, 150948, 163820, 61780, 123527, 168478, 36036, 39650, 49648, 28417, 158527,
    261382, 168583, 187815, 211141, 170550, 42735, 268237, 80542, 35925, 158209, 1169, 53986,
    1625, 150830, 125774, 196129, 70981, 299013, 1215, 104613, 208176, 28719, 127412, 143021,
    2421, 196491, 255886, 310210, 299355, 258462, 96305, 123575, 160821, 240961, 82412, 82420,
    312849, 208263, 160932, 221191, 158695, 103464, 233724, 143756, 36426, 357165, 261946, 140687,
    170274, 322615, 97763, 190074, 83246, 178987, 131211, 240500, 29110, 17298, 233936, 273684,
    325060, 83946, 322814, 271666, 137603, 294969, 325815, 382981, 137649, 152050, 5242, 5263,
    249600, 208332, 104429, 64160, 266853, 368555, 104542, 52809, 377862, 38960, 28209, 1402,
    35985, 52895, 35109, 35133, 46703, 150977, 12035, 351079, 42978, 140199, 13470, 81047, 112633,
    64989, 205718, 143051, 284801, 13618, 163969, 151272, 2586, 37950, 253646, 72915, 339650,
    243658, 158610, 142968, 153089, 29832, 152165, 149017, 169807, 304073, 158673, 250326, 71480,
    317659, 74348, 195693, 44225, 360469, 176096, 212216, 95974, 151637, 73316, 233758, 4348,
    167491, 166363, 49837, 126259, 16944, 15439, 5527, 144100, 51049, 196632, 29065, 164322,
    140872, 107523, 261683, 51056, 294851, 3469, 209316, 47035, 393432, 15794, 319416, 201383,
    85174, 132394, 40401, 212628, 381380, 279419, 51158, 164774, 244172, 229617, 63800, 98363,
    131379, 152039, 46230, 220878, 240516, 66626, 290295, 273716, 393387, 305073, 137704, 177882,
    404255, 408529, 20096, 356953, 283149, 372723, 237839, 302749, 315828, 377855, 194736, 214103,
    164817, 387732, 227194, 44949, 379075, 402452, 374957, 393138, 51433, 386109, 359429, 173007,
    203029, 311001, 160165, 329148, 91755, 134187, 156737, 162829, 403697, 139742, 302462, 156862,
    156879, 335463, 285913, 60827, 258062, 62836, 317252, 220002, 388015, 359553, 330984, 25990,
    371860, 280283, 382590, 330763, 406580, 61245, 329467, 228946, 343144, 302885, 363825, 404857,
    422834, 45145, 157562, 412505, 138713]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 48101, 103, 94223, 94016, 37539, 69619, 123054, 63179, 260681, 103054, 34616, 79166, 28289,
    236174, 64036, 195263, 285985, 28021, 147577, 63067, 1121, 53880, 1825, 123261, 53749, 79653,
    12071, 169237, 44831, 109547, 222871, 103705, 200359, 304103, 131689, 294787, 141087, 16328,
    132940, 32109, 393882, 240850, 207168, 395177, 172166, 279486, 409324]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 48101, 103, 93965, 94223, 94016, 37539, 66, 260681, 69637, 123054, 34616, 63067, 94085,
    70216, 26685, 139964, 64036, 53880, 200361, 340677, 64153, 103488, 294010, 129934, 1825,
    123261, 68531, 1782, 12071, 96249, 142872, 243763, 103705, 50116, 189769, 217865, 316714,
    294787, 50329, 337380, 320205, 244447, 132940, 390761, 32109, 395177, 421497, 425006]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [315673, 69619, 34330, 93929, 66, 100695, 157850, 34410, 63179, 94390, 94016, 103054, 124465,
    161797, 79346, 208133, 85, 64036, 205530, 228063, 68224, 35162, 236174, 279243, 104069, 79166,
    480, 287327, 63321, 169237, 52611, 285985, 80515, 95012, 80452, 158927, 105401, 64677, 140026,
    147421, 272171, 285724, 193519, 193934, 211757, 72847, 250230, 136468, 378070, 200359, 167445,
    273084, 132155, 18046, 108850, 31590, 36700, 181708, 181151, 294914, 179415, 15976, 46656,
    274572, 221697, 172166, 121788, 77935, 400038, 253772, 138652]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 103, 66, 93929, 94223, 93957, 69619, 157850, 34410, 48166, 123054, 94085, 150539, 63177,
    79166, 322455, 236174, 26685, 104069, 139964, 68305, 150708, 1663, 357146, 83039, 105401,
    340677, 279243, 52611, 64153, 294010, 11672, 80515, 136935, 290019, 123261, 53749, 158927,
    95520, 280362, 96249, 211757, 35327, 351042, 222871, 130178, 200359, 189769, 316714, 294787,
    367382, 67517, 164350, 18046, 108850, 149091, 320205, 132940, 32109, 426370, 234263, 167742,
    347029, 332683, 183573, 388218, 175053, 400038]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [111272, 63067, 48114, 10005, 127260, 85, 26684, 43849, 208505, 205420, 260669, 26944, 34745,
    69848, 243482, 268010, 235272, 52611, 94198, 283, 64648, 340521, 108721, 79098, 10357, 79166,
    157867, 315972, 27168, 150272, 10458, 69954, 448, 34568, 480, 27212, 142032, 277817, 157828,
    248593, 38929, 39282, 193444, 303883, 53488, 333727, 115568, 79346, 34828, 79188, 69348,
    37819, 45865, 28043, 157915, 266400, 79497, 346699, 208682, 211425, 129782, 129805, 70317,
    269933, 123107, 126944, 39038, 42970, 11538, 114919, 39050, 11311, 45922, 80013, 125673,
    104572, 205566, 199669, 188168, 64721, 28206, 260950, 115921, 11705, 255581, 107863, 378785,
    79754, 10984, 361591, 53775, 28096, 95148, 43944, 161367, 150735, 52852, 129985, 80604,
    158298, 205857, 70327, 289963, 290019, 208759, 28436, 150941, 70655, 249962, 34989, 35244,
    48918, 158923, 271381, 12315, 80542, 150835, 142805, 281642, 150927, 260893, 260874, 151070,
    67005, 104429, 209411, 39843, 1121, 35971, 196129, 293882, 103320, 129967, 11152, 1378, 35086,
    14735, 81031, 180428, 294051, 226751, 188244, 272602, 180447, 211757, 402249, 371565, 81483,
    290171, 115866, 150774, 40556, 1702, 39650, 351031, 80998, 209424, 288048, 2423, 63634,
    271550, 104650, 38184, 1931, 3833, 45322, 2584, 377314, 226763, 383288, 193578, 66463, 151526,
    169780, 208259, 242293, 302532, 81524, 228101, 304073, 143130, 79981, 299126, 39646, 28719,
    46141, 142997, 255649, 12624, 35476, 54099, 81021, 140218, 97383, 101656, 170140, 2487, 40649,
    379823, 211648, 116693, 35327, 235531, 221477, 277926, 354748, 222813, 112662, 44159, 116267,
    43981, 136468, 71953, 13192, 159138, 48976, 152165, 164198, 261280, 158687, 108983, 180639,
    82485, 14984, 116456, 205925, 46772, 282721, 12845, 151426, 81918, 206446, 108001, 248004,
    373557, 140151, 292505, 136592, 130577, 46890, 411222, 178965, 152280, 31197, 44887, 72347,
    101988, 262351, 143909, 329989, 123716, 129193, 84532, 84558, 278135, 83265, 304728, 356846,
    3052, 48629, 118045, 55794, 72418, 4152, 149208, 83445, 16747, 55855, 140755, 278181, 170380,
    322776, 72527, 31278, 407636, 357819, 282201, 50188, 180994, 31390, 14504, 229575, 200505,
    273465, 53137, 15558, 167538, 132220, 331720, 327218, 97005, 17339, 175855, 228289, 144355,
    153464, 102289, 166434, 55412, 83991, 171100, 144402, 85359, 147866, 30422, 294980, 181608,
    85458, 237023, 302568, 330389, 186749, 295008, 124571, 357496, 300396, 158475, 322580, 131625,
    281020, 280808, 96712, 290828, 115054, 180908, 97763, 167445, 212317, 73368, 83388, 279382,
    73472, 97919, 3121, 268356, 162195, 5392, 304794, 292957, 159282, 244057, 116958, 116971,
    209619, 137368, 30023, 151751, 108040, 170890, 15438, 280480, 325053, 118099, 240730, 201327,
    222072, 40378, 177969, 55929, 170495, 152672, 187616, 83697, 98098, 288124, 313033, 190454,
    159518, 131159, 18072, 144300, 126330, 240776, 181568, 131278, 132519, 110312, 304616, 206089,
    220858, 179623, 46656, 14646, 117224, 217914, 317726, 131338, 325250, 16140, 143639, 260104,
    131364, 5050, 82798, 200673, 220569, 123487, 63508, 152076, 190568, 167637, 136796, 111916,
    46926, 83254, 152349, 137213, 300466, 128922, 116517, 222955, 343415, 329650, 50956, 237137,
    170435, 130991, 4574, 4623, 31448, 190204, 105067, 241151, 73857, 38433, 382935, 300660,
    176183, 309032, 190444, 4894, 412515, 218463, 153493, 139198, 51210, 201481, 50376, 85880,
    273707, 262431, 171287, 319557, 426394, 317059, 250837, 244447, 409623, 301637, 300749]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [181921, 212934, 43369, 391552, 190720, 327431, 419218, 132926, 132989, 426032, 357241, 18473,
    118403, 223700, 409470, 258541, 392849, 327550, 329706, 18687, 402715, 145033, 393733, 378918,
    149538, 256166, 341404, 392721, 401000, 248993, 313264, 321761, 425508, 426414, 310938,
    401035, 18966, 133354, 315197, 344414, 262797, 313331, 249043, 374702, 209814, 244735, 424031,
    422568, 413456, 182296, 141241, 145407, 171744, 65873, 19379, 139667, 397810, 274370, 416363,
    357999, 57160, 19597, 295816, 387693, 137986, 244899, 332016, 398309, 118624, 416853, 334494,
    148238, 310961, 87251, 358067, 426420, 209926, 357567, 145960, 228435, 118716, 207064, 263248,
    148268, 118733, 330926, 271777, 213830, 148283, 319735, 305813, 245045, 383762, 133862,
    196288, 407078, 313451, 245058, 191339, 66660, 422001, 296040, 355703, 148323, 207168, 219090,
    296092, 332192, 313501, 313513, 102540, 358147, 191401, 87632, 6803, 6828, 382754, 399750,
    401181, 325673, 6909, 57806, 38630, 361305, 417858, 390214, 426074, 355719, 282164, 20553,
    338293, 36974, 214207, 172251, 296270, 166094, 128021, 415423, 355883, 288943, 253138, 393049,
    6976, 163479, 245252, 422871, 88168, 416072, 316362, 418791, 258747, 291819, 7134, 296493,
    7200, 380535, 219244, 318277, 306309, 263708, 419772, 20965, 7291, 88311, 45634, 199319,
    41676, 44966, 332421, 75425, 167840, 263795, 245411, 424595, 75493, 271812, 407199, 335296,
    108590, 172620, 88581, 32848, 365939, 369319, 263859, 178485, 7557, 7576, 289082, 327961,
    336124, 58479, 234356, 202843, 383393, 423623, 412140, 255237, 214561, 426132, 257004, 319754,
    214635, 404447, 257069, 187440, 178878, 380686, 22050, 281747, 328152, 377364, 336306, 386788,
    380711, 293022, 343199, 89248, 401439, 412051, 33195, 59077, 89283, 408376, 296837, 99230,
    352869, 154964, 129401, 192416, 306763, 231769, 407311, 347239, 59225, 338981, 41845, 387297,
    391828, 366059, 385683, 395395, 391024, 120263, 174731, 24595, 100111, 125396, 349906, 331257,
    232652, 139714, 301275, 232671, 257791, 399359, 342597, 121925, 378043, 219739, 168201, 92001,
    253455, 169342, 253469, 92116, 342719, 384318, 141505, 418513, 247593, 399418, 397685, 297995,
    386943, 403832, 363561, 424517, 405220, 299912, 397351, 249479, 278876, 342771, 232820,
    403912, 386974, 249709, 368213, 360258, 246791, 395654, 242700, 292100, 308215, 258069,
    146639, 64319, 403148, 374612, 204557, 360160, 204576, 175113, 150038, 265642, 162855, 165648,
    246871, 146674, 204692, 277373, 278983, 308404, 290723, 319076, 160460, 356581, 298396,
    366915, 277445, 351467, 387995, 52326, 265920, 426436, 342969, 265983, 25936, 93257, 93278,
    390465, 52447, 394145, 146912, 359263, 135756, 343043, 329467, 277642, 93554, 139266, 246986,
    394198, 234949, 423906, 227956, 100573, 267630, 208075, 308804, 266282, 426449, 205345,
    157678]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26586, 34334, 60, 108714, 9962, 78784, 26702, 34410, 43601, 10084, 44568, 37637, 325, 27003,
    267993, 199446, 161381, 136210, 220099, 157951, 310418, 44579, 161797, 34421, 260680, 123080,
    27325, 139328, 254, 106967, 94190, 34921, 38953, 385410, 139845, 161228, 142165, 260147,
    52736, 114954, 104518, 49334, 69862, 250109, 287357, 109289, 285698, 107125, 100847, 287327,
    104443, 70821, 150830, 158065, 111565, 150372, 28677, 79641, 34972, 10420, 128598, 150327,
    70071, 28567, 351557, 27498, 125596, 108808, 104553, 37935, 115710, 248802, 69753, 286885,
    28350, 142189, 28289, 61626, 80181, 35311, 112032, 70404, 34696, 406956, 317566, 37998, 39365,
    160781, 28366, 123237, 112548, 205689, 101620, 199780, 64005, 150525, 293968, 166963, 101222,
    222734, 169878, 1521, 29278, 206236, 36014, 95258, 70996, 28021, 254921, 40661, 270870, 14821,
    96568, 266759, 38089, 150944, 1765, 129948, 196082, 95020, 70981, 70855, 95527, 169237, 27963,
    210911, 189977, 205906, 46743, 243589, 52933, 54857, 272651, 147402, 158347, 31095, 35390,
    15104, 73793, 337399, 270817, 116570, 64797, 1282, 28513, 195351, 71088, 11058, 266478, 70558,
    272429, 272171, 266604, 260899, 218177, 268480, 63341, 62121, 45423, 28764, 243629, 240481,
    222757, 200901, 205718, 3850, 378296, 163909, 28850, 13817, 84381, 29631, 55602, 28901,
    280449, 162067, 148998, 109735, 13257, 140165, 371271, 217684, 50159, 242942, 72234, 16488,
    311615, 50705, 41047, 66827, 4427, 158755, 4503, 38421, 55911, 153351, 56042, 197505, 229790,
    278045, 152868, 17481, 142434, 299996, 55429, 290056, 261445, 3602, 137645, 124789, 85550,
    223488, 30667, 284787, 249600, 112898, 117347, 27944, 52865, 49981, 44803, 79797, 260211,
    208214, 111394, 109659, 81712, 196496, 261103, 46784, 177019, 326657, 250051, 128773, 13741,
    327253, 117411, 177335, 243716, 271562, 222665, 130040, 29873, 211909, 125831, 201239, 303242,
    97683, 181327, 273349, 124697, 162138, 181353, 113127, 406665, 212246, 36457, 186415, 131743,
    339678, 229906, 29993, 144047, 151721, 377891, 139486, 4465, 304822, 270411, 74559, 197668,
    3273, 43254, 321297, 31464, 166378, 319493, 267100, 252898, 56001, 288228, 102270, 14638,
    178212, 206770, 205787, 424253, 136897, 237225, 117262, 62529, 256018, 248075, 244185, 131435,
    337380, 50391, 194348, 84243, 189949, 128985, 273280, 250767, 311209, 250913, 410931, 182142,
    69482, 271022, 234052, 69111, 6167, 426054, 41502, 368439, 191209, 182431, 110562, 57352,
    227065, 19884, 327676, 20019, 332102, 32375, 406711, 365772, 305855, 333950, 350545, 195604,
    390417, 188778, 172116, 352534, 341615, 371158, 403257, 414147, 248376, 388512, 21197, 110754,
    154352, 154447, 256932, 306472, 202827, 348193, 203029, 22202, 165148, 406759, 214862, 335026,
    183837, 415503, 8228, 235173, 324106, 215085, 284253, 134846, 254257, 60898, 358997, 424549,
    92604, 92621, 409748, 204631, 135295, 356601, 63572, 157285, 363682, 25990, 26016, 326994,
    388154, 414706, 210581, 239331, 326422, 157650, 157725]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 102993, 9986, 45165, 301585, 63097, 260652, 94351, 157769, 42936, 10401, 27035, 124436,
    68224, 168407, 78813, 161274, 199438, 64536, 38853, 205457, 27517, 375419, 64677, 104340,
    94980, 180332, 236088, 205598, 69933, 10295, 148672, 129934, 114902, 108892, 302310, 109357,
    111353, 107849, 94605, 261040, 129903, 11250, 101234, 29562, 101327, 180648, 381020, 321411,
    260633, 85505, 84233, 205443, 311033, 94935, 61750, 28064, 53854, 193502, 49609, 300282,
    107968, 158268, 36027, 39880, 103338, 80988, 170679, 314949, 163097, 187062, 267030, 400637,
    168550, 13346, 201725, 250316, 261923, 117506, 30065, 3367, 304531, 304585, 132770, 335885,
    423112, 206886, 19045, 332177, 396915, 32712, 278382, 154376, 281959, 324751, 265791, 185706]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [102993, 9986, 157769, 260652, 66330, 27237, 260271, 107813, 45788, 64528, 320052, 42936, 27035,
    124436, 10401, 78813, 68224, 63136, 61607, 161274, 11260, 409793, 205598, 205443, 38853,
    27517, 44755, 302310, 375419, 69933, 10295, 128524, 261040, 95052, 199538, 49401, 109357,
    236088, 222016, 129934, 199751, 226556, 29562, 180648, 107849, 205457, 94935, 178045, 107968,
    108876, 158268, 108892, 80988, 314949, 267030, 168550, 205747, 206590, 242317, 201725, 252791,
    368304, 344254, 17358, 227977, 85505, 84233, 61750, 28064, 80583, 70957, 53880, 300282,
    163894, 13437, 170679, 200884, 35491, 327187, 13886, 13346, 38387, 117506, 295045, 56476,
    118131, 140955, 84056, 16059, 208234, 17557, 260633, 132770, 5243, 117334, 409973, 423112,
    195559, 383701, 213751, 423034, 422147, 263236, 263760, 278382, 89071, 272223, 126717, 361941,
    276874, 324751, 265791, 329444, 217213, 389713, 314854]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [102993, 45165, 69734, 66330, 260652, 252727, 169437, 199438, 64146, 27237, 45788, 94105, 64536,
    42936, 27718, 100741, 64076, 205443, 10256, 64677, 26711, 38853, 199514, 36027, 80452, 1219,
    111353, 52572, 69933, 205457, 851, 108892, 267053, 266355, 104340, 286833, 39880, 109357,
    161349, 101234, 29562, 107849, 148672, 28064, 290990, 140017, 300282, 147606, 80988, 314949,
    185902, 163097, 168550, 209576, 381020, 344240, 152861, 227977, 143621, 260633, 144528, 85505,
    53825, 1263, 139345, 193502, 70957, 11998, 150897, 208820, 266646, 189999, 109494, 250217,
    327187, 267030, 205747, 123647, 163414, 81512, 301615, 142295, 250316, 167413, 261923, 117567,
    143835, 14385, 322784, 147500, 30065, 372515, 113367, 295045, 304585, 333774, 144350, 64248,
    123438, 250720, 325305, 186062, 36806, 68781, 233982, 302588, 286996, 159583, 226733, 270996,
    409973, 423114, 206886, 19045, 305669, 106184, 360349, 422147, 221719, 6736, 332177, 44401,
    383307, 278382, 89071, 361344, 328350, 242893, 399455, 265787, 420861, 142641, 382922, 389713,
    185706]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [267834, 37669, 64456, 66330, 27237, 319, 115366, 103054, 169437, 69734, 69658, 10246, 94105,
    45788, 260652, 64536, 42936, 409793, 68224, 199514, 10256, 38853, 69933, 439, 108876, 330910,
    302310, 178045, 64076, 161510, 80452, 49401, 2681, 1425, 79953, 11512, 70476, 170679, 109494,
    163097, 143835, 252791, 140955, 143621, 140525, 311033, 28064, 290990, 139345, 70957, 11998,
    199751, 28558, 266646, 39880, 147606, 13437, 112586, 261082, 314949, 208879, 147356, 282421,
    39710, 250217, 67344, 327187, 299478, 205747, 123647, 163414, 81512, 223639, 38387, 301615,
    201725, 250316, 16450, 167413, 137100, 14385, 221389, 228360, 344123, 288314, 322784, 30065,
    372515, 295045, 288348, 250720, 186062, 36806, 212793, 126455, 236057, 359366, 409973, 335437,
    19045, 397916, 295601, 305669, 360349, 283357, 153753, 323924, 409020, 276874, 242893, 399455,
    386007, 265787, 61151, 135703, 142655, 382922, 217213, 389713]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26586, 34334, 60, 69619, 157769, 26702, 69658, 34410, 115366, 44568, 64456, 124436, 63179,
    161381, 69734, 100695, 27003, 34421, 220087, 69929, 161797, 45788, 125483, 103054, 27325,
    63136, 139328, 107813, 123082, 94190, 272142, 128563, 161228, 10839, 260147, 112127, 68224,
    287357, 375419, 42936, 61607, 27486, 27498, 310151, 28567, 406956, 250109, 205530, 27517,
    128524, 39365, 28677, 61626, 64017, 95052, 53921, 287327, 161274, 272035, 272176, 409793, 439,
    270746, 199538, 11331, 317566, 64076, 79641, 79953, 28289, 49401, 178045, 104443, 28350,
    217622, 123151, 10420, 161510, 270044, 129948, 206232, 39547, 80452, 12826, 348506, 160781,
    28366, 70550, 95020, 70981, 101222, 142203, 147444, 147356, 327182, 3850, 126072, 28901,
    13886, 227813, 242942, 12178, 80583, 150745, 199751, 108876, 112548, 70996, 11504, 272171,
    169237, 197562, 254921, 30807, 282421, 42881, 194047, 84381, 178938, 49773, 229339, 300615,
    233705, 200334, 217684, 205747, 180648, 168593, 118014, 41047, 252791, 140955, 310318, 11998,
    107968, 285724, 200018, 261082, 243629, 205718, 180545, 80772, 340034, 327187, 243716, 209100,
    43054, 178097, 74323, 103682, 101437, 286215, 147402, 223639, 242317, 151592, 304695, 103456,
    73235, 212237, 143835, 96781, 50705, 158755, 368304, 127105, 158789, 218395, 310260, 369545,
    152868, 56476, 14638, 17481, 16059, 38507, 137645, 131435, 84233, 30667, 322826, 189949,
    194364, 199998, 128985, 113561, 74266, 43902, 290990, 38109, 1099, 1765, 28558, 79797, 316109,
    116070, 223148, 109659, 206249, 54191, 261103, 200091, 261133, 200977, 81873, 285695, 12902,
    209540, 371271, 206590, 29873, 164253, 14998, 113127, 282537, 186415, 179480, 221389, 127862,
    163188, 82553, 195325, 72402, 29993, 109859, 288314, 322784, 288216, 270411, 74559, 126016,
    43254, 321297, 31464, 167184, 5541, 372515, 235686, 50237, 294908, 261752, 102270, 181567,
    233956, 317625, 206770, 205787, 196661, 261445, 153525, 244172, 233820, 132742, 302588,
    194348, 116603, 327079, 273280, 290265, 317856, 250767, 348830, 149988, 171396, 410931,
    236057, 393654, 355430, 230330, 407006, 269704, 262776, 18976, 390531, 209768, 409973, 335437,
    256304, 254031, 133455, 367465, 41502, 360218, 227065, 213751, 423034, 327676, 20019, 263236,
    332102, 254090, 20096, 32375, 406711, 365772, 305855, 271089, 44415, 333950, 32480, 195604,
    195619, 302748, 187847, 381937, 341615, 371158, 74790, 408896, 388512, 21197, 306407, 172656,
    306472, 88835, 402305, 379978, 186116, 179268, 114415, 126717, 409020, 367814, 264080, 316447,
    225111, 426473, 22525, 358564, 246519, 156737, 134425, 426485, 253438, 356530, 329892, 335461,
    411746, 204631, 426508, 146732, 321956, 343035, 350807, 210593, 389713, 138652, 350246,
    329533, 389111, 425006, 326422, 411215, 426296, 208101]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [108714, 160676, 9962, 78784, 9986, 79174, 325, 37637, 10401, 78932, 139845, 78781, 10295,
    38955, 114954, 111565, 34696, 287952, 222016, 320145, 29278, 111521, 150525, 104227, 37998,
    34972, 166963, 368303, 330910, 236088, 248802, 222734, 43601, 199446, 128598, 70071, 150830,
    95258, 293968, 69753, 79063, 94935, 150372, 322201, 142165, 196082, 53796, 158270, 44755,
    104553, 80181, 35311, 108892, 28021, 40661, 52933, 73793, 61750, 38089, 233645, 36014, 163894,
    272429, 112032, 28764, 170679, 270870, 163909, 54857, 196161, 267030, 96568, 50159, 56042,
    36806, 125596, 48867, 28064, 1282, 27944, 53880, 112561, 199780, 49981, 266604, 1335, 218177,
    205906, 62121, 355285, 357476, 65293, 187062, 37945, 29593, 327253, 261340, 13817, 280449,
    162067, 13257, 140165, 13346, 38387, 201725, 158347, 35390, 273349, 16488, 46901, 117506,
    101966, 212246, 14420, 85661, 144047, 15356, 139486, 304822, 72602, 4645, 267100, 259760,
    304531, 290841, 325060, 54696, 290056, 186062, 17557, 3602, 244185, 223488, 284787, 3656,
    249600, 147894, 423112, 316042, 262809, 191209, 195559, 57352, 383701, 210036, 390417, 330043,
    414147, 154352, 348193, 317192, 318883, 232701, 216804, 235241, 92604, 377496, 239329]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [160676, 315673, 93929, 9986, 94143, 79174, 43787, 69990, 78932, 299006, 78781, 37669, 45170,
    78980, 10295, 199446, 34942, 260734, 222016, 114846, 282289, 111305, 314918, 287952, 158270,
    27852, 104227, 34696, 94935, 63321, 48837, 37714, 236088, 248802, 43601, 281561, 196092,
    28386, 150525, 368303, 285661, 108744, 79063, 125629, 199229, 267945, 280353, 11194, 317548,
    112032, 27792, 48867, 322201, 112561, 40661, 52933, 226526, 236143, 61750, 28064, 49725,
    272429, 63301, 150608, 1718, 80166, 271481, 30750, 188307, 28764, 163909, 72915, 196161,
    81510, 291664, 304822, 36806, 259627, 1282, 27944, 193500, 63683, 53749, 70855, 199780,
    127412, 28417, 1335, 107298, 170679, 81047, 71141, 71163, 187062, 261342, 163851, 13817,
    201161, 13346, 253536, 109771, 158347, 101966, 14420, 179095, 85661, 167491, 377891, 15356,
    181469, 370719, 175963, 117067, 44900, 267096, 259760, 161009, 304531, 131151, 4914, 144271,
    109910, 178218, 15923, 325060, 54696, 381659, 211051, 17557, 62060, 62072, 190683, 267252,
    423112, 115193, 316042, 244811, 213506, 195559, 383701, 274599, 20087, 138122, 221697, 390417,
    346110, 363031, 289163, 202991, 413243, 361780, 232563, 219626, 216804, 392557, 207878,
    422485, 239329]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [267834, 108714, 78784, 9962, 260652, 310418, 325, 27237, 37637, 10084, 10246, 260680, 64536,
    299006, 254, 37669, 282289, 10256, 38955, 254649, 94105, 34696, 114846, 29278, 150525, 368303,
    139845, 111521, 285661, 281604, 34972, 80469, 293968, 330910, 222734, 104518, 70071, 142165,
    104553, 95027, 70476, 150372, 125596, 1282, 70969, 196092, 36014, 49725, 39869, 210911,
    351557, 28764, 170679, 208879, 40661, 250051, 35491, 163097, 52933, 96568, 140165, 50159,
    81510, 73793, 140525, 69753, 38089, 1519, 195351, 11036, 95258, 53749, 266646, 199780, 205906,
    62121, 45423, 314949, 139074, 139407, 104834, 67371, 327253, 54857, 2681, 13817, 55600,
    253536, 201725, 14296, 158347, 31095, 16488, 46901, 212246, 36457, 228245, 181679, 144047,
    30065, 304822, 267100, 65619, 153351, 178212, 369277, 142434, 288348, 132624, 211033, 290056,
    186062, 36806, 133015, 355449, 417766, 410835, 295601, 57352, 414147, 154352, 348193, 154723,
    426516, 254257, 422485, 61151, 135703, 334189]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267834, 48801, 78784, 160676, 93929, 43787, 293776, 325, 10246, 260680, 299006, 108744, 10256,
    111565, 37669, 69908, 78980, 34696, 282289, 34942, 208139, 114846, 314918, 287952, 28386,
    285661, 10311, 125629, 281561, 34972, 293968, 199229, 94981, 316922, 94709, 235294, 27792,
    281604, 136308, 63321, 11198, 210911, 69753, 125596, 233645, 279575, 49614, 300285, 11036,
    112296, 158404, 49725, 150608, 109430, 170679, 112609, 314949, 208879, 40661, 71116, 67371,
    233619, 244219, 140165, 81510, 280106, 84561, 73832, 140525, 36806, 293938, 38089, 97323,
    70969, 1519, 195351, 46703, 53749, 70855, 199780, 1335, 80166, 205906, 81043, 139074, 71163,
    206323, 104834, 28819, 327253, 72915, 253536, 38397, 152220, 372232, 212455, 101966, 273028,
    179095, 181469, 311641, 44900, 137482, 132255, 320099, 4914, 187815, 178218, 325060, 54696,
    112845, 132624, 51153, 186062, 267252, 415041, 244811, 213506, 19424, 383701, 422148, 274599,
    355054, 154723, 413243, 154840, 207878, 377496, 422485, 217056, 298487, 135703, 239329]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [267834, 108714, 34334, 9962, 60, 78784, 260652, 10084, 169437, 44568, 27237, 325, 37669,
    103054, 69734, 10246, 161381, 103083, 37637, 64536, 310418, 69835, 115391, 69933, 44579,
    45788, 260680, 107093, 66330, 111317, 286003, 312799, 94105, 139328, 34921, 69769, 38953,
    139845, 34754, 10256, 123080, 161228, 10420, 287210, 52736, 104518, 285698, 250109, 27655,
    48187, 46004, 127265, 100749, 439, 27498, 308890, 199345, 61626, 142743, 272176, 222562,
    259240, 42936, 70071, 233562, 64076, 108808, 169505, 80044, 46053, 38853, 577, 125596, 240704,
    34972, 287985, 150525, 330910, 281604, 286885, 1065, 266537, 406956, 285661, 69753, 199514,
    128598, 280334, 147168, 1521, 107965, 44811, 150456, 293968, 271486, 351557, 290990, 142165,
    104443, 29278, 205689, 199780, 53911, 169237, 988, 247690, 1263, 28350, 1519, 196092, 196108,
    142189, 36014, 286833, 95258, 95020, 39880, 70476, 116070, 67344, 243589, 109735, 61708,
    53788, 80570, 161510, 1765, 70821, 52865, 206236, 11058, 11036, 36027, 80452, 39869, 27963,
    210911, 109494, 40661, 3850, 326657, 378296, 163097, 327253, 84381, 55600, 81305, 148998,
    12465, 299478, 147402, 181658, 118012, 72445, 55043, 311033, 38089, 195351, 39403, 123237,
    72794, 272171, 49981, 64932, 79797, 52902, 1219, 112586, 81673, 205906, 376061, 333728,
    299172, 81712, 243629, 222734, 208879, 222757, 139407, 250217, 346539, 151416, 250051, 52933,
    327187, 2681, 13817, 236099, 169205, 140165, 140181, 50159, 163414, 223639, 335588, 14296,
    158347, 311139, 303242, 371608, 167413, 273349, 73239, 16488, 143835, 45515, 311615, 50702,
    50705, 222898, 273067, 250344, 162221, 153257, 337879, 201252, 30065, 3273, 179569, 343442,
    83884, 147830, 293530, 18098, 143621, 369277, 142434, 132624, 140525, 250720, 55429, 117262,
    139345, 1413, 70957, 11998, 129948, 71088, 180332, 70558, 208820, 11512, 266646, 49951, 1799,
    266604, 147606, 13488, 407897, 63341, 45423, 206249, 239762, 314949, 193528, 205718, 39710,
    54857, 162067, 13257, 217684, 205747, 222665, 81512, 301615, 164226, 250316, 211909, 181327,
    124697, 340966, 162138, 181353, 113127, 36457, 14385, 282554, 43151, 221389, 179095, 300448,
    181679, 127318, 43179, 84614, 84653, 212724, 143369, 300342, 85665, 41015, 152504, 144047,
    272943, 4427, 317703, 4465, 16935, 125986, 56400, 74559, 197668, 337623, 321297, 166378,
    250511, 295045, 5590, 267100, 31566, 56001, 288228, 201375, 96979, 294908, 333774, 271570,
    31717, 299996, 288348, 337399, 226961, 237225, 186062, 36806, 250767, 305117, 388309, 391199,
    250913, 290314, 236057, 133015, 355449, 322039, 274023, 56651, 262658, 300813, 252993, 171618,
    18621, 295419, 251022, 426541, 182142, 270996, 398718, 415049, 344373, 69482, 271022, 409973,
    206886, 182192, 115209, 417766, 413781, 397916, 6167, 295601, 6218, 256304, 368439, 269027,
    360327, 344553, 360218, 191254, 305669, 360318, 303339, 57352, 227065, 299612, 32375, 20684,
    283357, 341615, 371158, 224356, 153753, 405070, 414147, 417123, 75172, 338508, 183107, 197984,
    344996, 388512, 379944, 110754, 21233, 154352, 377609, 423275, 396983, 88824, 368749, 348193,
    284253, 375113, 134333, 134471, 330123, 240230, 407935, 403093, 314522, 372386, 254257,
    399455, 315657, 411746, 409748, 204631, 122433, 61074, 386007, 265787, 61151, 419146, 326994,
    135703, 142641, 389713, 334189]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26586, 102993, 45165, 43601, 220099, 267993, 26702, 34410, 136210, 293641, 42615, 114954, 254,
    42636, 205443, 123095, 107849, 106967, 287963, 150327, 34696, 287357, 104340, 160781, 205645,
    52572, 260147, 150372, 112548, 199438, 100847, 64797, 28567, 101620, 80990, 415799, 189977,
    28850, 209576, 41047, 153351, 56042, 152861, 83930, 208234, 266355, 150944, 140017, 63289,
    150830, 260899, 218177, 260211, 392629, 270870, 259735, 13741, 177335, 163850, 272651, 267053,
    96568, 168550, 300629, 97683, 278120, 229906, 164559, 66827, 144053, 343704, 158755, 270411,
    4503, 55911, 102270, 14638, 123827, 426054, 368420, 182431, 47374, 21197, 257763, 242893,
    134846, 25990]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [26586, 45165, 64456, 34410, 26702, 267993, 69658, 115366, 282289, 319, 254, 299006, 10839,
    260899, 34696, 287327, 205530, 38109, 28567, 111521, 255604, 409793, 129671, 100847, 260147,
    287357, 160781, 112548, 79953, 27486, 64797, 150944, 28558, 101620, 64005, 95027, 189977,
    147356, 212237, 66827, 144053, 158755, 153351, 150372, 178045, 320590, 199751, 218177, 260211,
    316109, 123270, 392629, 139074, 282421, 1984, 67371, 280449, 96568, 371271, 123689, 317659,
    137100, 14444, 107420, 344123, 288314, 31319, 270411, 4503, 126016, 31464, 102270, 152868,
    14638, 83930, 140955, 126455, 426550, 410931, 223971, 406711, 306472, 409020, 242893, 318984,
    25990]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9949]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9949]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267834, 108714, 69619, 34330, 60, 93929, 34410, 69658, 260652, 44568, 319, 27237, 325, 103054,
    64536, 63177, 161381, 220087, 69734, 108744, 37669, 69929, 260680, 125483, 114846, 10246,
    45788, 103093, 63167, 293776, 299006, 94105, 129733, 10311, 282289, 100749, 69769, 123080,
    10256, 260734, 94847, 139328, 259240, 42936, 68224, 293194, 10839, 243506, 439, 308890, 80469,
    80036, 255587, 27498, 287327, 205530, 79953, 272176, 198479, 49522, 208139, 112548, 49725,
    61626, 104553, 95035, 169505, 409793, 125596, 52736, 180332, 34972, 988, 235294, 293968,
    351557, 178045, 64076, 53511, 281604, 94709, 1349, 206236, 199780, 285661, 38089, 1425, 1521,
    196092, 49614, 300285, 39869, 39880, 1065, 233597, 340635, 327253, 200334, 316688, 69753,
    97323, 320590, 11998, 11036, 95020, 63321, 11525, 169239, 27963, 139074, 282421, 67344, 1984,
    67371, 71255, 2681, 201644, 229339, 12465, 81512, 253536, 168593, 16525, 107420, 118014,
    278156, 388294, 338151, 72445, 294581, 55043, 152516, 83729, 290990, 38109, 161510, 1413,
    193500, 1519, 195351, 28677, 53749, 80452, 49949, 64932, 79797, 266604, 205906, 112609, 81712,
    243629, 314949, 197562, 193528, 254921, 208879, 40661, 71116, 35491, 55600, 81305, 211719,
    140165, 227809, 371271, 286215, 217684, 205747, 163414, 223639, 123689, 14296, 317659, 31094,
    15065, 96771, 101454, 83307, 143300, 236642, 131857, 236674, 344123, 272943, 31319, 317703,
    377571, 252791, 209233, 73832, 372515, 15676, 187815, 369545, 83884, 142434, 132624, 140525,
    68478, 43902, 1099, 71088, 199751, 1799, 130275, 81673, 351574, 206249, 54191, 209452, 72805,
    271505, 211766, 327187, 285695, 344052, 243716, 74333, 282115, 162067, 301615, 12596, 372232,
    310893, 300629, 72251, 46901, 340989, 137100, 143835, 43151, 221389, 179095, 273067, 147702,
    258516, 250344, 84614, 226667, 137232, 44263, 84653, 96874, 281689, 72484, 236834, 255423,
    152504, 73701, 29993, 288314, 322784, 4465, 56400, 126016, 337623, 151803, 167184, 15516,
    250511, 31566, 107548, 132255, 201375, 96977, 294908, 395580, 85822, 271570, 131286, 317625,
    369277, 288348, 211033, 117204, 186062, 36806, 317856, 149988, 236057, 355430, 355449, 422541,
    274023, 256151, 300813, 18766, 251022, 426541, 182142, 415049, 423984, 390531, 310354, 182192,
    315243, 295601, 6218, 213506, 19424, 344553, 182443, 383701, 422148, 207079, 150015, 401152,
    20083, 20096, 406711, 187701, 368951, 371663, 415394, 405070, 349261, 393116, 379944, 346641,
    110754, 21217, 21233, 313741, 154352, 369843, 296606, 361926, 306472, 396983, 368749, 257110,
    348193, 409020, 173172, 225699, 124275, 134425, 371038, 403858, 390682, 342798, 390325,
    318984, 411746, 259028, 277306, 386009, 265791, 426575, 422485, 61151, 298487, 176776, 208616,
    135703, 142655, 389713, 334189, 333627]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26586, 78784, 9962, 26702, 293742, 64456, 37637, 310418, 38955, 34754, 27325, 250109, 10084,
    10420, 34921, 34696, 317571, 287357, 44811, 406956, 260147, 104518, 150525, 169437, 161228,
    38853, 139845, 160781, 28350, 28289, 163097, 279575, 270044, 70969, 108876, 80166, 49401,
    3850, 243589, 13817, 96568, 50159, 147402, 144053, 31464, 143621, 17481, 55429, 311033, 12178,
    104443, 1765, 299113, 11058, 36014, 79641, 28558, 45423, 392629, 30807, 139407, 250051,
    104834, 84381, 28889, 222665, 65355, 335588, 158347, 16488, 181679, 16935, 125986, 74559,
    43254, 321297, 267100, 218399, 209306, 152868, 178212, 140955, 31717, 147894, 410931, 295590,
    256304, 254031, 360327, 371158, 388512, 313713, 67880, 426516, 254257, 204631, 426508, 126853,
    61074, 146732, 426123, 350807]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [26586, 48801, 160676, 26702, 208662, 64454, 157769, 107034, 27325, 38955, 272142, 250109,
    115729, 279243, 10420, 69908, 287357, 64017, 53635, 158404, 406956, 169437, 317571, 64105,
    112127, 125629, 199229, 160781, 136308, 28332, 150745, 279575, 270044, 108876, 104381, 80166,
    49401, 29360, 81043, 103554, 3850, 147402, 3253, 31464, 178218, 17525, 195800, 272035, 35396,
    80583, 104443, 163820, 70969, 1765, 299113, 46703, 112296, 163770, 30807, 327182, 261516,
    206323, 194047, 233619, 12902, 84381, 49773, 233705, 242340, 65355, 110110, 341107, 72402,
    74559, 127105, 218399, 152868, 261799, 196705, 295242, 212944, 182212, 256304, 254031, 371158,
    396134, 357608, 296412, 388512, 313713, 7704, 367814, 265545, 254257, 204631, 126853, 146732,
    377496, 350807]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9949]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [48801, 64454, 39078, 208662, 107034, 115391, 94408, 169404, 136217, 169437, 38955, 34764,
    111316, 193352, 115729, 69908, 34921, 109364, 1045, 157882, 158404, 279243, 10084, 189252,
    53635, 303111, 998, 286073, 104381, 317571, 64105, 136226, 112127, 330322, 199514, 10503,
    299113, 108876, 158423, 163097, 53429, 293837, 80608, 28332, 44053, 279575, 270044, 46703,
    79639, 70981, 49996, 197544, 80166, 103554, 327182, 151267, 233619, 12902, 49773, 16535,
    228393, 55821, 261627, 389561, 3253, 3273, 17525, 136308, 240704, 233562, 293948, 35396,
    103519, 163820, 63289, 39403, 112296, 272171, 167013, 28417, 49401, 29360, 130346, 45423,
    81043, 142906, 13543, 261516, 378296, 151416, 206323, 200133, 250654, 28889, 55618, 242340,
    164220, 335588, 143221, 341107, 193737, 117688, 229707, 65525, 16935, 125986, 113346, 73890,
    218399, 309152, 209306, 273222, 255955, 152861, 226526, 31796, 295094, 147894, 196705, 335757,
    352237, 115209, 182212, 256304, 254031, 118673, 288908, 296394, 313713, 286306, 423275,
    425762, 265545, 61074, 377496, 160516, 227662]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267834, 26658, 66304, 34330, 93929, 34410, 220087, 205412, 26944, 268010, 500, 136226, 53429,
    108744, 42548, 124465, 69730, 94390, 157850, 205596, 63179, 103054, 94408, 272239, 49286,
    293776, 439, 106960, 112127, 114846, 78980, 208662, 193352, 69954, 150280, 260734, 94847,
    27212, 205429, 148650, 69908, 282289, 299006, 79117, 79166, 10311, 10452, 38789, 111316,
    79346, 53635, 314918, 27902, 189113, 331596, 115487, 10503, 193440, 187412, 205530, 125625,
    115568, 357733, 316922, 160781, 52673, 10626, 249962, 34989, 409793, 136308, 94981, 104381,
    243535, 49401, 11886, 39577, 388258, 288026, 221067, 285661, 27586, 287327, 260893, 11198,
    319323, 302310, 27792, 346699, 11525, 1718, 163770, 197544, 222547, 270044, 198475, 150774,
    95138, 11036, 35925, 97323, 195351, 46703, 158404, 80452, 150927, 28048, 70981, 104613,
    161418, 1425, 95012, 63303, 63321, 79542, 272035, 150805, 80497, 321884, 193500, 43682, 53749,
    293890, 28417, 104429, 1553, 150845, 163820, 199751, 150636, 39650, 127412, 43902, 28332,
    147219, 70969, 28096, 49725, 158927, 35396, 287245, 139345, 1099, 44594, 38109, 70799, 49949,
    28719, 160784, 80542, 290990, 45381, 2421, 81043, 54191, 82840, 40661, 205714, 170175, 253536,
    71480, 130264, 38960, 260874, 37969, 217920, 193519, 266876, 13462, 250140, 208214, 223148,
    127028, 211621, 14735, 180428, 206249, 208858, 300310, 71149, 127518, 72847, 286830, 185793,
    2586, 67344, 206323, 348506, 112978, 217948, 252843, 67371, 54122, 12902, 151086, 44159,
    126072, 43984, 74333, 351042, 13216, 226580, 158624, 151526, 244219, 200334, 227809, 242293,
    149017, 81510, 317659, 229927, 167470, 250346, 84614, 55823, 223428, 55114, 310479, 84809,
    43188, 229538, 252791, 180994, 117041, 53139, 198749, 280528, 177969, 218399, 187616, 167536,
    291709, 56063, 152773, 189929, 138827, 4914, 55271, 129981, 96155, 39666, 180776, 376061,
    143025, 209452, 327182, 80772, 2556, 211757, 35327, 43010, 223541, 12785, 35491, 116212,
    340633, 81922, 72915, 177964, 243716, 217772, 64997, 116704, 164111, 194085, 272634, 236618,
    136468, 299463, 40689, 378070, 116772, 163414, 304073, 244019, 164253, 400917, 170755, 109789,
    167413, 96690, 168593, 105401, 212216, 95972, 273028, 284768, 107412, 258516, 143300, 304460,
    176115, 404040, 189812, 347853, 236684, 116525, 97919, 128937, 50839, 50874, 236834, 382691,
    329650, 55855, 15260, 16824, 55064, 167491, 131986, 260296, 206002, 206624, 105024, 339704,
    322784, 151747, 55132, 288216, 126016, 200505, 46990, 151803, 194223, 105692, 15516, 44900,
    17088, 51049, 29065, 194283, 233924, 84999, 344168, 31558, 387363, 132255, 159518, 338274,
    310260, 320099, 40396, 255955, 167600, 108850, 301852, 259418, 105160, 401998, 131230, 206770,
    205787, 132587, 17500, 30422, 103830, 116113, 104793, 30817, 116167, 271505, 200977, 211766,
    285695, 346247, 250250, 185868, 272766, 112703, 12426, 378809, 127800, 189163, 151361, 290144,
    82252, 340883, 5348, 81410, 268550, 300613, 158595, 13246, 103682, 301806, 241133, 233705,
    312849, 208263, 261280, 142322, 158719, 53033, 341107, 292492, 127862, 101970, 170290, 280106,
    112745, 179095, 341133, 131857, 118045, 348516, 279382, 226667, 125899, 170069, 212517,
    338250, 281037, 117688, 73528, 254710, 29993, 153313, 288314, 175963, 161982, 149254, 167184,
    140484, 218089, 36648, 44327, 212596, 47035, 294908, 412515, 187815, 15847, 325800, 175841,
    83888, 116555, 83946, 351017, 15976, 179619, 112845, 380303, 212694, 16074, 50293, 185836,
    112435, 313162, 201660]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [187680, 176958, 84398, 163948, 201140, 200299, 212455, 294504, 46437, 170750, 137100, 322613,
    166363, 240500, 96023, 181151, 175824, 212781, 102286, 143601, 132529, 41257, 426332, 85880,
    317856, 273707, 273716, 415890, 408459, 244386, 396621, 406850, 311982, 149988, 196734,
    190710, 212944, 352072, 348868, 410931, 236057, 171464, 426586, 41423, 305167, 383059, 274023,
    282911, 213119, 118423, 409470, 409642, 144980, 221587, 222316, 182116, 248087, 292593,
    249007, 400149, 365623, 415026, 240459, 395691, 305372, 106036, 310354, 426598, 426613,
    389120, 410904, 410835, 56942, 209814, 244735, 254031, 287560, 305432, 244811, 145372, 312331,
    316266, 274362, 234132, 6362, 267342, 295752, 177631, 133620, 355607, 271703, 389842, 206982,
    331000, 57311, 327619, 251324, 288783, 383701, 404255, 244968, 399713, 223988, 288815, 218975,
    213751, 87315, 207029, 422148, 335999, 207064, 405856, 57467, 274599, 330926, 111969, 182619,
    213826, 20096, 323208, 389607, 396113, 177988, 393008, 360545, 318089, 263602, 401185, 214216,
    74807, 306111, 426627, 296412, 163479, 229176, 7046, 289004, 316362, 372013, 306257, 161111,
    7200, 245268, 422885, 418812, 318277, 227327, 119468, 323751, 355054, 75425, 316387, 358414,
    313713, 110754, 346110, 286306, 21328, 346124, 296606, 296618, 283445, 420968, 306405, 346379,
    172664, 346945, 401336, 332513, 231427, 395254, 7704, 58493, 364659, 306472, 202843, 401387,
    7747, 363031, 374975, 397003, 426649, 289142, 390053, 214561, 306533, 114429, 326762, 369859,
    281721, 415436, 257073, 172928, 22044, 187283, 390090, 257137, 382109, 416922, 165174, 231717,
    173172, 360719, 275642, 275649, 99440, 286404, 328582, 426658, 367882, 364855, 353054, 403477,
    160002, 339953, 387893, 336431, 424455, 163516, 316509, 243054, 276076, 23229, 370960, 45015,
    279962, 394995, 120918, 65977, 120942, 400266, 23334, 120950, 320366, 289389, 278563, 367990,
    410372, 418998, 339861, 402956, 347555, 194996, 413799, 416661, 238506, 215687, 62699, 337557,
    162720, 353296, 269302, 421798, 276302, 174124, 99660, 426675, 232107, 90721, 187343, 276379,
    176540, 60108, 328724, 307391, 321241, 328796, 163676, 425568, 321106, 375616, 215865, 232171,
    260446, 365169, 210413, 307420, 69192, 384057, 184591, 301222, 406574, 307888, 162814, 357317,
    249331, 257791, 238581, 246560, 134425, 259138, 24906, 383260, 51940, 168201, 216499, 185136,
    92001, 426694, 156862, 24951, 308011, 77835, 253455, 329892, 225854, 92081, 77892, 342679,
    77935, 129624, 371038, 277068, 358938, 302867, 387963, 379334, 303534, 405220, 92328, 397351,
    408231, 379359, 149723, 92430, 126797, 419098, 326863, 390682, 232813, 342798, 350074, 335461,
    287880, 314564, 400038, 415570, 219953, 52175, 286607, 419367, 246800, 204576, 106733, 265642,
    426713, 216958, 52209, 52224, 146714, 350353, 359645, 25634, 157143, 100235, 233134, 319076,
    157216, 169357, 317509, 426575, 414908, 106846, 314711, 422485, 291228, 93018, 366932, 239193,
    375839, 62938, 298505, 321980, 176741, 93215, 334430, 217138, 417360, 34175, 176776, 382590,
    330763, 146912, 382922, 233310, 243117, 26134, 239329, 210593, 228009, 334189, 319266, 384505,
    308698, 138652]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [26586, 111272, 52536, 160676, 69619, 60, 48114, 48801, 10005, 26684, 9986, 157769, 78781, 85,
    43849, 127260, 26836, 243482, 69662, 480, 157828, 45788, 43787, 124436, 100695, 61605, 34942,
    48508, 64648, 208505, 27325, 139328, 272142, 63136, 52611, 27118, 69990, 37669, 68224, 94198,
    310133, 111305, 287357, 64076, 26702, 10839, 281561, 208133, 293882, 52732, 375419, 317526,
    79188, 178045, 28386, 129808, 272176, 286022, 199229, 48867, 169239, 228063, 67005, 217618,
    196009, 11998, 129985, 49614, 199762, 272429, 150608, 39646, 361591, 161510, 290019, 63683,
    70550, 158298, 101656, 117520, 101966, 294947, 98260, 49872, 80583, 150745, 42642, 39843,
    279575, 206232, 35109, 48918, 281642, 272171, 79981, 205857, 81021, 197562, 282421, 180545,
    3850, 29494, 71116, 277926, 186899, 158527, 299221, 29014, 147402, 136796, 171139, 261946,
    72347, 163188, 278135, 5558, 176183, 259760, 107548, 235686, 151987, 31590, 261752, 144271,
    319528, 152868, 54696, 226526, 46656, 228406, 129967, 49578, 108876, 112548, 285724, 200795,
    12624, 288048, 103554, 1931, 188244, 200091, 193670, 344234, 187062, 221477, 327187, 71255,
    233619, 68632, 46424, 286223, 292505, 29873, 110110, 14420, 83106, 389146, 159236, 180908,
    82553, 72402, 233758, 5444, 305039, 291035, 30023, 50188, 181469, 14493, 170435, 390696,
    370687, 288124, 212391, 131151, 115162, 31655, 178218, 325060, 217914, 290265, 295115, 419841,
    262549, 422850, 18976, 335437, 133455, 202096, 269008, 327575, 57160, 195559, 6611, 416764,
    87249, 263236, 242060, 138122, 406711, 187701, 417858, 357608, 224591, 51421, 419496, 119886,
    126717, 409020, 367816, 323973, 33193, 156737, 399359, 366553, 24918, 315487, 252287, 354291,
    400086, 135085, 204631, 424164, 122409, 403971, 308404, 290723, 239126, 62915, 366915, 222370,
    308563, 359530, 330988, 148586, 61245, 359263, 412696, 298620, 425969, 426354]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [93918, 37510, 69848, 100820, 260669, 310425, 123082, 115404, 284606, 34745, 161797, 79174,
    10357, 250109, 28043, 34568, 236088, 205566, 315972, 94935, 317548, 37714, 163825, 69929,
    163042, 112561, 147444, 45865, 70996, 299013, 28436, 150525, 199669, 371565, 223639, 129193,
    248948, 83991, 325250, 36806, 1282, 1382, 35244, 196129, 39547, 70724, 208759, 103320, 40556,
    30750, 35476, 54109, 28764, 42881, 211648, 243709, 12845, 163090, 206446, 84381, 178097,
    101437, 201703, 242942, 139417, 201725, 108983, 221389, 46926, 84554, 167445, 284864, 357819,
    16928, 4545, 5541, 240730, 166055, 325759, 109910, 212648, 144355, 381659, 131338, 426032,
    218743, 390531, 313303, 316042, 371158, 408896, 326937, 275443, 407217, 413243, 426721,
    134928, 319021, 378643, 321956, 211385]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [66, 37521, 93918, 37510, 27222, 115404, 128504, 284606, 279243, 161797, 94324, 79174, 10357,
    311016, 157798, 334, 250109, 80178, 317548, 109356, 26974, 10533, 163042, 129777, 289948,
    293963, 64105, 45867, 301783, 291517, 61780, 299013, 115846, 236088, 29360, 177335, 220810,
    108983, 83180, 233936, 261799, 17527, 240978, 1121, 163825, 95520, 35268, 49648, 30750,
    304119, 294126, 28764, 112618, 42881, 282493, 243709, 151272, 163090, 139417, 242317, 277960,
    44225, 84554, 273084, 36499, 117801, 31381, 4549, 5527, 65644, 36700, 211141, 51131, 279419,
    381659, 299597, 404904, 413416, 313303, 213401, 274572, 369194, 228556, 224605, 326937,
    275574, 311001, 306653, 403697, 285913, 284412, 321956, 279040, 266039, 211385]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [66, 93910, 37510, 69848, 260669, 123082, 44568, 103093, 315972, 199608, 250109, 61626, 107038,
    34568, 277817, 157915, 205566, 64105, 279243, 10357, 109430, 69929, 45865, 34972, 353848,
    1505, 11839, 43944, 70996, 103320, 28436, 314949, 147444, 84381, 371565, 129193, 193737,
    84561, 248948, 5547, 369547, 56476, 325250, 17525, 36806, 333727, 38089, 71513, 115921, 1378,
    35244, 299113, 151070, 208759, 40556, 95546, 266604, 49988, 29360, 205906, 35476, 62132,
    38184, 211738, 211648, 206446, 302532, 81524, 242942, 223639, 82485, 14998, 221389, 84532,
    46926, 84558, 83254, 167445, 284864, 36499, 31278, 357819, 4433, 73832, 280480, 31464, 4709,
    56045, 164413, 261799, 131278, 83991, 51153, 218743, 316042, 374702, 395720, 256304, 228556,
    408896, 326282, 207878]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [66, 37521, 93918, 27222, 279243, 39078, 27245, 103093, 115404, 277817, 311016, 26974, 44568,
    285439, 107038, 10420, 317548, 109356, 163042, 301783, 289948, 267, 45867, 10533, 1505, 64105,
    69929, 300285, 353848, 53961, 61780, 299013, 115833, 27963, 29360, 83180, 325250, 17525,
    300231, 71513, 240978, 115921, 163825, 299113, 95520, 266604, 49988, 115846, 205906, 38184,
    253739, 282493, 163090, 223639, 73125, 44225, 115045, 84532, 46926, 294555, 84558, 167445,
    294792, 16883, 31278, 357819, 4433, 16928, 31381, 170896, 73832, 4545, 5527, 4709, 107523,
    56045, 18046, 109910, 261799, 211141, 299597, 36806, 327353, 413416, 327461, 32296, 426741,
    369194, 408892, 154479, 269208, 347066, 326937, 275443, 172970, 275574, 134301, 403697,
    326282, 62844, 425945, 160516, 325558, 93298, 211385]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [26586, 111272, 52536, 93918, 37521, 69619, 48221, 48801, 78781, 157769, 9986, 66, 69662,
    124436, 26836, 100695, 279243, 157951, 26974, 270378, 157798, 27222, 311016, 27325, 199391,
    94324, 10420, 27237, 126936, 27118, 100770, 34513, 69990, 272142, 63136, 52611, 26769, 115404,
    61605, 281561, 64076, 317548, 26702, 208133, 45895, 289948, 52732, 107038, 157828, 115846,
    217618, 286022, 317526, 109356, 64105, 284606, 267, 375419, 178045, 163042, 300231, 27851,
    361591, 48867, 10533, 49956, 79188, 45867, 266853, 196009, 49578, 150749, 291517, 95509,
    43817, 64160, 299063, 163825, 101577, 61780, 63683, 35109, 272429, 150608, 64934, 268237,
    49872, 80583, 80515, 129985, 35268, 49648, 266604, 1335, 266713, 83039, 96651, 56108, 211141,
    206096, 35421, 150708, 240978, 261039, 101213, 290019, 147421, 300285, 193456, 125789, 299013,
    115833, 70747, 29360, 294126, 1931, 12765, 3850, 62167, 97447, 29494, 282493, 243709, 284801,
    310210, 29565, 320644, 177335, 158527, 73024, 322000, 108983, 229112, 138766, 242427, 212197,
    110110, 44244, 83180, 405411, 49837, 315031, 151991, 144271, 393432, 262183, 15814, 181708,
    233936, 261799, 325060, 17401, 98260, 404904, 17527, 53961, 12178, 28506, 42642, 151066, 1663,
    95520, 167013, 107298, 254474, 220405, 96167, 253901, 96194, 38184, 282421, 180545, 344234,
    163090, 12865, 222813, 101327, 82412, 142968, 137022, 147402, 116456, 143756, 235490, 195693,
    189357, 193704, 177062, 44225, 73284, 84554, 97763, 193739, 72402, 316714, 126238, 36499,
    255789, 273113, 291035, 50188, 181469, 31381, 49003, 4549, 190204, 105067, 113317, 5527,
    102199, 3469, 209316, 36700, 198759, 201383, 40401, 109910, 294914, 178218, 164413, 279419,
    299597, 55482, 30412, 244172, 181768, 365529, 426752, 413416, 18218, 327461, 398703, 305315,
    425725, 290426, 188683, 133455, 415965, 320892, 241551, 321175, 240475, 219019, 138122,
    365113, 274946, 379075, 228556, 332613, 336203, 254220, 51421, 326937, 419496, 422913, 275574,
    323973, 59050, 33193, 311001, 134301, 403697, 377803, 315487, 188020, 122216, 285913, 400086,
    62844, 298180, 45131, 410926, 356545, 425945, 160516, 165766, 25877, 308563, 246887, 330749,
    279040, 330984, 61245, 211385, 373428, 343144]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37510, 10005, 26684, 93957, 103093, 243486, 128504, 160676, 85, 34745, 161797, 94430, 43849,
    43787, 27150, 228063, 103360, 266337, 94198, 49390, 95104, 94625, 80178, 35162, 149901, 68224,
    10839, 12112, 368555, 104542, 70811, 199762, 72016, 261249, 319528, 11672, 100997, 279575,
    293882, 48918, 272171, 169237, 285724, 30750, 42978, 28741, 193934, 290804, 143021, 81021,
    258462, 187062, 233619, 178097, 299221, 139417, 123672, 217983, 163188, 294851, 31590, 261752,
    309058, 132394, 31655, 228406, 290265, 393387, 295165, 105976, 392979, 213401, 305699, 344740,
    417858, 426176, 383393, 51433, 329148, 354291, 266039]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [37510, 266309, 48166, 93957, 34509, 128504, 34745, 193314, 160676, 94104, 94430, 104069, 27150,
    103061, 94198, 103360, 308884, 94625, 78842, 42936, 379751, 95104, 26826, 39193, 49390, 35162,
    37675, 64670, 12112, 368555, 104542, 53986, 70811, 111867, 198343, 168591, 319528, 170552,
    228402, 294010, 150735, 11672, 100997, 1299, 140026, 299115, 199762, 169237, 30750, 42978,
    28741, 290804, 96249, 143051, 180810, 258462, 72016, 261249, 250326, 268591, 261946, 143862,
    116890, 340897, 255336, 132031, 15439, 67517, 164350, 15794, 105142, 98254, 271666, 290265,
    393387, 295165, 310941, 392979, 290409, 148814, 351723, 305699, 417858, 214103, 224591,
    426176, 332683, 347096, 354291]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [10005, 48164, 93957, 26684, 103093, 160676, 127260, 285439, 85, 208509, 69705, 266337, 199608,
    43787, 45788, 69929, 37669, 353848, 228063, 266395, 308884, 49390, 1505, 149901, 68224,
    379751, 369526, 35162, 152874, 48508, 150735, 279575, 299113, 293882, 199762, 73125, 348529,
    319528, 294947, 39513, 100997, 161510, 108876, 169239, 49988, 180509, 96249, 115957, 277917,
    187062, 272612, 233619, 299221, 248914, 130178, 292505, 95965, 136796, 72347, 163188, 278135,
    137213, 294792, 360517, 4433, 170435, 55969, 164350, 287468, 31590, 309058, 132394, 325250,
    295115, 310941, 355478, 148814, 389207, 417858, 369194, 224591, 347096, 172970, 354291,
    425628, 277626]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 266309, 48164, 93957, 43554, 285439, 26684, 94198, 45788, 43787, 199608, 103061, 103093,
    254642, 247943, 94430, 69705, 68224, 266395, 859, 149901, 34340, 78842, 266337, 379751, 39193,
    322201, 1505, 152874, 42936, 64670, 150735, 279575, 61773, 111867, 54333, 319528, 309058,
    294947, 104542, 70811, 1215, 127401, 180509, 198343, 304370, 96249, 299221, 248914, 123672,
    137036, 14300, 85701, 181492, 28645, 164350, 271666, 327353, 310941, 355478, 243380, 148814,
    359924, 389207, 396084, 347105, 348100, 172970, 345334, 425630, 252626]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [111272, 93910, 69619, 48801, 66, 78781, 60, 48114, 26684, 10005, 85, 34513, 69658, 285439,
    208509, 27071, 127260, 39078, 103093, 44568, 277817, 136217, 235274, 27245, 69771, 38929,
    279243, 64648, 43787, 315972, 37669, 69929, 107038, 63167, 129733, 100695, 52611, 94198,
    68224, 45788, 369526, 195800, 199514, 289948, 11220, 293194, 125673, 10357, 109364, 64076,
    199608, 169505, 104572, 79188, 284623, 157915, 28167, 208133, 169239, 34972, 1065, 95035,
    189127, 178045, 94709, 333725, 150745, 293882, 1045, 61626, 79996, 353848, 142743, 289963,
    115541, 11998, 293968, 378785, 64105, 260950, 103519, 49614, 63683, 112296, 235294, 80036,
    229294, 38089, 115921, 279575, 299113, 129985, 300285, 43944, 266604, 70655, 988, 129965,
    39843, 290019, 1505, 108876, 11839, 67005, 101631, 95546, 39880, 27963, 13644, 71513, 112548,
    70550, 48918, 199776, 64932, 167013, 49988, 150931, 361591, 53775, 103554, 139074, 13543,
    62167, 71116, 209465, 272612, 348642, 233619, 186899, 242942, 223639, 72347, 193737, 16582,
    317703, 170435, 3253, 250509, 36775, 161510, 151070, 196129, 158298, 220449, 80998, 205906,
    81682, 228156, 314949, 197562, 211738, 116693, 261133, 327187, 71255, 272737, 402249, 201172,
    267053, 14296, 136796, 221389, 163188, 278135, 312747, 118014, 167445, 48629, 84653, 116935,
    268356, 4264, 117705, 56388, 31278, 65527, 152516, 170896, 130990, 31484, 325053, 151859,
    372515, 239730, 348529, 319528, 369547, 152861, 294947, 83991, 14646, 320727, 325250, 17525,
    320590, 1702, 130275, 142997, 12628, 81031, 29452, 65295, 38184, 253739, 46280, 158475,
    229339, 351903, 299221, 123689, 116443, 31094, 14998, 44225, 31197, 16535, 84532, 46926,
    180908, 82553, 84558, 97763, 143265, 131793, 72402, 137213, 4113, 319383, 137232, 44263,
    299280, 74466, 376089, 73645, 130819, 344123, 16883, 248948, 31319, 4433, 250383, 50976,
    73832, 337621, 85701, 105059, 241151, 163235, 4709, 126290, 131021, 149078, 198175, 273222,
    107548, 56045, 83787, 31590, 36714, 393432, 322625, 109910, 212659, 271570, 294928, 164413,
    261799, 288348, 288243, 140525, 36806, 327353, 295115, 196713, 327431, 355430, 305178, 139604,
    422541, 335757, 148014, 18766, 56870, 316042, 395720, 213428, 141210, 118624, 334963, 125345,
    416754, 145960, 389207, 406711, 119050, 327827, 296270, 300991, 369194, 408882, 413187,
    358285, 422871, 219244, 289042, 387761, 316411, 21217, 231364, 269208, 234356, 347070, 426132,
    368749, 172970, 22050, 409020, 336306, 121788, 424482, 134301, 77938, 301724, 249372, 257921,
    292072, 265545, 326282, 318984, 146639, 207878, 366767, 403971, 425628, 61151, 160516, 330988,
    227662, 277626, 303607, 389713]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [298901, 52536, 160676, 243482, 260680, 63067, 157769, 124436, 260669, 69848, 34764, 26702,
    27325, 34568, 287357, 272142, 48518, 139328, 103320, 69990, 69753, 53459, 281604, 308890,
    199762, 272429, 10839, 281561, 44697, 126944, 480, 34942, 79497, 45865, 80583, 28436, 217618,
    291320, 317526, 109430, 147402, 157828, 42642, 35244, 180332, 272176, 81021, 112609, 101656,
    3850, 162067, 140165, 302532, 229694, 304324, 357819, 211141, 54696, 147866, 70957, 127401,
    208879, 1931, 261516, 1984, 206446, 49773, 301615, 158687, 143130, 82485, 372232, 110110,
    389146, 84561, 128922, 223388, 16747, 292957, 30023, 50188, 181469, 280480, 31464, 176183,
    309032, 137482, 152868, 56476, 178218, 325060, 98260, 226526, 46656, 295179, 415041, 422249,
    133455, 87249, 118673, 263236, 417858, 419496, 367814, 52326, 350154, 61245, 337087]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [298901, 52536, 160676, 311016, 157769, 124436, 310425, 69848, 26838, 27222, 69990, 26974,
    26702, 272142, 27325, 287357, 48508, 53459, 308890, 193341, 63136, 27118, 61605, 111305,
    220371, 272429, 109356, 10640, 281561, 80583, 114825, 317548, 291320, 48867, 217618, 147402,
    34942, 240978, 42642, 205698, 317526, 101966, 304324, 16789, 357819, 287468, 151987, 152868,
    325060, 211141, 54696, 53961, 61750, 150608, 95520, 127401, 3724, 375419, 286903, 1931,
    195666, 261516, 187062, 158527, 137022, 143752, 110110, 249770, 282697, 223388, 16747, 291035,
    30023, 16928, 181469, 390696, 36605, 107523, 176183, 235686, 18046, 309209, 361639, 178218,
    98260, 226526, 295179, 247279, 391448, 133455, 87249, 32296, 312768, 426741, 312421, 341716,
    275034, 385491, 154479, 396983, 254220, 259860, 419496, 214841, 240648, 289789, 400086, 62844,
    366875, 308563, 93298, 61245]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [160676, 243482, 325, 260680, 169404, 78862, 63067, 260669, 180191, 69848, 48518, 94105, 10084,
    34764, 319, 69990, 254642, 10256, 38853, 79497, 308890, 157882, 281604, 103320, 64454, 69753,
    247943, 37819, 45865, 317548, 44697, 259240, 1521, 269933, 303910, 157828, 293837, 233562,
    68478, 1413, 44053, 35244, 180332, 205698, 70724, 266646, 127401, 317571, 180295, 142906,
    1931, 151267, 300396, 1984, 282119, 162067, 140165, 302532, 16525, 229694, 228393, 16747,
    211141, 54696, 132624, 147866, 80608, 71088, 205857, 142793, 130346, 271550, 101656, 208879,
    200075, 39916, 261516, 71129, 280980, 206446, 43981, 272843, 301615, 158687, 83307, 388294,
    128922, 222955, 72484, 56364, 389561, 357817, 50188, 280480, 113317, 36605, 309032, 132220,
    351673, 309209, 85822, 241011, 226526, 46656, 391285, 362474, 282850, 343513, 290341, 322986,
    422249, 218784, 182212, 315243, 87251, 118673, 288908, 172300, 312421, 393049, 275034, 332421,
    251792, 396983, 42307, 425762, 52326, 337087]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [298901, 52536, 48164, 311016, 260680, 27222, 180191, 69705, 26838, 78862, 310425, 10084, 34764,
    26974, 27325, 53459, 69990, 254642, 308890, 64483, 157882, 103360, 70456, 64454, 281561,
    272429, 114825, 317548, 291320, 233562, 301785, 180295, 147402, 61605, 247943, 34942, 293837,
    68478, 240978, 42642, 36014, 205698, 1984, 162067, 272502, 229694, 233783, 176183, 3530,
    54694, 61750, 39513, 49578, 80608, 44053, 43749, 127401, 3724, 317526, 107298, 253901, 130346,
    189693, 1931, 200075, 188244, 320461, 261516, 151267, 408401, 198199, 177278, 158527, 137022,
    302532, 378835, 290925, 282697, 223390, 66553, 105493, 66574, 181469, 309102, 390696, 113317,
    36605, 55251, 309032, 18046, 309209, 85822, 56476, 241011, 325060, 211141, 98260, 226526,
    46656, 295179, 391448, 273941, 422247, 218784, 290426, 108501, 256486, 32296, 367525, 148297,
    312421, 393049, 98996, 384572, 341716, 380559, 154479, 396983, 254220, 51432, 259860, 422913,
    240648, 326240, 407475, 142616, 93298, 61245, 337087]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [111274, 52536, 93918, 266309, 48221, 34340, 48801, 26684, 48164, 78781, 37521, 66, 48114,
    285439, 27071, 301754, 127260, 193341, 34513, 226448, 235274, 26838, 94023, 277817, 103093,
    27222, 27245, 180191, 311016, 26974, 26702, 136217, 34788, 26769, 27325, 69929, 43787, 69705,
    279243, 45788, 247943, 69990, 52611, 100770, 63167, 61605, 157951, 254642, 220371, 68224,
    293194, 369526, 11220, 317548, 289948, 243503, 53614, 129451, 284623, 64076, 10357, 281561,
    842, 859, 199608, 27118, 268034, 27718, 114825, 79996, 169505, 109356, 180295, 125230, 157828,
    150359, 35109, 272429, 169239, 317526, 150749, 988, 1045, 53775, 42936, 379751, 103360, 45831,
    266853, 103519, 1505, 63683, 80036, 35896, 42642, 279575, 101577, 112548, 266604, 260904,
    300231, 53961, 150735, 49578, 80515, 39843, 290019, 111843, 95509, 64934, 107298, 40616,
    72347, 102084, 221206, 56108, 61750, 64174, 268237, 39513, 71513, 240978, 299113, 300285,
    108872, 112296, 66977, 127401, 71050, 180509, 211571, 130096, 96184, 116046, 29360, 197562,
    142906, 189693, 241206, 211738, 46280, 62167, 320461, 2705, 198199, 249712, 158527, 136709,
    130178, 147402, 335599, 73125, 138762, 290828, 136796, 101966, 44244, 84558, 340897, 406975,
    126135, 48629, 237124, 255904, 66574, 239730, 233783, 151987, 319528, 41211, 211141, 17401,
    294947, 98260, 325250, 17525, 70582, 104443, 151070, 147421, 28405, 167013, 49988, 220449,
    255663, 198343, 253901, 12628, 29452, 139074, 38184, 1931, 282421, 149143, 322488, 96249,
    116693, 193670, 163090, 348642, 233619, 272737, 340943, 402249, 73011, 13211, 261382, 29801,
    169752, 299221, 137022, 46853, 137036, 14300, 242427, 31094, 52754, 143752, 236753, 389398,
    84532, 73337, 97763, 193737, 312747, 72402, 137213, 102078, 348682, 249770, 282697, 74466,
    127474, 376089, 113192, 73670, 311176, 4433, 317703, 125933, 16928, 181469, 50976, 170435,
    5527, 151859, 149078, 107523, 300660, 315031, 162011, 287468, 209316, 18046, 31590, 393432,
    181708, 399640, 178205, 109910, 178218, 325060, 171031, 55482, 31796, 327353, 295109, 313194,
    247279, 86244, 387588, 194481, 335757, 274076, 148014, 268876, 262698, 310941, 56870, 316042,
    290426, 415965, 148814, 369157, 334963, 32296, 318039, 423034, 389207, 321175, 219019, 312768,
    176222, 87842, 369194, 391478, 44949, 408892, 393049, 98996, 358285, 341716, 154101, 119362,
    88264, 289042, 332613, 396983, 336203, 254220, 259860, 333992, 384642, 347096, 368739, 348100,
    172970, 422913, 89174, 214841, 24595, 383232, 134301, 235881, 291447, 289789, 160516, 319100,
    25877, 61245]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [298901, 69619, 60, 157769, 208509, 10420, 10005, 69662, 37669, 48508, 129733, 281605, 129985,
    49956, 70359, 100695, 63136, 28341, 95546, 361591, 178045, 260950, 272351, 79981, 272612,
    348529, 369547, 152868, 38089, 11998, 293882, 1335, 217618, 142997, 357335, 12865, 229339,
    96636, 117520, 159236, 180908, 82553, 16582, 304324, 372515, 206669, 271570, 365529, 413416,
    379075, 258840, 269208, 347070, 419496, 249372, 425628, 308563, 277626, 211385]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 298901, 93957, 9986, 10324, 10420, 43554, 289963, 26854, 516, 63136, 39193, 49956, 361591,
    69662, 129719, 61780, 178045, 45218, 163825, 72474, 79188, 30690, 80094, 96124, 272351, 49648,
    1335, 351031, 151267, 258462, 54921, 229661, 236826, 17968, 206669, 164350, 56476, 253828,
    251412, 384574, 415288, 202803, 347105, 326240, 374406, 315964, 240231, 425630, 308563]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [298901, 60, 208509, 38929, 260680, 10005, 78862, 26854, 69658, 64454, 69771, 37669, 104055,
    516, 267992, 34764, 129733, 129153, 28341, 378785, 45814, 178045, 79497, 68478, 260950, 11998,
    272351, 1799, 70359, 361591, 272612, 369547, 241011, 255978, 129719, 293837, 129965, 80608,
    44053, 95546, 1702, 235294, 142997, 211584, 261516, 357335, 151267, 54343, 229339, 229661,
    14998, 180908, 82553, 16582, 167445, 17944, 66553, 309209, 56476, 271570, 416290, 312242,
    282817, 218784, 367525, 148297, 119050, 291788, 384572, 269208, 21695, 347070, 406903, 249372,
    326240, 292072, 425628, 142616, 277626]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 516, 10324, 27024, 208509, 43554, 38929, 26854, 64454, 53392, 104055, 267992, 260765,
    37669, 1065, 351557, 69662, 39193, 78862, 129719, 79188, 79497, 68478, 64670, 30690, 45218,
    35188, 260950, 28341, 272351, 49956, 130461, 236826, 17968, 255978, 80094, 53788, 115921,
    80608, 63265, 124525, 1702, 211584, 151267, 258462, 12865, 272612, 229339, 17944, 137232,
    44263, 66553, 367389, 206669, 164350, 181507, 271652, 416290, 164734, 279419, 171546, 144906,
    218784, 148297, 384572, 258840, 412121, 202803, 21695, 347070, 249372, 326240, 374406, 425760,
    165676, 142616, 277626]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.PosZ
