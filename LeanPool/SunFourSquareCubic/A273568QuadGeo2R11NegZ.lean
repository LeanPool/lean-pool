/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.NegZ
/-- Packed bitset 0 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask0 : Nat := sunMask% [
  "f5f55577f7ff55fd7d55f5555ff757fffffff5ff5dfdfddf55ff5577f7ffd5f55555f555d5f55577f5fdf5",
  "f557ffffffddffdd77f777f75f77ff7fff555f5ff77f7755ff57fffffff55fdfdf5f5f775f57ffffffdd7f",
  "f7557f5fd55f57555ff7ff5fffffffffd55ff7555ff76f444f66e6ef444ccff4c54f74444ffffffffccccf",
  "cccccfd4644f66666fc56c4f44444fc4446f4444fff6666fffffff446d4f644f4f644445666eeff44c4d44",
  "4c445444f6fffffff464fe66666fffffff6f6676ffffff5f5557c44e444464f4f44646g19/4c44df6e6eff",
  "4ec4df4e444f6e666fffffff4f46ef4cfcff4cf46feee66f5ec4cf4f4cffffffff6c4f4f4c4f6fffffff5c",
  "444f4cc4464645fffffff757d5f6464df74645ffffffff4664f66655ffcecef67f66fe5644f6f654fe4644",
  "f646ffff4644g13/64644g109/644c476666ef544cfdcccccc544446fffffffc444ceccccf5c4c44666e66",
  "e5644444444fffffff6766f6f44c46g12/444444e4f4f5e766ffe45cfdcceefdd444f7fffffff444fdffff",
  "fffc44f5ef66f7ddfdfdf444f5d544f5fffffffc4cf7ffffffc444f5fc44f5744f456667ef444c4f444556",
  "f444f6g12/666c4f5444f4666667c76f4444444fcfccdcfffffff44f46ffffff454444644445g108/64cc6",
  "5666eef4f4dfd454c44544c46fffffff4fc4cc44c5f545f5cffffffcd6ccf464c44c44c44444cf4f54cc6f",
  "fffffc44c44cccfcdeccfedffffffcccded5f5777544566fffffff6676e44476fdccdeceeefeec76d64644",
  "564d55f75fd55f5f6c567ffffff444564ffffff6444ff667eff444cffccccffdccg10/44fff4444fffffff",
  "f666effc564ff4f46ffcfccff44f4fff444ffffffff4cf4ff4f44fffeffefeeefefcecdedcccddcffffeeg",
  "12/cccdcfdcfdcceeeffeffedccefefeeffffffcccdfdg12/efefeecccdffe444c5f777ffc44ccdc464c4d",
  "f64defffffff444ece5f6cfd44fc4e666eeef67e6c4f4f6ee6fe6c544f4fe44e6ffffffc444f4cc44d6f44",
  "4456676ef454c4d555555f44447fffffffcdccd4c4e6ff66667666667c56465445445c4c44d4444f5f4444",
  "ffffffff5555574454d745fffffffff444fff777fff54cg11/4fff444fff544fffeeefffc56fff664fffef",
  "ffff544g16/64fff446fff64c4457666efccccef44c444d44466fffffff6444c4c444f544444f6f666ffff",
  "ff444464c4f44466effff44446ffffff44464444444465445566e7fff55ddf44444455445ffffffff444fc",
  "66666f544f446f666ff56444454444c44454555ff5fcccceffffff444444ffffff644f456666efffffff44",
  "5644545e56g18/d44e4fe676f6c566f5444745c446644556f4f4f64fffffff444644666666644cf5f66eef",
  "666e6f644e4455fd57fffffffdfddd444c4fd4ccf4666f66c56c44755d5dcfccccf54cf4ff5f57ffffff45",
  "5c64f6fe667555577777ff5f5d5f5555f7g18/55555f555557f777f7ddf55755dd57d7555f5555f7f77777",
  "ffffff55555755555765f44566f6ef44fc4d67f66655f557fffffff4f44e4cf44f54fc4466f666c5f45c66",
  "f667d4f44445f4fef5f55fffffffccfccd44f444"]

/-- Packed bitset 1 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask1 : Nat := sunMask% [
  "f5f55577f7ff55fd7d55f5555ff757fffffff5ff5dfdfddf55ff5577f7ffd5f55555f555d5f55577f5f5f5",
  "f557ffffffddffdd77f777775f77777fff555f5ff77f7755ff57fffffff55f5f5f5f5f775f57ffffffd57f",
  "f7557f57d55f57555ff7ff5ff7ffffff555ff7555ff76f444f6666ef444c4ff4454f74444ffffffffccccf",
  "cccccf54644f66666fc5644f44444fc4446f4444fff6666fffffff44654f644f4f6444456666eff44c4d44",
  "44445444f6fffffff464fe66666fffffff6f6676ffffff5f5557c446444464f4f44646g19/4c445f6e6eff",
  "4ec4df4e444f6e666fffffff4f46ef4cf4ff4cf46f6e666f5e444f4f44ffffffff6c4f4f4c4f6fffffff5c",
  "444f4c44464645fffffff757d5f64645f74645ffffffff4664f66655ffcecef67f66fe5644f6f654fe4644",
  "f646ffff4644g13/64644g109/6444476666ef544cfdcccccc544446fffffff4444ceccccf544444666666",
  "e5644444444fffffff6766f6f44446g12/444444e4f4f5e766ffc45cfdcceefdd444f7fffffff444fdffff",
  "fff444f5ef66f7ddfdfdf444f5d544f5fffffff444f7ffffffc444f5f444f5744f456667ef444c4f444556",
  "f444f6g12/66644f5444f4666667c76f4444444fcfccdcfffffff44f46ffffff454444644445g108/644c6",
  "5666eef4f4dfd454c44544c46fffffff4fc4c444c5f545f54ffffffc56c4f464c44c44c44444cf4f54c46f",
  "fffff444c44cccfcdeccfedffffffcccded5f5777544566fffffff6676e44476fdccdeceeefeec76564644",
  "564d55f75f555f5f64567ffffff444564ffffff6444ff6676ff444cffccccffdccg10/44fff4444fffffff",
  "f6666ffc564ff4f46ffcfccff44f4fff444ffffffff44f4ff4f44fffeffefeeefefcecdedcccddcffffeeg",
  "12/cccdcfdcfdcceeeffeffedccefefeeffffffcccdfdg12/efefeecccdffe444c5f777ffc44ccdc464c4d",
  "f64d6fffffff444ece5f6cfd44fc4e666e6ef67e6c4f4f6e66fe6c544f4f644e6ffffffc444f4c444d6f44",
  "4456676ef454c4d555555f44447fffffffcdccd44466f766667666667c56465445445c444454444f5f4444",
  "ffffffff55555744545745fffffffff444fff777fff544g11/4fff444fff544fffeeefffc56fff664fffef",
  "ffff544g16/64fff446fff6444457666efccccef444444544466fffffff6444c44444f544444f6f666ffff",
  "ff444464c4f4446667fff44446ffffff4446444444446544556667fff55d5f44444455445ffffffff444fc",
  "66666f544f446f666ff56444454444c44454555ff5fcccceffffff444444ffffff644f456666efffffff44",
  "5644545656g18/54464f667676c566f5444745c446644556f4f4f647ffffff444644666666644cf5f66eef",
  "666e6f644e4455fd57fffffffdfddd444c4f544cf4666f66c56c44755d55cfccccf54cf4ff5f57ffffff45",
  "5c64f6fe667555577777ff5f5d5f5555f7g18/55555f555557f777f7d5f557555557d7555f5555f7f77777",
  "ffffff55555755555765f44566f6ef44fc4d67f66655f557fffffff4f44e44f44f54f44466f666c5f45466",
  "f667d4f44445f4f6f5f55fffffffccfccd44f444"]

/-- Packed bitset 2 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask2 : Nat := sunMask% [
  "ffff57fffffffffdg32/5fff577fffffffff77dffdf7g17/7g12/7ff777ff5ff7ffffffffdfffff7f775dg",
  "20/7f7f7f7ffffffffd7ffffdg12/5ff7g19/d5ff77f5f4f6ff7efffeccff6c54f7df55g25/6f6e6ffffc4",
  "feefefffffffff555fff6f67g13/654f4fffff45feffeffffecdfefccdfffff7g15/77g22/5f7fffffffcf",
  "cfdfff77g34/dfdf6fcd4f7f7f7g13/5dffff6eff6feeefeffecfdf4f4g15/6e6f7g13/5cfd4g216/7f7g2",
  "1/777777g24/777ff7f777f7f7g17/77f77g13/7777fffffffe766fffffefffffffffdddg21/ef4ffef66g",
  "11/4g15/efeg16/45ffff5f6fff67efffefefff45feg20/7f7fff6efeffffffff7ffdfff4g16/6g17/4d7d",
  "g110/df65ff7eefffddfff75ce4ff5d77g13/75d7ff75f7dfffffffffceffffcf4ffffffff7efef77ff7g1",
  "4/dffdffffedg14/d7f7fd55f7g13/d577ffeddeffeefefff6d65fdfdg15/ee777g25/efeffffefffceedg",
  "21/dg10/eeeeffedecffdffefffffffffcfcffffeeg14/eg11/eg16/eg24/dffddcg25/dddfdg32/7fffff",
  "ccfdff7cccff7ddg21/4fc5fffeeeff6fe7fffff6ffffffff4ef4ff7ff7g14/cfdfffffff6ff6efffcccdd",
  "f55d5g18/7fff7fff77f76f6767ff7f75cffcf5ffffffff44f5g18/7f454d7fdg16/7ffff55g17/5fffff6",
  "cfffeeefffe5eg16/4cg21/efefff7fff557777ffffecefffffffd57ff7g12/7d757f56f554f6fe67fffff",
  "fd4fef4fffffff6effff6fe77g12/7565447ffff76fffffffffdfffffffdfffdg13/7fffff5ffff6efffef",
  "ffffcdg42/7fdff577eg10/6d6f455dff7g18/dedecff6f6f6f5e6f5d5f7f5fffffffff7fff6f77g19/7f7",
  "ffff7ffffffffefef4fcf57fd5g19/d7deff666f6ffffffff7fdfffffffff74cffffff7g235/"]

/-- Packed bitset 3 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask3 : Nat := sunMask% [
  "ffffdg43/dg84/dg35/dg18/dg49/dg41/dg14/dg35/effeffffffffefecdg55/cg47/efefcg19/ddfffff",
  "effefffffffffefdfcfeg16/eeg16/effeg332/eg16/ddg24/eg17/eg15/efeg16/eg11/efefffffffffcf",
  "feg26/eefeg11/dg20/eg17/eg131/dffdffdg17/dfffffdg62/dg19/dg17/dffffffffeg11/edfdg17/ee",
  "g28/eg10/ceg23/dg17/dfffffffefffffffffcfffffffeg14/eg11/eg41/dffffeg25/dg51/cffffdg23/",
  "eg11/eg15/eg23/eg136/dg17/dffffffcg10/dg40/efeg117/eg41/dffffeg11/dg47/dg19/ddg34/dfef",
  "dfdfffdg56/dg27/dfdg29/eg243/"]

/-- Packed bitset 4 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask4 : Nat := sunMask% [
  "ffffdg43/5g53/7ff7fffffff7ffffffffdfffff7ff7fdg22/7f7g10/dg18/5ff7g19/d5ff77fffdffffff",
  "fffefeffff5dffffddg34/dcg15/5ffffff7g14/7f5fdfffffddfeffeffffecdfffdddg21/7g33/cffffff",
  "f7g35/dfdfffdd5g19/ddffffffff7fffffffffdfdg21/7f7g17/7g216/7g64/7g39/7ffffffffeffeg15/",
  "dddg21/ef4g64/e7efffefeffff5g28/effeg11/dg38/ddfdg237/7ffffdg17/57fffedfeg11/eg22/7g27",
  "/efeffffffffdffdg41/cg15/eg34/eg41/dffdfeg29/dg38/edfffffdfdfffddg21/efeg11/eg15/eg25/",
  "dg221/df7ff7fffffdefffffffddg22/5ff5dg26/eg22/7df5df7ffff76g17/dg17/7fffffdffffeg11/dg",
  "42/7ffff5g15/7f5dddg34/df6f5g42/7g15/efffffdfdffddg19/dfdg29/6g243/"]

/-- Packed bitset 5 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask5 : Nat := sunMask% [
  "ffffdg10/dg32/5fffff7fffffffff7fdg35/7ff77ffffff7g16/77fdg26/7ffffffffdfffffdg44/4g14/",
  "7ff5f7df55g34/d4ffeg11/775fff7f77g13/7f6f6fffff45fefffffffecdfffdddfffff7g15/7g23/5fff",
  "ffffffcfffffff77g34/dfdf7fdd5f7f7f7g13/5dffff7fff7fffffffffdfdf5f5g15/7f7f7g234/7g23/7",
  "77f77g24/777ffff7f7f7f7g17/77ff7g14/777fffffffe76efffffefffffffffdddg21/efcffef6eg11/c",
  "g42/6fffe7ffffefefff77g22/7f7ffffeg13/dfff6g16/7g17/6f7g113/6g18/dffff77g13/7ffffffff7",
  "dg17/4g17/7g22/eg16/7fffff7g16/777ffeffeffeefefffff6g22/77g26/efeg44/effefffffefffffeg",
  "44/eg41/dffddcg26/ddg40/edfdff7dddff7ddg23/c5ffffeeffffe7fffff6g14/7ff7g14/efffffffff6",
  "ff6ffffccfdff75d5g27/7f76fef67ffffffeffcf5ffffffff45g20/7f676g217/7ffff76g35/7g10/6g54",
  "/7ffff7g18/55dff7g18/dfffdff7f6f7f5f6f5d5f7f5fffffffff7fff7g22/7ffffff7g12/7fff57g22/d",
  "7ffff666g10/7fdfffffffff74g243/"]

/-- Packed bitset 6 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask6 : Nat := sunMask% [
  "ffff75fffffff5fd7dfffffffff757fffffffdffdffdfdff57ff5d7ffffff7fff755ffd5f7f75777f5fdf7",
  "f7f7g23/7ffffff7fff7fffff775fff7g13/dfffff7fff7g13/7fffffffff7f5ffff7g26/4e6f7fe6fffff",
  "ffff4c56ffdg11/cceeg13/6efe6fd56cffffffffe6667f4674fff7f77g13/667f6f7c6c6f666ffff6ee6f",
  "cceccf5575fffffffffeeeff7f777fffffffff66ffffffff5f75dfc46e5ff4effff7777g20/ccd7dffffff",
  "f4edfdf4ff54f7f777g11/ef5dffff6fffefeeffeffedfdf4f5fffffffff6e7f6f7f7f7g13/6ff7efceeff",
  "fffffffdfdfffcecfffdfdg15/eedfffefffffffefffdecffffedffffecfffceg22/efeg123/55dffddddd",
  "d555f57fffffffddffdfdddff5fff5d777f7ff57df5555fffffffff777ff7f77f77g13/77ffffcfdffffff",
  "ffe4fdfffcefffd555fffffffffcdg12/5ffefefffddfdffff65ffd575g32/7f4f6d7fe7ff7f4f6f5f67fe",
  "ff7g15/7f6e7f5ff6fdffeeefdf6ffd5f46efdfcefeffffffff7g15/7f7e6g109/7cfcef6efeff6ffffd45",
  "fcd45dfdd7fffffffcfeecd5fdff56ffdcffffffdffdff4ffcf4ffffff54fcf4f7fff7g12/eeffeffeffeg",
  "13/7ff77f7fff7g13/e6f77ffeffefeeffeef7ffff66f7eff7g11/7f77g20/e7fff667fff667effeefeg15",
  "/effff7776ffffffff6f7effff7eff7f7fffeffffff6f6fff777g14/7f7fffffffefefefffefcdedcddddc",
  "g24/dffdccffffffffeffdefefeeffffffcdedfdg18/efffffffefefffffffefcfcdcfffcfdffddfffffff",
  "ffcfecefffffdfffefefefeeffefffeffdfeefefffdffdfcg30/6ff6ff654cfd555755f755f7fffffffdde",
  "ffffce7ff7f76f67e767dd64f5455dc5d7d55f4564g20/777f7f7f5fffffffff64fffff77fff55g12/cfff",
  "666ffff6ffffeeefffdf6fff665fffefffff557g21/667g111/7d5df566e7fff5ffdf46fcc4f555dffffff",
  "ffcdfff666fffffffff6f66eff5f4f5cfccefe6e6f6g30/7f6ff7776g15/555f57g18/d7fefff7fff6d566",
  "f5ffffffdd4f7657f6f4f7f7g14/777eee7c6cfff77ffff66fff666eff55fdfffffffffdffff444cffd7fc",
  "ff666fffffffff755dffcfccfff56dg135/dfce5e6f6fff4fcfdf7f66fd5f557fffffffefeeeccf47fd6ff",
  "4ceeff66d7f5fde6f7e7d6f456c5f4fef7f77g13/e7fe6f"]

/-- Packed bitset 7 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask7 : Nat := sunMask% [
  "g15/dg38/7g11/ddfffffff75g36/7g16/77ffff7g23/7g23/7g35/6f7ff7fffffffff5ff7ffdg35/5fdff",
  "ffffffe7f77ffff5fff7f77g13/667f6fffff7ffefffffffeeffdfddg22/77g22/5fffdff5ffcfffffff77",
  "g23/7g10/dfdf5ff55f7f777g13/5dffff7g13/dfdf5f5g15/7f7f7g13/7ff7g235/dddddd555f57g13/dd",
  "fffffffddfffffff57df557g11/7fffff77ff7g13/77g28/dddg23/dffefeg12/dfff5fdg36/6dffe7ffff",
  "efefff7g23/7f7ffffeg10/6ffdfff6fffffeg10/7g17/7f6g109/7fffef6g10/df7fff55ffff7g13/7fff",
  "f5ffffdg12/4ffff4g17/7g12/efffffffffeg19/7g20/77ffeffefeeffefffffff7g20/77g25/eeg46/ef",
  "fefffffeffffffffeffffffeg79/dccg11/dg15/dg40/cfedffffdffffddg23/efffefeeffeffffffdfeg4",
  "2/6fffffffccfdff5f55g20/dffffff7ff6fef67ff7ff56ffdf5ffff5ffff5g20/7f7f7g217/7ffff76ff7",
  "ffffffdfdffdd5ffffdg13/7g11/7ff6effff4f7fffdfffff7g32/7ffff7776g15/555ff7g18/d7fefffff",
  "ffef566f5fffffffdff7ffff7fff7g22/7ffffff7ffffffeffff77fff57g22/d7ffff66g10/75fdffeffcf",
  "ff5g140/e5f6g11/7ff7ffdff57g13/dff7ff7ff5dfeff66f7fffff6fff7f7ff5ffdfffff7ff7g17/6f"]

/-- Packed bitset 8 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask8 : Nat := sunMask% [
  "6cffcd66f4ccfcfcfcfffffff5f55dffffffc5f44ff4f44c46f4fd74f46c44f54dccfcfcf6f55e45f56d75",
  "fffd46f4ffffffff44f44cfffff5fddd7dfddffdfdd575fdd575fffffffdd57ffdff75ffd575fdff7ffdd5",
  "7ffdf5f5fdd57fffd575fddf75ffd7f5fffffffdd575e4ff6f6f446feeeeef55577f55f57g19/cedcef5c6",
  "46f64446f66f6ffe6767f45556f77ff7ff654ffffffff44546ff4ff45f6ff67fcecedf57555f775f5fffff",
  "ff4e4fff474c5f67f45f464fffff465f4f4fff47657fcededf57f55f6f4f5fffffff474f5f5ff5ffffffff",
  "dddfdf77555f77555g13/55f55f777f7fd7d75fdddddf5f5f5fffffff55575f55f55f775f5fffffff77f77",
  "64ff6ffeccfdeccddd555555d55555g12/e4544546544d7464f5446c45ccfcfd455457444565555f555755",
  "f5ffffff445455g108/e4fff5ecccddeccfff555555555555ffffffdcccdf645f5566545d546cfd4444555",
  "ff4f5cedcdf666f77555ff56666f7ffffff44545566ff45644f44eeffee755f55755ff5ffffffe64f4ffff",
  "fff6edf46756f6464cf4d6ffff4755f5764ff65fddfdd7f5g15/6fff6d6f446cefefee5f557g13/cf646f6",
  "f7e6f6f766effffff4f44ed4ff4fccfdcfe4f456f5f5ffd6f44fcffffff4fd46d66ff44645444ffffff555",
  "555555555ffffffc4544fffffff4e5f44547464445f5544f4f4445456ccddedffffff5e54f4ffffff4f54c",
  "464ff4f64ff44ecffcc55ff5f55ff55ffffffc4ffff64ff4457ff555fff6444fff544fff444ff5644ff655",
  "dff554ffff4ffffff54ff546cff4fffffffeffccf55577fdddddfffffffc44f4f64f44f46544fd4646f444",
  "c4f44fcff44545f44456f575f5f4644ffffffff4f554ff6fff4664444eecccc5755d55f5f55ffffffc6444",
  "f7756444756447f646446444546f4f44654d6ff4565f75f554f4cf4ffffff465444ffffff655644fddccc5",
  "5f555555775ffffffc5544fffffff47544455746447544545f4f4ffffff4f5575ffffff4f54f4g12/6fff4",
  "46f454fefedec5f555d5f5555ffffffef6f6f6f55444f5f455ff5644f47474ff5f44fdf564ff7655f5f75g",
  "12/5fdf54ffffffeffccceecccc7f55557f77f7ffffffee444ffefeef6e7464g12/6ef4f46e5f566e456df",
  "fffff6e46f4ffffff6e5444g108/66ff446444c4ecccccffffff555575ffffffe6666f6c544f465d44dcec",
  "fccccffd45fcf4445f564445775dff554645f6ffffff4c54447fffd56f66e6efcccc5fd5d55f5fd5ffffff",
  "ff5ccf6f54c46ffff65f64e44f44c5fff4f65f55f75f57f55f5fd74f44f5ffffffff55d574ff54744454fc",
  "eddc5555f5555555ffffffd46f5f745c54565454dcfcfc54445554f4f5d45576757575575f7d5644f4ffff",
  "ff5454d464ff4f644fcffccccf55555f55d5dfffffffd5d55fecdccf5755ff54646f55dd5f45f4ff44545f",
  "f54f6f555f5f4ff4fffffffff4f44g109/65ff4464ff44fcfccc77f7775df555ffffffe6f66f64f44457ff",
  "f554ff6455f55fc6fff455fd57ccfdef75ff5f66f6f6ffffff44f44c"]

/-- Packed bitset 9 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask9 : Nat := sunMask% [
  "64ffcd66f4ccfcfcfcfffffff5f55dffffffc5f44ff4f44c46f4fd74f46c44f54dccfcfcf6f55e45f56d75",
  "fffd46f4ffffffff44f44cfffff5fddd7dfddffdfdd575fdd575fffffffdd57ffdff75ffd575fdff7ffdd5",
  "7ffdf5f5fdd57fffd575fddf75ffd7f5fffffffdd57564ff6f6f446feeeeef55577f55f57g19/cedcef546",
  "46f64446f66f6ff66767f45556f77ff7ff654ffffffff44546ff4ff45f6ff67fcecedf57555f775f5fffff",
  "ff4e4fff474c5f67f45f464fffff465f4f4fff47657fcededf57f55f6f4f5fffffff474f5f5ff5ffffffff",
  "dddfdf77555f77555g13/55f55f777f7f57d75fdddddf5f5f5fffffff55575f55f55f775f5fffffff77f77",
  "64ff6ffeccfdeccddd555555555555g12/64544546544d7464f5446c45ccfcfd455457444565555f555755",
  "f5ffffff445455g108/64fff5ecccddeccfff555555555555ffffffdcccdf645f5566545d546cfd4444555",
  "ff4f5cedcdf666f77555ff56666f7ffffff44545566ff45644f44eeffee755f55755ff5ffffffe64f4ffff",
  "fff66df46756f6464cf4d6ffff4755f5764ff65fddfdd7f5g15/6fff6d6f446cefefee5f557g13/cf646f6",
  "f7e6f6f766effffff4f44ed4ff4fccfdcfe4f456f5f5ffd6f44fcffffff4fd46d66ff44645444ffffff555",
  "555555555ffffffc4544fffffff465f44547464445f5544f4f4445456ccddedffffff5654f4ffffff4f54c",
  "464ff4f64ff44ecffcc55ff5f55ff55ffffffc4ffff64ff4457ff555fff6444fff544fff444ff5644ff655",
  "5ff554ffff4ffffff54ff5464ff4fffffffeffccf55577fdddddfffffffc44f4f64f44f46544f54646f444",
  "c4f44fcff44545f44456f575f5f4644ffffffff4f554ff6fff4664444eecccc5755d5575f55ffffffc6444",
  "f77564447564477646446444546f4f44654d6ff4565f75f554f4cf4ffffff465444ffffff655644fddccc5",
  "5f555555775ffffffc5544fffffff47544455746447544545f4f4ffffff4f5575ffffff4f54f4g12/6fff4",
  "46f454fefedec5f555d5f5555ffffffef6f6f6f55444f5f455ff5644f47474ff5f44fdf564ff7655f5f75g",
  "12/5fdf54ffffffeffccceecccc7f55557f77f7ffffffee444ffefeef6e7464g12/6ef4f46e5f566e456df",
  "fffff6e46f4ffffff6e5444g108/66ff446444c4ecccccffffff555575ffffffe6666f64544f465d44dcec",
  "fccccffd45fcf4445f5644457755ff554645f6ffffff4c54447fffd56f66e6efcccc5fd5d55f5fd5ffffff",
  "ff5ccf6f54c46ffff65f64e44f44c5fff4f65f55f75f57f55f5fd74f44f5ffffffff55d574ff54744454fc",
  "eddc5555f5555555ffffffd46f5f745c54565454dcfcfc54445554f4f5545576757575575f7d5644f4ffff",
  "ff5454d464ff4f644fcffccccf55555f55d5dfffffffd5d55fecdccf5755ff54646f55dd5f45f4ff44545f",
  "f54f6f555f5f4ff4fffffffff4f44g109/65ff4464ff44fcfccc77f77755f555ffffffe6f66f64f44457ff",
  "f554ff6455f55f46fff455fd57ccfdef75ff5f66f6f6ffffff44f44c"]

/-- Packed bitset 10 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask10 : Nat := sunMask% [
  "ffffdg10/dg11/d7g16/77g17/5fdffdfffff75g25/7ff75ffffff7ffffffffdfffffff77fffff7g16/77g",
  "14/df7g15/dff7g11/7ffffffffdf77ffff7fffffffffefefdff77f7ff57g27/676fff476ffff7g10/55ff",
  "ffff7fff7fffffffff7f5f7fffff55ffffefffeeedfffdddff75f5g14/77g17/57ffff4fffff65fffedfff",
  "f7f7ffffff7g27/dfdfffdd5fff5d7g17/7g14/ddfdfff5g19/7fffff7g11/77fff7g15/7777ff7777g14/",
  "7777ffffffff77ffeg11/eff77ffffff7ffffffff7ff7ffffffff77f7g126/dff5555fd555g12/7ffff7g1",
  "2/7fd5f5dff5g13/7fffff7g14/d5ffffffffef4fffeg13/dg29/6fffffcfffeg45/7fff67efffefefff75",
  "g22/7f7g15/5ffdfff4fcfffcffffcdg10/6ffeffffffffd57dffffffffdedcffffffdf7d757ff7f7g26/7",
  "6676fff77cff4f4cff47fffdffdffffffff7ff6ffffff7f55f5g129/7ffffdg18/7g10/eeefff4eeg10/6g",
  "16/6g11/57ffffffffeffcefefffefdffdg35/eefeffcefdffcffcffcfffffdg23/dg10/56eg10/75fff57",
  "7g27/777fff564ffff7g10/57g34/eddfffedfdfffdfdfffdddg28/eeffefeffffffeffffdg29/dfffffff",
  "effccdefccddfffdddg42/effcfdffffdfffcdfdg20/ddddg108/7fffff6ff4cfeffccfffffff5ff5g14/7",
  "ff77g10/effffffffcffcffefffdffff5ffffff7g13/7ff55f7fffd56feffeefdfcdffffffff5fd7g12/7f",
  "7ff7g10/effffff5g26/6ff7g12/7fff75fffffffffdfddff5f55fd5f5g27/eff7fe455dff5f5dffdfffff",
  "5f5ffff7g13/7ff5f77fff5f7fdfdfffdccffffddf5ffddg27/ee6g10/dfffffcdfffcfffffff7g235/"]

/-- Packed bitset 11 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask11 : Nat := sunMask% [
  "g75/7dg25/7ff7fffffff7ffffffffdffffffff7g56/dff7g20/dff7g21/7fffffdg52/5dg20/7f5ffffff",
  "ff5fffffffffefdfffffffffdg16/7g31/dfffedffff7g36/dfdfffff7g39/dfdg23/7g17/77g19/77g23/",
  "7g58/77g131/7f7dfdddg13/7g20/7f7g38/d5g130/77g22/7g20/dfffffffffdg28/d5g239/7ffffdg48/",
  "7g28/57g65/cg11/dfffffdg149/dg11/ddg47/dg29/dg15/dcddg58/dfffcdfdg20/ddddg114/7ff7ffff",
  "fddfffffffdg51/dffffdg20/7ff5dffffff5g11/dg47/dg42/7g14/dfffff7ffdfddg35/4g38/7ff5ff7g",
  "14/effffffffdfffdg46/ddfffcg243/"]

/-- Packed bitset 12 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask12 : Nat := sunMask% [
  "ffffdg10/dg50/dffdfffff7dg25/7ff7dffffff7g17/7g59/7g23/7g14/efefdffffffffdg28/e7eg10/7",
  "g10/75g20/7fffffffffd5ffffefffeeedfffdddfffdfdg14/77g23/7ffffffdfffedffff7g36/dfdfffdd",
  "5g39/dfdfff5g19/7g17/77g19/7g23/77g11/7ffeg11/eff7g28/77g134/dfddddg30/7ff5f5dff5g19/7",
  "g14/d5ffffffffef6g17/dg29/6fffffffffeg49/e7efffefefff7dg22/7g20/dfff4fcfffcg28/d5g244/",
  "dg18/7g10/efeg16/7g28/57g20/dffdg41/dffdfffffdffdfffffdg90/dg15/dg41/edfffffdfdfffdddg",
  "28/eeg11/eg34/dg15/ccddfffdddg42/effcfdffffdfffcdfdg240/7fffd56fefffffffddffffffffdfdg",
  "13/7f7g13/eg49/7ffff7fffffffffdfdfffdf5dfddfdg27/eff7ff4f5g15/7g20/7ff5f7g15/eefffffdf",
  "ffffdg29/eg10/dfffffcdg247/"]

/-- Packed bitset 13 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask13 : Nat := sunMask% [
  "g75/7dg25/7ff7dg15/dg32/7g14/dg17/dg14/7ffffffffdg65/57g16/dg21/7g20/efdg26/7g30/7dfff",
  "ffffff7ffffffff7g29/dg10/dg18/7g14/dffdg23/7fffff7g11/7g20/7g24/7f7g27/7g16/7ff7ffffff",
  "ff77f7g168/7ff7f7g23/7g14/d7g64/eg65/7g23/7g17/5ffdg14/dg11/7ffeffffffffd7g244/dg35/4e",
  "g11/7g16/6g11/57g118/deg52/dfdg15/dg35/eg19/dg33/eg13/dg45/defdg58/dfffdffdg138/7ff6ff",
  "fffedfffffffdg51/dg25/7ff7dfffffffffefffffdffdffffffffdg65/6ff7g36/dfdg33/7fe6g38/7ff7",
  "g12/dffffedg11/dg295/"]

/-- Packed bitset 14 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask14 : Nat := sunMask% [
  "g45/77g19/dffffffff77g25/7ff77g23/7g23/7g15/dg17/dg23/df7g23/7g34/77fffdffffff7g18/7ff",
  "f7fffffffff7fff7g11/eg11/ddfffffdg14/7g24/6fffff65fffffffff7f7ffffff7g34/d5ffffdg18/7g",
  "14/dffdg23/7fffff7g11/7g20/7g24/7g11/7g17/7g16/7g11/77g132/77g42/dff7g19/7g14/d7ffffff",
  "ffefcg17/dg29/6fffffcfffeg61/7g23/7f7g15/dffdfff6fcfffeffffdg11/7ffeffffffffd7g10/dedc",
  "ffffffdf7ffdg32/766g21/dffdffffffff7ff6ffffff7f57f5g134/dg18/7g10/efefffcg12/7g16/6g13",
  "1/56eg11/5g33/777fffdffffff7g10/dg35/efdg12/dffffddg28/eeffeffffffffeffffdg29/dg23/ddg",
  "42/effefdffffdfffdffdg138/6ff6cg13/dg17/7ff77g10/effffffffcffeffefffdg11/7g13/7ff75fff",
  "ffffefeffeg14/dg17/7ff7g44/6ff7g30/dfffffdfdg30/effffefdfffffffdg29/7ff7g12/dg17/dg28/",
  "e6g17/dg247/"]

/-- Packed bitset 15 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask15 : Nat := sunMask% [
  "fdffdd77f7fdfdfffdfffffffff75dg13/dfffdffffff7fff7fd5ff5dddfffff7f75f55f77df7fffff7g10",
  "/ddffdffffff5ffdffffddffdffdf75fdff75g16/75g10/7ffddffffdfffdfdff7fffff75ffff7ffffff7f",
  "ffffffddffdffffff7fd7ffffffff55ff7f75f77g25/7ff77f75dfff77f7fff7f77f5ff77ff7ff7ff7g11/",
  "dfffffcff55f6ffe7fceeedfdffddf7f7f5g26/e6fffffffff6f6fff4f657fcffedf7ff77feg11/cfefdfd",
  "ff7ffffffffdfffdf7ff55f7f755g13/5df75g14/dffdf5f7g15/7fff7f7fff7g13/cg11/ddfff55dfffd5",
  "d7g14/e4dg10/ef6ff4cefffccfeffcff6fff4f7fff7fffff7g11/cdeg118/dffdfddfffffffff55d757g1",
  "3/ddffdg12/d5d7555ff7ffffffff77ff77f7fff7g13/ddfdffeff5fe7cfffeefffff5dfdff5dg29/ef7fe",
  "ccfffeffffff5g38/6d6fe6efffefef5g23/6fff7g13/4feffd4ff6fccffefe5ff77g12/effffffcfdeedf",
  "eff45eedefcffffff55df5d75f755g24/7ff66f4cff5fffffffe6f676ccfffdfffffffefff6ffffffcfdec",
  "cfcff6f6ffff4ecffed55ff7f5dff75g12/64ff74ffffff7fff6e4ffffd4ffffccfff7644ff65ffff77fff",
  "ff6ffffffdefffcfeffeg13/7fff7g19/66ff7ffffffffefeef66fe7f66feffeff67ffffffff7ff7g134/7",
  "d6ecfddecdf5ff5df5f77dg27/77ff7d65df5f6fcfffffffff77dg11/eg18/efcfefefefeddfdfdfdfdfdd",
  "g14/dffdg10/eecfcfdfeffffccfffdfcfffedg18/dfdfddg12/efcecd7fff5d7ff7g38/6ff6fdffff5f6f",
  "f76fffffffffefffffffffeffeeg221/d56fe7f6effecd5fdfd5ffdfd7g12/6fdff4ffffff7ff6effff6f7",
  "fff7ffdff7f7g34/7f7fc6ffffffdf5fffff5fd75g13/7fdg12/eff5fc65fffffffdff77f7ff77ffffffff",
  "feg11/dedffcff4ff7fffffcfecff7ff7ff5ffdg14/cg11/ef66ff5ff5ff5f7fffefedff5ff6g134/dff45",
  "f6ffe4fcfffdf7ff7ffdff55g13/dff77fffffffefffff7fffff6fffdf5ff57fdffeff7ff7ff6g11/dffcf"]

/-- Packed bitset 16 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask16 : Nat := sunMask% [
  "ffffddg11/dfffffffff75dg34/7fdffffffff75ffffffdg29/7g16/77ffff7g17/7g29/7ffffff7g42/df",
  "ff7f7ff77g28/77f7fdg18/7ffffff7g23/55ffffffffeeedffffddfff7f5g26/eeg11/7fffffe5ffffffd",
  "ffff7g36/dffffd5fff7f7g32/dffdfff7g19/7g45/7g29/7ffffeg12/7g164/5fd757g30/dfd7555ff7g1",
  "3/7fffff7g24/efefffeg13/dg29/efffffdfffeg45/6fffe7ffffffeg29/7g18/dfff6fefffeg144/6f6f",
  "ffffeffffdffffff5fff75g16/7g13/6fffff4ffffccfff7ffffffdfffff7g22/eg37/7fff7g11/ef6fff7",
  "f6ffffffff7g12/7g149/dg39/dfdg57/efedffffdfffffddg28/eeffeffffffffcg48/efcecdffff5dg42",
  "/6ffefdffff5ffff7g246/d56fe7ffffffddfffff7ffdfd7g12/7g14/6effff6f7fffffffff7g36/7f7feg",
  "15/5fd75g28/eff5fc65fffffffdfff7ffff7g41/eg12/dg28/e7g16/edg143/45g16/7fffff55g16/7g29",
  "/5g11/7g19/"]

/-- Packed bitset 17 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask17 : Nat := sunMask% [
  "g11/dg16/5g25/7fffffd7fffddffffff7ff5f77fffdf7g47/dff7g17/7g11/7ffdfffffdfffffdff7g11/",
  "7g25/7fd7ffffffff55ffff75g28/7ff77f75dg10/7f77f5ff7fff7ff7g26/6g11/dffdff7g30/eg16/5ff",
  "dffcg47/7ff55f7f777g13/5df7g15/dffdf5f7g15/7g41/5fffff5g17/4g13/effffeg16/cfffff7g17/e",
  "feg224/efcg10/dffffffdg29/efffffcfffeffffff5g40/7fe7ffffffff5g27/7g13/5feffd7ff7g35/ee",
  "fffffffffdefffffffff5df7ff5f7dg29/6g20/dg25/effffffff6ffff4ffffff55ffff5dfff5g30/5ffff",
  "d4ffffddfffff54fff5fffff7g13/eg22/7fff7g19/e6ff7ffffffffeffef66ffff66fffffff7fffffffff",
  "7ff7g134/7dffefffffff5ff5df7f77g28/77ff7dffdfdfffdg58/dfdfffddg14/dg13/eeefffffeffffdf",
  "fffffdg47/7fff5dfff7g38/6ff7fdffff5f6ff7g248/6feff6ffffff7ffff7fffff7g12/eg11/7ff7ffff",
  "f7f7fffffffff7g38/7fcg15/7ff77g28/effdfceffffffffdff77g28/eg225/6fffcfffffff7ff7g20/df",
  "f7g14/7fffff6g11/dffffffff7g17/ef"]

/-- Packed bitset 18 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask18 : Nat := sunMask% [
  "ffffff7ff7fdg46/7fdffffdfffffffff77ffffffdg32/dg13/7g23/7g11/7fffdg13/7g27/dg60/77fffd",
  "g25/7g29/eg11/ddg33/eg17/65ffffffdffff7g41/d5g23/7g14/dffdg23/7fffff7g69/7ffefeg12/7g2",
  "29/7g14/dfffffffffefcg47/efffefcg51/6fe7efffffffdg27/7g13/dffffdffffffeffeg19/efffffff",
  "fdg11/defcffffffdffffdg33/66g24/dg11/effffffffdffdg11/eg47/eg12/eg16/7fffff6g70/eg16/7",
  "g148/d6eg11/5g34/77fffdg53/cg13/dg35/eeffcfdg39/dfdg23/ddg52/dg253/efeffeg35/7ffffffff",
  "f6g17/7g50/dg38/effdfefdfffffffdg31/dfdg58/e6g17/dg150/cg10/7g23/77g28/5g11/7g17/df"]

/-- Packed bitset 19 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask19 : Nat := sunMask% [
  "g116/dg53/dg51/7fd7g47/77fffdg25/7g30/7g10/ddg52/d7fffffdfffff7g17/dg22/d5g23/7g14/dff",
  "dg29/7g30/5g41/cfeg161/dffdg48/dfdffdg23/7g16/dfffffffefeg13/dg33/ef7fefcg51/6fe7fffff",
  "fff7g23/eg17/cfeffdg29/eg20/deg12/7g35/6g36/eg10/dg12/6g47/eeg16/7g11/7fffff6g11/eg18/",
  "7fff7g34/eeg16/77g11/7g135/d6fcg10/5dg33/77fffdffdg29/eg34/dg35/eedg11/dg29/dfffddg18/",
  "7fff7g53/7g25/effeeg223/efeffeffffff7ffff7g18/effff6fffffffff7g17/7f7g36/7fc6ffffffff5",
  "g38/effdfcfffffffffdff77g15/eg12/edg228/cg10/7g65/7g19/"]

/-- Packed bitset 20 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask20 : Nat := sunMask% [
  "ffffff7ff7g35/77g18/dfffffffff77ffffffd7g17/7fff7dg22/75g22/77g14/dg12/77fffdffdg11/7f",
  "fffffffdf7dg62/dg17/dfff7fffffff7fffffffff7g15/efffffffff7f5dg20/7g30/6dfffffffff7f5ff",
  "ffff7g32/7fd5g20/7ff7g14/dffdg20/5fd5fffff7ffffffff7ff7ffffffffeg11/7f7g23/77g12/efeff",
  "fffffff7g11/7fff7fff7ff7ffffffff7ff7g131/7g60/dfdff7fffff7ffffff7fd7f7ffffff6f6g51/eg1",
  "1/7g19/7g33/df7g21/7f7f7g15/dffdffffffefffffffdfff5ffffdff7ffeffffff7fd7g10/dedfffffff",
  "df7ff5g56/dffdffffffff7ff7ffffff7f57f5g126/df7g24/7g16/cfcfffffffdff6ffffdfffdf5fffff6",
  "g11/57dg115/6f56efffffffdfff5g37/efdfcg15/dg35/cg14/dg38/cfcg11/dfffffffffdffdg14/dfdd",
  "g22/ddg48/efffdfffdffdg138/6fe6cg31/7fff7g25/4fffdfffffffdfff5g17/5fffffffef66g34/77g1",
  "4/efffeg10/7ffffdfffdfdfdfff6g11/77dg43/7fff7g15/eg21/7fff7fffefffffffff7ff7g12/cg53/d",
  "g11/5g11/5g137/dg11/7g23/77g28/5g11/7ffffff6g10/5f"]

/-- Packed bitset 21 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask21 : Nat := sunMask% [
  "g84/7g17/7g52/7g32/dffdg11/7ffffffffdffdg80/dfff7fffffff7g35/7g23/7g30/7dfffffffff7fff",
  "fffff7g59/7g38/7ff7fffff7ffffffff7ff7g20/7g26/7g44/7ff7ffffffff7ff7g197/7g14/d7f7g128/",
  "7g23/7g35/dg11/7ffeffffffffd7g11/eg10/7g71/7ff7ffffff7f77f7g183/7g28/77g118/56g70/dg35",
  "/eg67/dg107/dfffdffdg138/7ff6g62/cfffdg29/dfffffffffeg83/6g11/7fdg85/7g17/7ff7g12/dg31",
  "3/"]

/-- Packed bitset 22 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask22 : Nat := sunMask% [
  "ffffff7g39/7g18/dg10/7ffffffd7g17/7fff7dg62/dg41/dg65/dg21/7g17/7g15/eg64/6dg11/7fffff",
  "f7g59/7g14/dffdg23/7fffff7g11/7g22/7g23/77g24/7g22/7g11/7g197/7g14/d7ffffffffefeg51/eg",
  "93/7g15/dffdg29/effffffffd7g10/dedg72/dg18/7fd7f5g170/cfeg10/6g16/eg131/d6eg11/7g39/df",
  "eg51/eg53/efeg11/dg29/ddg222/eff6cg35/7g25/cfffdg11/7g17/5fffffffefe7g35/7g14/eg14/7g1",
  "6/eg12/7dg63/eg21/7g17/7ff7g12/dg65/dg247/"]

/-- Packed bitset 23 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask23 : Nat := sunMask% [
  "ffffff7g95/7fff7g23/7g24/7g27/7ffffdffdg20/df7dg80/dfff7g45/7g52/7g12/7ffffff7g167/7g2",
  "4/7g22/7g11/7g192/dfdff7fffff7ffffff7fd7f7g188/dffffffffdfffffeg107/7ffffff7ff7f7g183/",
  "7g148/deg70/dg35/cg77/dffdg243/eg62/cg43/e7g65/7g16/eg12/7g44/7g41/7fff7g13/7ff7g326/"]

/-- Packed bitset 24 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask24 : Nat := sunMask% [
  "ffffff7g58/dg36/7fff7dg62/dg41/dg65/dg21/7g33/eg11/7dg51/6g12/7ffffff7g128/eg38/7g14/e",
  "fffffffff7g22/7g11/7g192/dfdff7fffff7ffffff7fd7f7ffffffffeg117/dg23/7g19/dffdg18/dffff",
  "dg36/dffff5g59/dg18/7ff7f5g172/eg10/7g148/deefffffffdg43/dg53/cg14/dg38/cfeg21/dffdg14",
  "/dffdg72/eg227/dg31/eeg50/efffeg10/7g29/7g44/7g19/eg21/7fffffffefffffffff7ff7g12/eg227",
  "/7g85/"]

/-- Packed bitset 25 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask25 : Nat := sunMask% [
  "g170/dg23/dg17/dfffffffff7fdf7g46/77fffdg15/dfffff7fff7g13/7ff77g11/67g10/5dg15/6g35/6",
  "dg11/77fff7g36/d5g23/7g11/dffdfddg20/dff7fff7f7g11/7g22/77g21/7f7ffffffffe7ffefefeffff",
  "fff7ff7f7ffffff7fff777ff7f7ffffff6ffff7g114/efdfddg24/dffedg18/deg23/5fdff7eff7f7fffff",
  "f4ff6ffffffff6fef67g10/ddg12/efff6g15/ef6eefffcdffffff7fffdfffffffffdfdg25/6fc76ffffff",
  "f5g17/dff77g19/efefedffffffeg11/5fdfff6ff7g20/efdeccffffff5ffff5g12/cff74g16/66eg18/df",
  "fffdg11/effffff5fd7d5g11/6ffffff7g17/eg22/eeg16/6ffffff7ffff76ffff6ffffff7ffff6g36/eff",
  "f6ffff7g16/efefffffffeff6ffffffff7fff7fefe7g130/d66dg10/5dg15/eg17/77dffdffdg27/7f7g18",
  "/efcg13/ddg16/eg17/ecffcfcfffffffcffffedfffffdfdg15/dfdfddg36/effeg32/effffeg24/effeee",
  "g114/efcfd4g44/eeffeffffdg10/d6ffffffdfff57effff6ffffffffdf54ffffffefeefeffffff7fffd5g",
  "16/dffff7f7fffffffff6fcefefefffffff7ff7f7fffffdffffdf7ffff7g18/7fc65fffffff5g38/effffe",
  "fdfffffffdg11/5fffffffefffffffff5fd6dg11/dg11/7g16/77g16/66fffffdg10/7dg16/7g11/64g119",
  "/4cg10/7g17/eg35/d7g10/7g17/ce"]

/-- Packed bitset 26 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask26 : Nat := sunMask% [
  "g170/dg41/dg60/77fffdg21/7fff7g13/7fff7g11/eg11/ddg51/6dg11/7g41/d5g23/7g14/dffdg20/df",
  "f7fffff7g11/7g60/efefffffffff7ff7ffffffff7g215/5fdff7g15/7g10/eg13/dg33/ef7g17/dffffff",
  "fffdfdg37/5g46/dffffffeg11/5g31/dffdffffff5ffffdg33/66g24/dg11/effffff7fd7f5g172/eg10/",
  "6ffffffff7g139/d6eg11/5g34/77fffdg53/cg13/ddg34/eeffcfcg21/dg17/dfddg222/efeffcg44/eef",
  "feg15/dfffffffdfff57fffff6g10/55ffffffefeffeg35/7fffffffff6ffefffeg10/7g12/dg37/5g38/e",
  "ffffefffffffffdg11/5fffffffefffffffff7fd7dg58/e6fffffdg11/dg150/dg10/7g53/dg11/7g17/df"]

/-- Packed bitset 27 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask27 : Nat := sunMask% [
  "g194/dg27/7fdg48/77fffdg55/e7g10/ddg52/dg12/7g40/d5g23/7g14/dg23/dffffffff7g69/7ffefef",
  "ffffffff7ff7g26/eg121/dffdg28/dg43/dfdff7g26/eg13/dg35/7g17/dfffffffffdfdg25/6ff7effff",
  "fff7g21/7g19/effffdffffffeg11/dfdg29/dfffffffff5g20/77g16/66g24/dg11/effffffdfffddg60/",
  "eg87/6g34/7g12/7g135/d6edg10/5dg15/eg17/77g36/7g18/efeg31/eg17/eeffefffffffffeg74/eg32",
  "/effffeg24/effefeg116/eff6g44/eeg19/6g11/7g17/effffffefeffeffffff7g38/7g14/7ff7g38/7fc",
  "6g47/effffefffffffffdg11/dfffffffeg12/edg227/ecg10/7g17/eg47/7g19/"]

/-- Packed bitset 28 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask28 : Nat := sunMask% [
  "g212/dfffffffff7fdg53/dg21/7g17/7g15/eg12/dg51/eg200/efefefffffff7ffff7ffffff7fff7ffff",
  "ff7g11/7g144/dg22/dg24/5fdff7fffff7ffffff7g13/efeg12/dg16/7g15/ef6effffedg60/5g17/dfff",
  "7g19/efffedg18/dg41/5ffff5g12/dg46/dg18/7ffff5g170/efeg19/7fffffffeg131/deeg11/7g35/7g",
  "57/cg14/dg34/eeffcfeg21/dg17/dffdg222/efeg47/eeffeg16/7ffffffdfff77g16/75ffffffefeeg47",
  "/effefffeg61/7g38/effffeg21/7fffffffefffffffff7g45/7g16/e6g179/7g54/7g10/7g19/"]

/-- Packed bitset 29 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask29 : Nat := sunMask% [
  "g194/dg29/dg53/dg55/eg12/dg107/5g38/dg23/dg77/efffffeg161/dffdg74/dff7fffff7g20/ef6g12",
  "/dg34/7effffedg50/dfeg29/7g23/edg20/dg29/dg48/eg25/dg23/dg332/df6dg10/7dg34/7ffffffdg2",
  "9/7g20/eg49/eeffefeg12/eg107/eg27/efeg116/cff4g44/eefffffffdg11/6g11/7g17/cg165/effffe",
  "g272/dg76/7g17/ee"]

/-- Packed bitset 30 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask30 : Nat := sunMask% [
  "ffffff4f8faa8f8f68ff8f280fcf69ffffff0fcfbb8f8f29ffffff3fef2a1f8f289f9ffb9fff3b3f9f7d0f",
  "8ffb0faf2cffffa88fafafffffff2697008f9f04f69ff026ff110697120ed782869f1406f7017eb72a1697",
  "54179f91f7971f2e970406973b0fb764469f2a8ebff8ffffff138212g12/03f2832f82128bc282978f0203",
  "b2023bf373138f82ffffff13931323f6064ba21383b62603821aaffa8afffffff68f80168fc8068f8056df",
  "c5028f921acf8ff28f800f9f803aafb2128f8013ff91139f93228fc40f8f930aafaf33bfbb8aaf88ffffff",
  "22f2fa02ff110fff1002f2318ff2128af29a93ff1402f6f03af23212f61f13f31193f713a2fa1402f2ff02",
  "f23403fa1c8afa98g12/339ff506aff182a6f51ff2f31bd3f3828ff10692f13aa2f356c6f51393f13393f7",
  "fb93f50296f302a2f50282f98aaaf9ffffff8a8a88eeffee8e8f888aca899a8e9a8fcaaa8a8f888a9a88ba",
  "abaa9a8a88bbbbbbffffffaa8a8cffffff8baaff9b9b998aaaa8ffffff0a9200029f00ffffff0a9a038a9a",
  "9a0bd28a82bf00029f00babaaa97920413931f3fb33f23b226029a1302f23422b22a9bbb99ffffff038200",
  "02ff20a7ff8003820122b23fffffff979f110292f03aa23abe8f881b9311139f13ffffff9a8a9b02a22402",
  "82089aaa8fffffff0282f022fff226aff202c2f50a82f20ac2f6828fff0296f23aa2f392a2f03393f133b3",
  "f322c2ff0282f302a6f42a82fc8aaaf9ffffffcfc647d7df57c6cf6fc6f647c6c656eee6f6ffffffcffece",
  "fee666ffffffdfdfffd7d757e6ce46cec7d7feeeeee6e66eceeeceffffffff93f11f8f01469f8f1b9f1103",
  "82134ef2f3ffffff0692013aa22712870113931113d33376c64513931312a22d0f92098aaa89ffffffa2f2",
  "2222af232faf22aaaaab22a232fee7e6e6ef66f2b6f23aa222f2a22277ff77b3bf3322a22622a233b2a226",
  "aeafaaeeeeeeg115/28208f3cf00f68f00f28221fb9b9bfae2f2f6cf4ff29600fbb333f28600f39b11ffff",
  "ffff8f24f28f93ffaa24f6c65cfaaaaaffffff22ab0f0f8f08268f0046c6458f8afe0ac2828a8f0046df54",
  "3fb22316820033931133b3f323820446c65f22aff606821f9aaf89g12/6faf226faf226fa3236fef766fe2",
  "a2efefaa6fb262ffffff7fa2227fb3337fb7336fe22efff2336fa22e6ff22aefbaaaffffff028f18828f0a",
  "868f8c139f19028f1a3bdf9ba2af2a02df083aaf2b128f0a77ff7f139f1b268f0e2aaf3b43af2c829f0ada",
  "af88fffffff282f2f28ff2f68ff2ff83f3f2f2fafff2f2f6dff6fb9bfffaa2f2f3f3f3f393f7ff93f3fa8a",
  "fffa8af3f3e2f6f2c3fbfeeefeffffff6faaa27fffe66fafa26fa2a37fafb2ffe2afefafa2ffffff7fb3f7",
  "7ff3b37fb3b37fb3f3efb2af6fa2bf6fa2a66fe2eeg12/5fc64c1f9f190f8f0f2fa26bg12/8fcf284ff64c",
  "3ff22a9f8ef8ffb33f1f931bff9b1d0f823b0fa22c4fc6fc8fea88g114/228a8fffffff368f0f22820f228",
  "29f2ac2cfa28f0f62922ffaa2ff3282cf77d7ff33931faf8a8f22c23f22f23ff3931faaaafffffffffecff",
  "cfa8ff936aff2f282ff1282f23ac2f2b3bfff1292f03aa2f213fbf19393f9ffffff328ff43fa2f352a2f6f",
  "282f8ffffff"]

/-- Packed bitset 31 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask31 : Nat := sunMask% [
  "ffffff0f8f2a0f8f28ff8f280f8f29ffffff0fcfbb8f8f29ffffff3faf2a1f8f289f9fbb1fff3b3f9f3d0f",
  "8ffb0faf2cffff288fafafffffff0697000f9f00f69ff006ff110697120ed782869f1006f7013eb7221697",
  "10179f11f7971f2697040697330fb724069f2a8ebff8ffffff138212g12/03f2030f82120bc282938f0203",
  "92023bf333138f02ffffff13931323f20603a21303b22603821a8bfa8afffffff28f80128f80068f8056df",
  "c5028f921acf8ff28f800f9f803aafb2128f8013ff91139f93228f840f8f9302afaf33bfbb8aaf88ffffff",
  "22f2f202ff110fff1002f2310ff2120af29293ff1002f2f03af23212f21f13f31113f31322f21402f2ff02",
  "f23403f2188afa98g12/139ff1068ff10282f11ff2f31bd3f3828ff10292f13aa2f356c6f51393f11393f3",
  "f393f50292f302a2f50282f98aaaf9ffffff8a8a88eeffee8e8f888a8a899a8a9a8fcaaa8a8f888a9a88ba",
  "abaa9a8a88bbbbbbffffffaa8a8cffffff8baaff9b9b998aaaa8ffffff029200029f00ffffff0292038a9a",
  "9a0bd282829f00029f00babaaa13920013931f3fb33f23b22602921302f23422b22a9bbb99ffffff038200",
  "02ff2007ff0003820122b23fffffff939f110292f03aa2329a8f88139311139f13ffffff9a8a9b02a22402",
  "82089aaa8fffffff0282f022fff226aff20282f10282f20ac2f2828fff0292f23aa2f312a2f01393f133b3",
  "f32282ff0282f302a2f40282f88aaaf9ffffffcfc647d7df57c6cf6fc6f647c6c656eee6f6ffffffcffece",
  "fee666ffffffdfdfffd7d757e6c646c6c757feeeeee6e66eceeeceffffffff93f11f8f01069f0f139f1103",
  "82130af2f3ffffff0292013aa22312830113931113933376c64513931312a2250f92098aaa89ffffff22f2",
  "2222af232faf22aaaaab22a232fee7e6e6ef66f2b2f23aa222f2a22277ff7733bf3322a22622a23332a226",
  "aaafaaeeeeeeg115/28200f38f00f68f00f28221fb9b9bfae2f2f6cf4ff29200fbb333f28200f39311ffff",
  "ffff8f24f28f13ffa224f6c65cfaaaaaffffff02830f0f8f00068f0046c6458f8afa0ac282828f0046df54",
  "3fb22312820013931133b3f323820446c65722aff602821f9aaf89g12/6faf226faf226fa3236fef766fe2",
  "a2efafaa6fb222ffffff7fa2227fb3337fb3336fa226fff2336fa2266ff22aefbaaaffffff028f18028f0a",
  "068f08139f19028f1a1bdf9ba2af2a029f083aaf2b128f0a77ff7f139f1b228f0e22af3b03af2c029f0a9a",
  "af88fffffff282f2f28ff2f68ff2ff83f3f2f2f2fff2f2f6dff6fb9bfbfaa2f2f3f3f3f393f3ff93f3fa8a",
  "fff282f3f3a2f6f283fbfeeefeffffff6fa2a27fffe66fafa26fa2a37fafb2ffe2afefafa2ffffff7fb3f3",
  "7fb3b37fb3b37fb3f36fb2af6fa2bf6fa2a66fa2aag12/5fc64c1f9f190f8f0f2fa22bg12/8f8f284ff64c",
  "3ff22a9f8af8ffb33f1f931bff931d0f823b0fa22c4fc6fc8faa88g114/22820fffffff368f0f22820f228",
  "21f2ac28fa28f0f22922ffaa2ff32820f77d7ff33931faf8a8f22823f22f23ff3931faaaafffffffffecff",
  "cfa8ff936aff2f282ff1282f21ac2f2b3bfff1292f03aa2f213f3f11393f1ffffff328ff43fa2f312a2f6f",
  "282f8ffffff"]

/-- Packed bitset 32 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask32 : Nat := sunMask% [
  "ffffffffbffbbfff79ffbffdg12/3fffbfbfffb9ffffff3fff7f1fbffdg10/3b3ffffdffbffbbfbg11/bfb",
  "ffffffff697ffdfffc5fedff9fffffffebf5f5ed7cfd7df7556ff41fef76f57f7f5fffffff7975ffef745f",
  "7b77bffb7ffffffffdebfffffffffb7d7f7g20/df3f9fd3bg13/3bf77f37fff7ffffff33f33f73f737fbf3",
  "f7f3f7ffffffffbffbbffffffff69ff3f7fff9cecfcdfffffffa8f9f1acffff29fbf1fff913ffffbg12/13",
  "9f93f2ffc5ffbfb3eeefffffffff8afffdg13/3fff1ffff99g10/1ffbffbff7ff35f3f7f3fbfbbg20/3fb3",
  "7f3f3fff7g11/bfbbg13/33ffff8eag27/06fafffafaff5fefffffffff3f9ffffbfbfff7ffffb3bbffffff",
  "ff8afaffffffffaedaf8eefffe8ecf98fffffffa8f9fafefbf8a8ff99bfb99fffffffabafcg12/affabeg1",
  "8/cefefcg116/8ff0f2ff24ffff88fffffff7bf3ffffffff7fff1f2f3f2fff33afeaff8fffffff39ff3fff",
  "ffffbbbbbg24/a282fa66fffeaeaffafffffffeffff0ae2ffaaafff02f6fa3afffbd6effcffffff73f3fb2",
  "2f2fff3b3fba2f6ffffffff8abafdffffffefd7f7ffffffdedfeg13/eef7ffffffffcfffcefeffeeg18/ef",
  "ffcefffff7feg10/ceffcg10/3ff1fffffceg16/4ef2ffffffffd7f7ff3ff6ff52f7ffffffff13f3ff76f6",
  "fff3f3ffbff3ffffffff8afaffffffffa2f2ff3fffbfafffaffffffffeff7ffeffefe6ff7ffffffffaf22f",
  "f2f2ffffffffb3ff3f62f22ff7f77g134/28ff8f3ffd0feffc8ffffffffbffffafafffffffff2f6c0fbf37",
  "bf6e6f4g16/76fbbffbffeeg20/afebff8fffa9afdf8g13/8fcb8fbfffbbcfffdcbfffeb9ffff8ffffffff",
  "fbfbefffccffffffafefffffffff9fff8dg17/2ffbffbffffffffef7fefefefffefff6ffa62ffffff7fa6f",
  "2ffffff7fbf376ff22fffffffefa2g10/bbbg116/aa2fefaffffffbg10/afffffff2fffefff6fbfbg23/7f",
  "7fafafffbbbf7fbe3fffffffffefefeffffffefaaf27fffe6efaffaffffffffafbffffaafefafb2ffffff7",
  "ff3fffff3f3ffffff7fb3f3effaafffb3bg27/d6ff5fff5g25/efef7ffffefffffaffdfaeffffffff5f935",
  "ffffb5fffffffefa3ffffffffeffadg224/ecffcfefffdfeeg10/6dg16/6fff57efffe57fff5g12/76fffc",
  "fff7fff6e6g14/"]

/-- Packed bitset 33 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask33 : Nat := sunMask% [
  "g16/7dg29/dffffff7fffff5ffffdg10/7f7ffffdg31/effffffffeffeg17/effeffffffffeffeffeff7g1",
  "7/7fffff6g20/eg12/d7g44/7ff77f7g14/77f7fff7g32/6dffff7fffffeefcg14/eeg34/7dfdff6ffcfff",
  "fffffeeg10/eg17/7fffdffffdg20/7ff75g31/7ff77f7g41/eeg28/efffffffeffffeg11/dg28/efeg226",
  "/effcf6ff7fffffdcg25/effffffff7fffeffdfffffff7dg40/eeffef6fffffeeg22/effffdefeffffffff",
  "d6effdg12/77f7g20/defefdffffffffdg10/edfeg14/eg14/effeffeg32/eg11/effeg13/5fffffcg18/e",
  "g10/dfffff7fffff57g16/76g22/dg11/e6f6ffffffffefffeg14/effefe6ff7ffffffffef66ff7g23/7ff",
  "7g134/7cffef7fffdffffccg33/77ff7effdg16/7g37/cfffedg20/efefffffffcfffffffffefdg17/efff",
  "cdg22/eg39/efefffffffefffefffffff7g17/7ff77fffffffffeg237/efeff67fffefefeffeg16/efefff",
  "f6ffffff7ff7fffff7g11/7g40/deff5fff5g34/efffffefffffeffffffffdfd77fffff5fffffffffeg12/",
  "eg225/efffcfefffdg35/d7fffff57g16/77fffdfffffffeg16/"]

/-- Packed bitset 34 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask34 : Nat := sunMask% [
  "g16/7bg36/7fffff7g15/7b7g10/bg34/dg23/dg11/dg95/bg13/7fff7f7g12/bff3f7bff3ffbg20/bg23/",
  "dg14/bfffff3ffbg26/3ff9ff3ffdg20/bg26/9bg16/bff7ff37f7fffbffffbg20/7ff37f7g20/bg120/bg",
  "28/bfdbfff9dbff99g11/dg16/bg144/bfbff7fffffd9g19/7fff1f3fffbffff7ffffff9fffffff3fffbg6",
  "7/bfffffbffff53ffff7bffffd7g11/3ffff73g11/bg10/dbg86/dg43/dg29/d7ffff7fffff5g17/77g22/",
  "dg12/3g35/7g11/bff7ff3g11/3g155/bfffbffffddg13/bg17/bff7bg22/77fbfffbg30/dfffbbg22/9ff",
  "fffbbg11/bdffff9g11/bffffddg22/bg336/37g10/bg22/b3ffffff7g10/bg11/bg10/bg91/dfffffffff",
  "dg290/7fffdffffffd7fffdg13/7fffdg24/"]

/-- Packed bitset 35 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask35 : Nat := sunMask% [
  "g116/dg11/dg53/dg41/d7g44/7ff77g23/7g36/7g10/ddg14/cg37/d7fffffdfffff7g17/dg22/ddg23/7",
  "g35/7g42/dg38/effdfeg11/dg27/eg229/eg13/dg35/7g15/dg39/eff7g32/eg17/dfeffdg12/7ff7g34/",
  "dg11/dg85/dg37/cg17/7fffffdg41/dg11/eff6g30/efffff7g10/66g17/7g11/7g135/cffeg10/ddg33/",
  "77g23/77ffffffffeg21/efeg11/dfdg15/efeg17/efdg22/dg18/dfffddg36/efeg37/7f7ff77ffffffff",
  "feg237/efeffeg28/efeffff6ffffff7ff7g17/7f7g38/d6g36/7g10/effdfefffffffffdfd77g15/eg12/",
  "edg228/cg42/7fffffdg47/"]

/-- Packed bitset 36 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask36 : Nat := sunMask% [
  "g116/b7g10/dg53/97fffff7ffffbfffffbg11/bg12/7g22/df3ffff3bg13/7ff77g13/7ff33f7fff3g22/",
  "bg24/dfffffffff8fdfffcfffffbfbfffff9g23/bfffffdfffbfffefefffffffffeg22/5ffffdbg10/dg18",
  "/bfffbg23/bf7g138/effefeeg19/8f9fefefbfefbffbfffb99g11/dg15/bbg141/efffffff6fffffddg23",
  "/7g10/7ffffffcffffffffdff7g36/efbfff6fffffffbg15/6fe3ffefbfffefffff7fffffffefffffffff7",
  "ff3ff7ff3ffffbfffeg11/efbbg11/7g10/dg18/7g42/dffffff7g16/eg13/7g23/6g17/7g17/7fffff7g3",
  "5/eff6ffffffbfffffbg11/7fffffffeg14/22ffffbg12/3f7ff33g149/d2ffffd9ffffffffbffffffbg42",
  "/77ffbg27/efefffefffabg18/efefbfffffbbefffffffffebfffffafffffffffbfbg28/bg225/ag11/bg3",
  "0/bg40/eg12/eg14/7fffffffbg19/bfffbfbfffffff7ff7g14/7fb7ffffffbfffbfbg28/6ff7fff5g25/e",
  "fff7ffffefffffag14/7fd35ffffb5fffffffefag12/bg229/efffffdg35/dg11/dg17/dg24/"]

/-- Packed bitset 37 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask37 : Nat := sunMask% [
  "ffffffefeffffffffbffffefffff6fffffff7ffffbefefefffffff7fffff7ffffbfffffbfffffb7g10/bg1",
  "1/effefeffffffffefffffffffdfefffdf7fffffefffffefffff7fffff7fffdfefffffffffdfffffdfffff",
  "ffefffdf6g17/efffdfffffffbg22/7fcf3feff2afdfef2f4bff2f7ff77f7g11/dbfbbf7ff62ffbe6fffff",
  "6g11/aafffffffffbffa7ffffbg10/e7eaaffa7affaff3bfb36fbfa3g17/bffffbbefffeeffaff3eeeffff",
  "bbfffeaffeefffffffffbfb5fff15dfff9bfffffbdfff1ffff39bdfff1f57f7f3fffbbf57f7fffffbd9fff",
  "ffffffbbff7ffffd7ffffdfffffdffbbdg115/afafag13/afed9da8f9affffffdb8f98dbbb99feffffffee",
  "fffbbbfbfffffffffbbfffffffdbbaffdfdffdg14/bbfbfffff1g11/3cf9ffb6ff2fbcfbff15fbff5g14/9",
  "bffffffff6ffaffffbef3cfffffffbefffffbg10/affa4fff3fefff89f3f6c1g12/d7fff1f2b2f9fef67ff",
  "faff8dfdfdfdb9f9bg19/acefcg12/eabbfffffffffebffff7f7ffceffffeaf3ffcb8fff42f7ff7affffd3",
  "affffb9ffffbbbff66f3fff3a7ffc2e7ffeaafffcaabg10/eg10/edfeff6f74g10/7f6g10/dffefff7g16/",
  "dff7ff46feefd7fefffffeeffefeefeg19/cffffffbg11/ef2ffffffffc6f6ff7af2ff5ff7ffdbfbfffbfb",
  "ff76f6ffffffffd2f3ffcfffffcffaffffffffeafafa7fffbbefffbbffffffe6ff7ffef7fee7fffef6f6fb",
  "faf23bf3fffbfffffffbffbb66f23ef3f6bbfffffffefffefefffeg125/3ffffc9fbfeebff9fdbfbf2fbff",
  "df4g20/b9fd9g10/65fbbfdbfffffffffeg14/eaebffcfffb8fffffffefefdcfcffffeff8affffbbg10/bb",
  "fffef8fbfbd9fbfbfbeffeccfeeedfebefffcecefffeefag225/eg10/ebffffff7fffbg17/bfbg22/bffff",
  "efffffafffffbe7fffeefffffeg15/7g14/7ff7fffbffff7bfffffbfffffff7ff7g24/bffff7bg28/effdf",
  "ffd9g24/efefebcffeedfffaebffaeffffffffdfdbdbfffbddffaffbg15/bg117/bbg11/9f9ff3ff5f73bf",
  "9ffbffdff39f1f7bbf3fffffff73bfffffdffffb9f9fffff9ff3ff3ffbfffffb9ffffbbg10/eeffefffff9",
  "febffbffffffd2fff2fffffffbbffff7baf1fff6f3d7fff9dbdff9fffffff7fff4ffe6fbd2efffff8ffcff",
  "ffff"]

/-- Packed bitset 38 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask38 : Nat := sunMask% [
  "g17/bg10/7g25/7fffff7ffffbfffffbfffffb7g10/bg41/dg29/dg11/dg17/dg23/dfffffffbg22/7fff3",
  "fffffbfffff3fffffff7fff7f7g11/dbffbf7fff3ffbg20/bg38/bffbff3ffbg56/bg15/b5ffff7dfff9bf",
  "ffffbffff3fffffbbdfff3f77fffbffffbf57g20/bg19/dfffbdg119/bg13/bffd9fbffbfffffffdbffb9g",
  "19/bfffbg10/bffffffffbg140/7fffffddffffd1g13/7fff5f3fff9ffff7ffffff9ffffdffbfffbg55/7g",
  "11/bfffffbfffff3fffffbfffff7fffffbfffffbg17/bg11/bg29/7ff5g53/dg43/dg35/7fffff5fffffdg",
  "11/77g22/dg12/bfffffffffbfffffbg19/7g11/bfffbf3fffbfffffffbfffb77fffffbfffbg143/3fffff",
  "ffbfffbfffffbfbffffffff7g20/bfffbg10/77fbfffbg25/bffffdfffbbg22/bbffffbbg11/bfffffbfff",
  "fdffbfffbffffdffffffffbg14/bg248/bg17/bg35/bfffffbg28/7g17/7fffbfffffbfffffbfffffff7g3",
  "3/bg66/bdffffdfffffbg12/dfffdbffffddfffffbg148/dfffffff77g16/7fff7fffffff77g14/dfffffd",
  "fffff7g50/7fff7g13/7fffdfffffff7fffddffffdfffffff7fff5g24/"]

/-- Packed bitset 39 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask39 : Nat := sunMask% [
  "g131/dg29/dg29/dg23/dfffffffbg22/7fff3fffffbfffff7fffffff7g18/bffbf7fff3ffbg20/bg120/b",
  "5ffff7dffffbg10/7ffffffbffff7f57fffbffffff57g165/bg13/bffdbfbffbg32/bfffbg10/bg145/5ff",
  "f7fffffddfbffd5g12/d7fff5f3ffffffff7fffffffdfffdffbfffbg166/5g30/7g16/dfffff57g139/bff",
  "fffffffbg25/7fffffffffbfffffff3g11/bffff77fffffbg147/3g17/bg10/7g24/bg10/77g31/bffffdf",
  "ffbbg22/bbg16/bbg10/dffbfffbg28/bg248/bg17/bg35/bg34/7g17/7fffbfffffbg13/7g27/bg37/dff",
  "fdbg30/dffffdfffffbg16/dfffffddg154/dff7ff7f77g16/7g11/77g20/dg42/bfffffbfffffff3fff3g",
  "13/7fff1fffff3ffffffdbfffdfffffff7fff5g24/"]

/-- Packed bitset 40 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask40 : Nat := sunMask% [
  "g133/7g59/7g54/df3ffff3bfffff3fffffff7ff77f7g12/bfbbf7ff73ffbfffffff7g11/bg14/7g18/aaf",
  "ff7affbff3bfbfefffbg23/bfffffffffafffeeefffffffffeg22/7fffffbg29/bfffbfff7f7g21/7fffff",
  "7g149/effdbfa8f9ffffffffb8fb9fffffffeg26/bffffffffbbag138/7fffffcdffffd7g13/7fff5fefff",
  "ffff77ffffffcffffffffdfdg50/ebffff7g11/af3ffeb8fffeaffff7afffff7eg12/bff77f7fff3affff2",
  "f7ffffffffeabbg22/dfefffff4g10/7g12/dg29/dfffeff7g16/eg342/3fffff9fbffebff9ffffbf3ffff",
  "df6g35/77fbbg33/efffbbg22/bfffffbbg11/bfffffafffffffffbfbffffffffeg19/bg237/bg10/bg17/",
  "bfbg33/afffffbeg27/7g26/7g14/7g69/dg25/effffffffefffffaffffag11/dbdfffffdg22/bg237/eg1",
  "1/6g19/efdfff6fff7fffdg13/7fff5ffeffff6eg15/"]

/-- Packed bitset 41 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask41 : Nat := sunMask% [
  "g133/7g23/7g92/3fffffbfffff7fffffbf7fffff7g15/bf7fff3g23/bg18/bg11/7fefffafeffbffffff7",
  "efffe3g17/bg17/7g12/effffeg12/7ffff7fffffbg24/77fffbffffff77fffffffff9g19/7g149/effdbf",
  "efffag10/ddfffffffeg15/bg29/dg42/eg41/7g11/eg33/7fffffcdffffc7g13/7fff5fefffffeff7g11/",
  "dfffffdg24/dg142/5g23/dffffff7g16/dfffff77g17/eg347/3g11/bfffffbg10/6g24/bg10/77g36/ef",
  "ffbag22/bg18/bg11/bfffffbg28/bg236/eg65/eg34/7g41/7g69/dbg24/efffefefffeffffffbg16/dg1",
  "61/9ff7ff7ff7ffdfffffdg11/bfffffff77g14/9fffffbg44/eg11/efffeg13/7fff5fffff7f7ffffffff",
  "fdfffffff7fff5fffffff6fffffffffcffffff"]

/-- Packed bitset 42 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask42 : Nat := sunMask% [
  "g116/d7g23/7g40/d7fffff7ffffdffffff7g22/973g21/933ffff3bg16/77fff9fbg17/3fffffffffbfff",
  "fffbfffffbg12/83g10/d5ffffffffcf9fffcfffffffa7g28/93ffffddffdfb3g11/bfffff9g16/b7ffff9",
  "1fffffffff79fffffbfffffbg12/bffff9g17/9dg11/7g10/bbg20/bff9fffffffff2ffffd3g16/a6fbffe",
  "ffdffffffffd3g10/9ffbg17/9fffffffffefefffffeffffddffffffffcedfffdfffffffeg15/dfddg16/d",
  "dffffffffeffffffffdfffeeeffffffffd7d5g20/dedfffdfdg16/eg23/7ffffdffffff7f7g10/dfffffff",
  "ffef67ffff6fffffddg10/7g23/7effffccffffffffdf57g23/dffffdfffffffff97fffffff7ffbff3ffff",
  "ffffcbffffe3ffffbg11/affffffbf9fffffffff7f3fff3ffffdff7fff7f7fffbfdg14/de4g11/7g34/efe",
  "g22/dffffff7fffffefffffffffeeeg11/bg53/bg11/bg11/bg11/bg230/8648ffff6effff59ffffffff9f",
  "dfffe3g16/b77bg22/77ff9fd3ffabf6fff7fdg14/efffffffafffffbbg14/efbfffffbbfffffffffeebff",
  "efaafffffffffbfbfffbbg16/bffffffbbg17/effbfbbffffffffef7fffe7ffffffbag28/3bffff3g10/3f",
  "efff3fbffbafag116/8ff6fffff6g15/3g22/aefefffbfbffffffffd3f3fffbffff9ff3ffebfffff3fbfff",
  "efeg10/bbffffffffbffbg15/3bfffbfbbffffffffb7ffffffbbfffffffff3fbfff3bfffbfbfffbbfffff7",
  "g16/c65fffff7g40/effff8g11/dfdffffbg10/ag12/adg228/cg45/6fffffffdg17/5fffff7fffffffff7",
  "fdffffff"]

/-- Packed bitset 43 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask43 : Nat := sunMask% [
  "g141/7g41/7g10/dg29/973g21/d33g22/77fff9g19/bfffffffffbg25/a3g10/ddffffffffdf9fffcffff",
  "fffbg29/93fffffdffffb3g17/dg22/99fffffffff79fffffbfffffbg48/7g10/bg21/bffbfffffffffag2",
  "2/aeffffeffdffffffffdbg13/bg17/dg116/dffdg20/dfdfffdfdg45/dffffff7g12/dfffffffffef7g11",
  "/dg11/7g23/7g15/df5g39/97g10/bffbfffffffffbfffff3ffffbg11/bffffffffdfffffffff7fbffffff",
  "ffdffffff7g22/dg50/eg29/7g29/bg53/bg11/bg254/9668g10/d9g15/bg16/b77bg35/6g20/eg13/bg15",
  "/efbffffffbg10/ebffeffbg11/bfffbbg23/bg21/bffbg10/7fffe7ffffffbg29/3bffffbg10/3g10/bef",
  "eg116/8ff6g21/3g31/bffffffffdff7fffbfffffff3ffebg11/efeg10/bbg27/bbfffbfbbffffffffb7ff",
  "fffffbfffffffff3fbfffbbfffbfbg27/c67g46/effff8g11/dffffffbg10/ag12/edg228/cg96/"]

/-- Packed bitset 44 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask44 : Nat := sunMask% [
  "g141/7g40/d7fffff7ffffdg53/d33ffff3bg16/77g23/3g22/bg24/ddffffffffcfdfffcfffffffb7g28/",
  "b3ffffdfffdfb3g11/bg23/7ffffdbfffffffff7dg60/7g152/cedg66/dg38/deffffdg18/eg28/dg37/6f",
  "ffffddg10/7g23/7efffffcffffffffdf57g23/dg26/bg12/bffffe3ffffbg20/dfffffffff7fffff3ffff",
  "dffffff7g73/eg29/7g358/7efffff9ffffffffbfffffe3g42/77ff9ffbfffbf6g28/ag21/efbfffffbbff",
  "fffffffeebfffffafffffffffbfbfffbbg23/bg18/effbffbffffffffef7fffefffffffbbg28/bg16/3fef",
  "ffffbffbafeg141/3g40/dg11/9ffffffbg11/eg22/bg19/bfffbfbg10/7g17/7fffff7bfffbfbg35/7g40",
  "/eg16/dfdffffbg23/bg275/6fffffffdg17/5g17/dffffff"]

/-- Packed bitset 45 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask45 : Nat := sunMask% [
  "g141/7g41/7g10/dg29/df3g21/d7g23/77fff9fbg53/abg10/dfffffffffdg43/dbg52/d9fffffffff7ff",
  "ffffbfffffbg12/bffff9g30/7g10/bbg23/9fffffffff2g22/a7ffffeffdffffffffd3g10/bg20/9g116/",
  "dfddg20/deffffffdg45/dffffffff7g10/dfffffffffef77g10/ddg34/7effffccffffffffdfdg39/dg11",
  "/bffbffffffffdbfffff7ffffbg11/bffffffbf9g11/bffffffffdffffff7fffffbg16/dg50/eg29/7g350",
  "/df69g11/9ffffffffdffffff3g16/b77bg33/bf7fff7fdg14/eg31/bffffffbfffffffffeebffefaag40/",
  "bbg20/bffbg22/bg30/bg15/bfffffffbffbefag116/cff6g21/3g22/aeg16/dff7ffffffff9ff3fffbfff",
  "ff3fffffffeg10/bbg27/bbfffbfbbffffffffb7ffffffbbfffffffff3fbffffffffbfbffffbfffff7g16/",
  "ef7g46/eg277/cg45/6g41/7fdffffff"]

/-- Packed bitset 46 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask46 : Nat := sunMask% [
  "g141/7g40/d7g10/dg61/bg17/7g23/bg57/dfffffdfffffffbg29/bbg23/bg29/bfffffffff7g49/dg11/",
  "7g152/deg12/eg36/dg56/deffffdg47/dg44/dg34/7efffffcffffffffdf5g24/dffffdg21/bffbffffff",
  "ffdbfffff3ffffbg20/9fffffffff7f3ffffffffdff7fffffffffbg67/eg29/7g17/eg347/9ffffffffdff",
  "ffff3g46/9ff3fffbf7fff7fdg46/bfffffbbfffffffffeebfffffag16/bg16/bffffffbg21/bffbg15/7f",
  "fffffbg29/bbg15/bfefffffbffbafeg141/3g23/eg16/d3g10/9ffffffbg11/efeg39/3ffffbg30/3g10/",
  "bffffffbfffff7g65/eg47/bg275/6g25/dg15/7fdffffff"]

/-- Packed bitset 47 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask47 : Nat := sunMask% [
  "g141/7g41/7fffff7g54/dfffd31ffff39fffff1ffff79ffff7g16/d7dffff71g22/bg24/9fffffdfffffd",
  "fffffbfffff9fffff8g17/bg17/bg36/3fffffbfffff7fff3g17/7fffff7g11/3f3fff7fffffffdg11/5g1",
  "48/dfffaeg10/8fd8g14/bbffffbbfbg11/dfffffffffaffffdffdg38/9affffd3ffffbg23/b3g11/7ffff",
  "9g11/befffffbg18/7fffffddffffd7ffff7fffffffffdf55fff7fffff77efffffcfff777ffdf57g23/dff",
  "efeg30/7ffffffffe7ffffcffffff7g10/effdfffffffff7f7fff7ffffcff7ffffffffefffffeg23/dffff",
  "ffff7g29/eg17/7fffff7ffeff7ffffffffeffeffeg343/72fffff9ffffefff9fdfffe3ffffcf4g21/bf73",
  "g10/77ff8fd7fffaf5fffefeg22/3bg11/7ffeeffffefbfffef23fffffffff62bfffffafff333fff7f7fff",
  "737ffef7fffffffffeeffffffbg18/6ffbffbffffffffef7fffe7ffffefbbg14/abfafff333fff7g25/aff",
  "babeg17/bfffffdg23/ag17/eg29/dfffffafffffeg20/9g12/3g10/dffffffbfffff7g16/d7g10/8fffff",
  "fbffffdfffffeg23/bg18/7ffffbg23/b7fffff7fffff7ffffbg37/3bg29/bfff6cffff62bfffffbffffff",
  "ffdfdfffff1fff8fbg16/bbg129/bf9fffff5fffbf9fffdfdfffdf1fffffbfffffffffbg11/df5fffff9ff",
  "fdf3fffffffff9fffffbg54/efffff6fefffffdfff7g13/5g15/efcffffff"]

/-- Packed bitset 48 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask48 : Nat := sunMask% [
  "g141/7g47/7g59/3fffff3bg16/7g24/3g22/bg24/dg23/bfffff9g35/bg36/7fffffbfffffffff3g49/dg",
  "164/aeg13/bg45/affffdffdg38/9affffd3ffffbg41/9g11/befffffbg18/7fffffddg22/77g10/7eg14/",
  "dfdg24/dg44/e7g41/7ffffcg11/eg29/dg38/eg29/7g11/eg346/7ffffff9ffffffff9fffffe3ffffff6g",
  "35/77ff8fdffffafffffefeg22/bg15/eeffffefbfffffbbg11/bg26/eg11/eeffffffbg237/9g12/3g17/",
  "bfffff7g16/dg18/bffffdg48/7g41/7g42/bg34/efffffebg15/dfdfffff9fffffbg16/bbg268/efffff6",
  "feg23/5g15/efeffffff"]

/-- Packed bitset 49 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask49 : Nat := sunMask% [
  "g256/bfffff7fffffbg29/3g65/bg11/ag35/bg36/3fffffbfffffffffbg35/bfbg11/dg160/dfffeeg10/",
  "efddg21/bfbg11/dfffffffffaffffdffdg38/dbfffffbg29/bg16/dg12/efffffbg18/7ffffffdffffd7g",
  "16/55g10/7eg14/dfdg24/dg92/dg41/dg38/eg23/7ffeg11/effeffeg343/72fffffbffffeg10/bffffff",
  "6g24/bg10/77fffffffffafffffefeg22/7bg11/7ffeeffffffbfffefe7g10/3bfffffffffbfbg14/ef7ff",
  "fffffffeeffffffbg237/dg12/bg17/bg22/dg23/dfffffeg128/bg33/ecffffeabg14/dfdfffffbfffcg1",
  "8/bbg137/5g11/dg11/bg21/dfdfffffbfffff3fffffffffdg92/5g24/"]

/-- Packed bitset 50 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask50 : Nat := sunMask% [
  "g141/7g41/7g72/bg41/3g77/9g72/7fffffbfffffffff7g23/7g25/dg11/7g152/eeg49/dfffffffffeg4",
  "6/9affffdbffffbg41/9g37/7ffffffdg23/7g10/7efffffcffffffffdf57g23/dffeg42/7g35/7f7fffff",
  "fffdg80/eg41/eg346/7g15/9ffffff3ffffffeg35/7fff9fdffffag54/bfffffbbfffffffffeabfffffag",
  "16/bg23/bg18/effbffbffffffffeffffff7ffffffbbg14/bbfag35/affbag143/3g17/bfffff7g16/d7g1",
  "0/9ffffffbg10/eg42/7ffffbg30/7g10/bg37/7g34/eeffffeag23/3fffffbg16/bg275/7fffffffdg17/",
  "5g24/"]

/-- Packed bitset 51 in the quad geo2r11neg z certificate. -/
noncomputable def certificateQuadGeo2R11NegZMask51 : Nat := sunMask% [
  "g262/7fffffbg29/3g77/8g35/bg36/7fffffbg59/dg11/7g152/eeg49/dfffffffffeffffdffdg38/dbff",
  "fffbg46/dg12/eg24/7ffffffdg22/77g10/7eg14/dfdg24/dffeg89/dg41/dg38/eg23/7ffeg11/effeff",
  "eg343/7g15/dffffffbffffff6g35/7fffcffffffefffffeg24/7g15/eeffffffbfffffe7g10/3bg38/eef",
  "fffffbg132/dg104/dg12/bg17/bg41/bg10/eg162/eeffffebg23/bfffeg18/bbg149/dfffff7fffffbg2",
  "3/dfffffbfffff3g102/5g24/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R11NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R11NegZMask3
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R11NegZMask4
private noncomputable def m8 : Nat := certificateQuadGeo2R11NegZMask5
private noncomputable def m9 : Nat := certificateQuadGeo2R11NegZMask6
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R11NegZMask7
private noncomputable def m13 : Nat := (sunMask% ["g2592/"])
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R11NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo2R11NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R11NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R11NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R11NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R11NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R11NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R11NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R11NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo2R11NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo2R11NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo2R11NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo2R11NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo2R11NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R11NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R11NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R11NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R11NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R11NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R11NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R11NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R11NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R11NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo2R11NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo2R11NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo2R11NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo2R11NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo2R11NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo2R11NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo2R11NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo2R11NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo2R11NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo2R11NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo2R11NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo2R11NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo2R11NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo2R11NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo2R11NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo2R11NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo2R11NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo2R11NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo2R11NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo2R11NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo2R11NegZMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [70285, 22270, 6829, 39813, 29127, 135853, 101935, 39895, 200, 40778, 44236, 44457, 41992,
    225230, 167191, 50515, 169965, 72401, 29464, 17253, 95948, 120330, 29576, 33988, 63944, 44285,
    78733, 43427, 552, 184167, 80734, 238667, 141781, 7438, 60747, 118298, 51342, 34113, 24291,
    18361, 222462, 141802, 17528, 84367, 1037, 128636, 107024, 91579, 156587, 51075, 59958, 51090,
    1016, 95988, 33759, 91646, 1134, 70931, 65885, 87652, 17771, 45113, 112379, 45137, 7491,
    25358, 96415, 134133, 60108, 51176, 84395, 43483, 51115, 18326, 188660, 179226, 180170,
    101692, 73126, 233185, 128601, 45248, 81501, 17720, 81467, 96227, 91684, 141840, 31559, 77170,
    96252, 157252, 160354, 128908, 77029, 109226, 175559, 61062, 51880, 141747, 34596, 184449,
    129823, 9630, 119539, 60382, 127751, 60399, 121813, 1918, 255995, 117620, 157421, 8755, 1983,
    136601, 9133, 61452, 125496, 3680, 141861, 43656, 19200, 42619, 105946, 24654, 145563, 137486,
    35009, 46696, 150290, 81667, 2752, 213278, 91958, 113342, 92007, 66743, 38843, 152171, 51584,
    151876, 39038, 96442, 125654, 96450, 129542, 89852, 136565, 64374, 151838, 182257, 170472,
    151527, 25844, 53634, 146542, 52590, 33798, 96590, 33809, 96309, 35435, 107789, 130022, 92707,
    28238, 2395, 11877, 142310, 93274, 146989, 42676, 180968, 53911, 26211, 3830, 68167, 141967,
    164817, 82004, 160468, 168728, 192619, 136835, 71289, 3486, 2497, 159096, 115756, 222685,
    142009, 203160, 136351, 136367, 11613, 142026, 121102, 42114, 77115, 10713, 47680, 20483,
    142156, 86622, 138586, 52657, 73436, 134548, 32522, 79814, 115711, 120059, 86085, 68654,
    117872, 72526, 96726, 96742, 35529, 233245, 127872, 130319, 44047, 107806, 142326, 142181,
    54039, 137638, 119935, 85106, 122033, 198913, 54175, 200242, 64549, 26907, 121575, 67042,
    134805, 202052, 61231, 82500, 121590, 203926, 28258, 216331, 190148, 142262, 53413, 102628,
    173229, 82126, 26350, 108083, 26352, 32369, 142073, 129909, 25832, 134358, 85718, 47409,
    78094, 66880, 194248, 41281, 53873, 176740, 115619, 167896, 100853, 60613, 169100, 118364,
    127991, 87489, 93136, 117936, 205592, 109615, 115840, 176942, 54649, 134918, 142447, 12244,
    205601, 176994, 263928, 62295, 141427, 261659, 142490, 249883, 130584, 142496, 67136, 54950,
    116144, 116161, 260194, 69727, 109770, 181072, 135061, 265314, 62345, 109819, 190494, 142601,
    142611, 136422, 130694, 128032, 228893, 155176, 135077, 163483, 109977, 257047, 142751,
    142764, 177227, 180561, 142778, 249467, 217620, 142844, 142880, 245627, 148222, 142938,
    152542, 126060, 142970, 130873, 135185, 202220, 255886, 122624, 127223, 142997, 184081,
    219457, 151619, 165459, 143017, 261373, 183129, 129068, 143051, 122710, 200338, 143081,
    127011, 143123, 131032, 143145, 180616, 143194, 143209, 13574, 116447, 110379, 116522, 120202,
    139132, 140734, 143280, 143301, 173266, 255726, 143322, 32827, 143370, 224503, 145938, 135237,
    143381, 143401, 62613, 143417, 93611, 143429, 131366, 147099, 241474, 183624, 78240, 143491,
    179579, 48112, 106172, 48196, 143546, 143621, 168174, 209853, 143644, 13995, 143668, 48319,
    72019, 158077, 143738, 257954, 143813, 207960, 244642, 143840, 143884, 122992, 143909, 136451,
    143920, 29049, 14242, 100611, 176557, 167560, 128694, 153278, 165934, 135388, 241703, 14301,
    144026, 144047, 127263, 144067, 37218, 79394, 139363, 242369, 254380, 99971, 265743, 144096,
    161336, 144115, 255922, 136464, 120240, 212887, 129115, 256050, 180659, 242679, 196228]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [128282, 144793, 213924, 95122, 135609, 49485, 76109, 166530, 133045, 63440, 101514, 241742,
    102040, 199799, 214052, 137337, 144901, 49706, 144924, 231139, 144944, 254119, 49813, 144972,
    95266, 166672, 111847, 111859, 147277, 235411, 67789, 126587, 145023, 145029, 40845, 249832,
    67798, 126596, 135749, 249991, 245828, 98726, 101916, 68564, 128524, 166770, 256098, 101580,
    97816, 133645, 16372, 256126, 145180, 249388, 147284, 256129, 162004, 145215, 91275, 245730,
    145232, 242172, 58610, 58640, 87581, 145257, 133773, 85556, 234360, 228830, 129235, 254243,
    192097, 256152, 172602, 187153, 242209, 95691, 101606, 145413, 99218, 135836, 178231, 222106,
    23950, 85659, 145439, 105796, 50260]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6792]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6792]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63761, 27930, 22218, 6832, 118218, 100718, 24055, 178301, 117523, 50403, 7004, 22785, 50313,
    16972, 27936, 25125, 22601, 163657, 97631, 137408, 87394, 65011, 184571, 70638, 59392, 127408,
    33610, 120512, 29207, 22725, 129312, 63865, 59466, 22613, 59292, 7741, 25560, 17097, 7457,
    29495, 96007, 7540, 140292, 22770, 145462, 33684, 118992, 225266, 50857, 50881, 247341,
    112847, 117567, 91791, 23019, 68844, 29481, 22756, 22637, 200657, 70966, 17381, 102136, 42430,
    233156, 146793, 40304, 1362, 89691, 59572, 91730, 23214, 91820, 102158, 34408, 128778, 95887,
    1157, 38624, 168830, 33775, 91705, 28109, 125002, 28022, 117573, 106387, 22992, 8085, 9725,
    84509, 50572, 141207, 64129, 91615, 72935, 189226, 136812, 119861, 102309, 113629, 28608,
    1042, 91868, 112340, 18060, 87436, 69101, 113589, 51922, 1876, 206423, 146843, 134494, 19065,
    121407, 60562, 11170, 28253, 209588, 10478, 45004, 70748, 7978, 97541, 127154, 17825, 51265,
    180770, 121740, 114313, 121145, 164312, 113203, 121253, 192324, 61482, 19188, 96419, 61053,
    51840, 52538, 46087, 102721, 98327, 115548, 92722, 99621, 33852, 2452, 71536, 26770, 146995,
    92482, 53022, 20299, 26836, 130229, 190126, 218411, 117919, 187889, 10514, 92993, 35620,
    114230, 119027, 129763, 145739, 68080, 51399, 120397, 64176, 103027, 117737, 112469, 2084,
    129859, 8785, 129880, 98024, 175774, 137573, 19294, 26127, 119890, 29257, 101109, 65472,
    224429, 78961, 77348, 3087, 98044, 93212, 35780, 96335, 146944, 66472, 99036, 214830, 134769,
    215857, 164795, 19334, 101217, 200974, 53830, 145593, 82372, 47606, 29276, 11937, 66570,
    61958, 101263, 163426, 106446, 151233, 52347, 71327, 96897, 198759, 109467, 115775, 216283,
    88027, 53426, 93129, 233005, 157524, 114643, 184190, 55011, 251151, 130636, 256178, 130732,
    145816, 147065, 261923, 165329, 214974, 12833, 110047, 147072, 68220, 142852, 122607, 152579,
    148328, 120172, 204339, 256263, 101766, 188088, 100223, 195131, 93721, 171472, 103893, 110717,
    72598, 265876, 221705, 146031, 32885, 168767, 94095, 37362, 243118, 147228, 133058, 250688,
    28339, 232648, 186903, 182017, 199917, 137371, 49766, 106320, 146234, 166712, 23850, 79567,
    264717, 241006, 249970, 39594, 221209, 146270, 196705, 192001, 149037, 239604, 249400, 192140,
    234006, 126685, 244836, 241153, 231699, 59000]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 33527, 6800, 50287, 44122, 33545, 136255, 17111, 38536, 70318, 72433, 7353, 59828, 118700,
    30893, 79716, 43411, 50741, 65901, 115024, 167837, 471, 179101, 119817, 63922, 59359, 90900,
    98997, 25608, 51552, 138321, 26746, 50495, 192257, 86196, 7261, 193056, 183207, 163681, 29232,
    53657, 93191, 211275, 47013, 109434, 68673, 119951, 219448, 247851, 128086, 146865, 55897,
    110561, 146880, 104046]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6792]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [6800, 67955, 33545, 25028, 63749, 33945, 109, 64968, 95797, 28402, 158446, 22464, 70318, 25175,
    167815, 72433, 8075, 7070, 164002, 179170, 167851, 97923, 115024, 50340, 471, 95964, 31353,
    84478, 43411, 98997, 47268, 184664, 124933, 236644, 7261, 179101, 68018, 43951, 78689, 34454,
    3699, 32128, 92357, 93154, 63922, 59359, 1147, 146914, 183207, 22908, 29232, 78387, 125140,
    40664, 159807, 92623, 211275, 26746, 99589, 73959, 254782, 71727, 162790, 231193, 237626,
    110427, 55897, 110561, 104046, 124316]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [44122, 95797, 109, 136255, 50340, 120534, 22458, 28402, 70318, 72651, 30893, 22713, 25175,
    29377, 167837, 38891, 97923, 44328, 471, 59408, 59828, 120807, 43411, 73096, 7070, 167851,
    28559, 18252, 7261, 84478, 203408, 96869, 59359, 95964, 78009, 146914, 43951, 193056, 118250,
    200680, 155694, 46683, 51615, 93189, 211275, 134603, 52900, 63922, 96056, 8142, 98997, 125100,
    136297, 29232, 60446, 176814, 26136, 232906, 3097, 99589, 92456, 41300, 79064, 3342, 23113,
    92862, 254782, 24736, 127712, 195451, 47696, 136956, 205794, 219556, 243486, 13981, 237305,
    252057, 135660, 221190, 240814, 49734, 133490, 251697, 230633, 146336, 220740, 126646, 124696]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63761, 44122, 100718, 178301, 136255, 59317, 28402, 117523, 50313, 22468, 120534, 22713, 28386,
    31199, 29377, 22458, 65011, 184571, 167837, 44374, 59408, 127408, 63865, 59828, 1300, 32064,
    44396, 7102, 22756, 46392, 120807, 118992, 127397, 50688, 70966, 118234, 24545, 51221, 17789,
    112340, 50881, 44547, 532, 44597, 117567, 86240, 189822, 25560, 91868, 91526, 146914, 222610,
    134096, 44328, 140292, 25421, 127381, 125002, 65196, 91791, 128778, 42045, 45004, 7461, 18075,
    59572, 134208, 200680, 8039, 140309, 150487, 129280, 78009, 50928, 193056, 69101, 23225,
    102158, 84804, 28022, 89733, 192494, 214804, 121409, 1157, 119687, 91705, 106387, 125193,
    25771, 113203, 203444, 46087, 84566, 113629, 183217, 170068, 33775, 34372, 73292, 121147,
    136591, 136812, 121230, 183250, 176814, 23320, 8989, 47514, 46983, 134603, 41300, 10427,
    187889, 10478, 41585, 24803, 95964, 125100, 145628, 127737, 198557, 52007, 172888, 45359,
    137569, 46117, 60562, 96520, 230405, 66866, 205562, 93191, 200958, 96335, 246355, 28222,
    26761, 28253, 113434, 121976, 145593, 79068, 127632, 35510, 159127, 128960, 92825, 92862,
    173095, 92482, 118741, 85050, 134611, 129697, 190283, 216283, 118814, 10514, 127712, 119027,
    145711, 192644, 165076, 145739, 195451, 130159, 39308, 88045, 68811, 68844, 73249, 121757,
    136297, 127818, 141370, 98024, 138135, 102721, 182306, 119890, 232906, 101109, 9952, 65472,
    185301, 3087, 98044, 72499, 102416, 26166, 92703, 99036, 215857, 99615, 121952, 90004, 82372,
    46267, 121496, 163421, 183320, 35540, 19366, 172975, 29276, 11937, 130214, 20299, 234541,
    96869, 3946, 61958, 117911, 101263, 106446, 221412, 175954, 209569, 128869, 87473, 138284,
    88027, 85760, 26321, 121702, 82158, 47696, 236685, 205794, 160510, 82929, 256164, 136409,
    55062, 256178, 248722, 207570, 147065, 251431, 242049, 110020, 177213, 126030, 145852, 142852,
    208911, 165395, 152579, 145862, 13229, 83426, 85934, 120172, 74958, 195911, 83585, 141535,
    153000, 55895, 192879, 246220, 200395, 163155, 158061, 216940, 235346, 137130, 43062, 93961,
    247925, 168767, 250886, 252057, 70516, 227215, 161133, 104101, 244343, 253221, 111057, 14444,
    216945, 194647, 213962, 133295, 140913, 135660, 146220, 49734, 76310, 79567, 95392, 124316,
    249970, 39594, 76461, 95557, 133628, 251697, 239699, 192001, 237352, 146336, 201662, 146406,
    65748, 133804, 162052, 201553, 187212, 192140, 151073, 126685, 244836, 126762, 124768, 238515,
    230649]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [6792]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6792]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [95797, 22218, 109, 118218, 22785, 68787, 97631, 22601, 24055, 25175, 50340, 42002, 16972,
    30893, 7004, 87394, 29207, 163657, 72651, 22613, 120512, 27936, 59392, 102083, 59177, 25125,
    293, 17097, 50857, 70638, 59277, 7741, 38891, 45196, 28559, 29481, 18060, 112847, 91615,
    97923, 8085, 34408, 40549, 9725, 137408, 45052, 43411, 50787, 25574, 72935, 22992, 73096,
    40304, 1362, 24234, 43951, 91730, 117573, 129514, 2452, 96007, 7978, 38624, 34351, 102136,
    155694, 2735, 115298, 103027, 129880, 127594, 102309, 121407, 115548, 99621, 73947, 3843,
    26770, 26836, 40129, 10453, 7070, 70748, 50572, 168830, 89691, 69399, 200657, 17381, 51399,
    189224, 29232, 1876, 117737, 19065, 121253, 192324, 61482, 169501, 84702, 46683, 81788, 77348,
    3097, 66472, 99589, 53830, 92456, 40102, 3342, 10204, 245079, 52900, 146995, 237268, 151233,
    217414, 109467, 254782, 129763, 127188, 103310, 232073, 165320, 219556, 243486, 181408,
    131428, 171472, 110717, 214524, 204775, 94095, 75426, 186903, 182017, 133490, 187006, 221209,
    89141, 239604, 220740, 249400, 126646, 237512]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [6792]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6792]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, -1, -2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [70285, 63761, 6829, 100718, 95797, 29127, 28402, 117523, 105, 22785, 50340, 200, 176242, 7139,
    27936, 25131, 16972, 25175, 120512, 127408, 65011, 22609, 254, 184571, 7070, 95948, 72651,
    85838, 169965, 22458, 43427, 63946, 28559, 140263, 189746, 150487, 95887, 18242, 91868, 7195,
    120547, 129280, 239198, 120613, 118992, 533, 127433, 552, 170046, 43411, 43483, 17455, 17471,
    17381, 95964, 120787, 59572, 145483, 128778, 96415, 112340, 119687, 113179, 96227, 118234,
    124933, 91791, 97923, 23225, 102158, 69122, 8342, 120845, 129312, 7581, 28022, 106387, 69101,
    105879, 40304, 25915, 69399, 51399, 17720, 91705, 78622, 59677, 17825, 8142, 115040, 146914,
    34372, 155694, 45113, 50881, 22756, 125002, 50572, 1157, 102136, 115136, 92262, 8599, 86265,
    127594, 38676, 84566, 26062, 184868, 129514, 119539, 47268, 10852, 1969, 60446, 24600, 141863,
    97584, 98026, 169501, 96419, 101712, 127605, 19237, 46683, 101023, 184802, 25745, 79873,
    129561, 42194, 121120, 29232, 117739, 101702, 25771, 19065, 100806, 129859, 172888, 8821,
    127818, 130262, 192324, 134670, 108548, 145561, 69467, 183564, 47314, 129823, 2735, 121747,
    198557, 129830, 91958, 134494, 8785, 121253, 3699, 84702, 90765, 101148, 93189, 11837, 96597,
    211275, 119552, 130022, 115715, 96710, 73947, 35044, 109332, 127632, 92805, 167387, 10204,
    109373, 127856, 130326, 159037, 52963, 96869, 10309, 126969, 20397, 10478, 10486, 130112,
    115649, 119027, 28262, 118351, 10713, 192644, 85760, 129763, 121740, 129644, 115507, 129909,
    26136, 81788, 29257, 129946, 73568, 206865, 92624, 77348, 3097, 98044, 115413, 150370, 129663,
    80987, 96309, 96634, 28238, 11170, 136900, 118519, 134769, 164795, 92456, 96726, 115561,
    127648, 159127, 53911, 26211, 68167, 29866, 3843, 130319, 175329, 11937, 107806, 101237,
    53022, 44013, 130229, 98824, 117919, 54076, 93317, 106446, 96886, 149467, 119042, 127177,
    254782, 24736, 176290, 122136, 67085, 118364, 44068, 130159, 82158, 29818, 82171, 176726,
    185301, 3087, 65511, 98327, 96335, 28218, 26765, 215857, 101217, 99615, 11320, 29276, 20299,
    3950, 122326, 129697, 102573, 71620, 115773, 91314, 128886, 24803, 121702, 88045, 92543,
    246337, 71362, 205594, 130341, 142443, 157524, 232274, 185499, 85224, 130480, 176994, 103310,
    254834, 4204, 116053, 116114, 130572, 260481, 125898, 130618, 188052, 229896, 177111, 130732,
    229399, 154845, 171085, 110020, 126022, 202220, 171192, 245803, 65633, 62383, 184103, 193159,
    130897, 114714, 145862, 130938, 200338, 122733, 223847, 130989, 120186, 74958, 110299, 152850,
    131093, 110379, 233364, 180365, 107623, 93532, 255726, 239288, 224511, 145938, 5203, 131306,
    131366, 229976, 215243, 131434, 131443, 93711, 77716, 143517, 101306, 68269, 171472, 48196,
    241842, 101331, 72598, 251462, 48319, 186251, 200826, 255393, 143750, 110833, 104054, 131535,
    43137, 122944, 30385, 165848, 143920, 21334, 239953, 131584, 176557, 75260, 161133, 131642,
    241703, 131669, 144093, 94095, 176077, 131706, 131717, 240612, 126286, 94108, 255748, 261551,
    98048, 48456, 224798, 56561, 5660, 123455, 75426, 132986, 213924, 175469, 88924, 99208,
    176109, 205239, 101530, 28339, 133257, 133295, 220929, 223347, 232648, 251567, 240814, 133423,
    49777, 133471, 33391, 133484, 133500, 126555, 37909, 23850, 187006, 49887, 126587, 105416,
    249830, 67806, 255800, 95445, 98726, 133520, 133589, 196705, 67854, 133663, 133695, 263393,
    178994, 183528, 38125, 178214, 248057, 232011]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [124425, 133733, 220740, 133823, 228830, 162052, 133850, 129235, 256152, 237512, 253319, 133893,
    133914, 133950, 133955, 124640, 90862, 33516, 16745, 208738, 134042]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [32, 39806, 22218, 6832, 25028, 188247, 97631, 22464, 65796, 158446, 50313, 31763, 24055,
    135853, 22601, 59144, 115024, 17132, 41992, 42002, 167815, 17158, 22725, 63865, 164002, 59292,
    29207, 29464, 178301, 40778, 33988, 78733, 59359, 59277, 7261, 167851, 17097, 59177, 84478,
    43913, 101692, 34454, 225230, 135887, 112847, 91615, 91730, 136751, 23019, 59958, 112946,
    64129, 22774, 69083, 184664, 233156, 80734, 60108, 87652, 60747, 51342, 96007, 7457, 18060,
    17753, 7491, 84367, 196897, 43951, 17840, 33674, 70866, 45004, 68844, 38624, 33684, 141207,
    127154, 118250, 8022, 98997, 128601, 9291, 46087, 46720, 113629, 59971, 174482, 1037, 1134,
    134135, 64298, 114315, 71433, 176706, 118741, 50946, 68080, 66286, 33775, 89691, 187714,
    125441, 121145, 136812, 66397, 92277, 109226, 19294, 60562, 53634, 146542, 71457, 138586,
    78961, 11061, 107952, 93212, 115548, 93274, 99621, 180968, 82372, 146995, 66579, 102628,
    195451, 60206, 100174, 25902, 86196, 33759, 141747, 97541, 168830, 79860, 73292, 141848,
    64176, 169046, 103027, 1918, 192494, 9133, 125544, 92032, 38843, 137569, 40664, 102721, 26127,
    93154, 136789, 30036, 32272, 224429, 3042, 136872, 11081, 194248, 146944, 26746, 99036,
    136671, 92722, 168059, 42676, 33852, 127899, 11348, 69345, 85110, 195425, 122033, 237268,
    122351, 52347, 88027, 96380, 128818, 68673, 109191, 93144, 136956, 88362, 198574, 150102,
    135061, 82865, 12516, 109977, 142872, 137027, 120172, 83495, 62582, 110427, 116520, 118055,
    147433, 201812, 100223, 93659, 139252, 55984, 75172, 93721, 241630, 246220, 255975, 265876,
    72042, 173796, 29049, 237320, 211645, 161336, 242679, 15640, 218153, 250328, 91216, 256093,
    199917, 16010, 39594, 97781, 33433, 146270, 101580, 58335, 95641, 149037, 256129, 50116]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39813, 33945, 67955, 22310, 187309, 64968, 6800, 70318, 22270, 25107, 101935, 31271, 72380,
    44236, 44457, 137408, 180723, 63922, 44548, 17253, 70638, 1016, 17528, 68018, 68051, 77029,
    471, 59637, 1042, 91646, 31353, 7673, 84635, 183207, 32088, 84509, 1362, 1147, 50787, 65885,
    233204, 157421, 206423, 113203, 125140, 92357, 10922, 92623, 33809, 19334, 52832, 40102,
    31728, 71536, 32369, 71727, 162790, 13981, 133058, 145029, 95466, 245782, 95612]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39813, 33945, 44122, 64968, 70318, 22270, 185, 101935, 44236, 25574, 44457, 1296, 187731,
    27985, 134448, 19109, 137408, 17253, 59408, 212451, 1016, 120869, 65885, 59637, 91646, 51075,
    206423, 92007, 77029, 40102, 96848, 44285, 84509, 1362, 28109, 31559, 121813, 255995, 157252,
    200733, 113203, 3680, 9725, 176814, 35009, 51584, 61062, 10922, 92623, 33809, 142310, 19334,
    53873, 54039, 134611, 243486, 143546, 13981, 143668, 237305, 37362, 243118, 133058, 145029,
    175001, 146336]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [33529, 33945, 39813, 67955, 187309, 64968, 6800, 169380, 22310, 22573, 22343, 40425, 31271,
    72380, 180723, 72636, 44226, 64006, 137408, 96214, 120877, 187735, 59361, 84635, 233204,
    134448, 212451, 31353, 245561, 17528, 32088, 32150, 35009, 96848, 17116, 44285, 7754, 23173,
    59637, 91642, 25939, 17861, 90913, 2928, 92357, 10922, 92623, 33809, 92684, 69218, 134597,
    248439, 31728, 99649, 11978, 237626, 243486, 93685, 65741, 133058, 95466, 245782, 95612]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33529, 50276, 64968, 33974, 169380, 22343, 22573, 31271, 40425, 25377, 7781, 120869, 72636,
    17116, 17253, 63810, 96214, 84635, 187735, 118298, 27985, 34041, 136069, 81162, 134448, 19109,
    212451, 1296, 65885, 17861, 68051, 32088, 35009, 96848, 68811, 44971, 198733, 45351, 151921,
    92357, 10922, 165011, 47495, 69218, 35475, 31742, 54039, 11978, 198662, 243643, 243486,
    241602, 237305, 33321, 135660, 234460, 175001, 95612]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [39806, 33529, 22343, 44122, 22218, 23961, 28887, 50313, 40778, 22464, 135853, 17116, 178301,
    120511, 127366, 120534, 31271, 65796, 102083, 212451, 63865, 44396, 59144, 17253, 293, 24035,
    59277, 221320, 25574, 42002, 25377, 97851, 140292, 84367, 34255, 127397, 225230, 187731, 1279,
    134208, 120629, 134198, 128601, 68844, 7491, 27985, 134096, 219105, 95988, 96007, 80734,
    117569, 78733, 113629, 45004, 91646, 120869, 198733, 68787, 1300, 81501, 89691, 134133, 59822,
    25631, 35009, 46720, 7102, 60747, 33775, 18075, 121145, 1918, 134448, 134300, 38843, 46087,
    53157, 216283, 175954, 128869, 122182, 102628, 118298, 101939, 68811, 1037, 70931, 66679,
    115298, 167876, 117744, 136812, 45351, 176706, 152171, 109226, 51584, 138135, 80926, 9423,
    30036, 194225, 52242, 3208, 46983, 180968, 118741, 134611, 11543, 10453, 12004, 190283, 82500,
    32689, 96380, 195451, 73292, 141840, 180552, 200733, 176814, 122297, 81628, 137569, 51880,
    180276, 19294, 140374, 11808, 134710, 46117, 53634, 146542, 138586, 66866, 205562, 32272,
    134720, 96590, 198903, 99036, 121468, 82372, 245079, 96848, 107336, 69345, 54039, 195425,
    19435, 237268, 82478, 10514, 35610, 202052, 127509, 117929, 236685, 134918, 231313, 88362,
    135061, 109799, 12516, 232073, 128025, 163483, 209949, 165395, 135185, 122710, 90816, 236435,
    243486, 139138, 118055, 165671, 257863, 145953, 100223, 93721, 122890, 255091, 14171, 123020,
    247925, 29049, 199371, 14284, 104101, 135392, 56515, 135430, 107694, 99971, 216945, 48628,
    242679, 15640, 95132, 15720, 33321, 135660, 135685, 57975, 241808, 250349, 39594, 133713,
    128566, 192093, 192111, 192140, 247264, 222088, 50116]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 39813, 136255, 29207, 41992, 44457, 44285, 22601, 42045, 158446, 44236, 17097, 22270,
    101935, 17158, 31763, 59177, 91615, 101692, 44328, 167851, 135887, 33988, 18060, 65885,
    233156, 24055, 51115, 85666, 51075, 196897, 121813, 113203, 114363, 188247, 59408, 66286,
    32064, 7457, 29481, 84478, 127154, 87652, 136565, 9133, 92007, 142310, 92482, 68080, 1016,
    141747, 1134, 59828, 96056, 9630, 31559, 114315, 192494, 157252, 136601, 77029, 125536,
    214804, 184767, 51615, 26127, 93154, 52590, 65472, 224429, 72499, 194248, 66472, 136671, 2395,
    42676, 99621, 113434, 127188, 109977, 159914, 236375, 181408, 122992, 247400, 147228, 137337,
    137371, 235411, 79567, 23946]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [50276, 169380, 22392, 136255, 57, 22270, 72381, 44457, 41992, 68826, 28386, 42045, 172, 59443,
    44374, 63810, 81326, 378, 44328, 68402, 906, 44849, 65188, 24065, 81353, 218957, 78775, 17940,
    59408, 1016, 32064, 96056, 51075, 65885, 51176, 73249, 79762, 155419, 33988, 44971, 51115,
    59828, 50807, 170187, 237467, 157252, 3680, 92007, 19225, 129478, 8989, 40588, 92482, 125728,
    136367, 121575, 61184, 53208, 10570, 51342, 1134, 121760, 136297, 137853, 136601, 214804,
    96450, 149374, 93154, 25852, 136872, 194248, 46963, 2432, 90004, 35540, 211206, 121029,
    121050, 150584, 88226, 108173, 26350, 117936, 136409, 12706, 136422, 109977, 13144, 151619,
    83426, 85934, 83491, 139084, 245321, 250089, 139252, 122992, 143909, 136451, 265743, 251323,
    171692, 123545, 235186, 80632, 256093, 133431, 49802, 95341, 233864, 200013, 156321]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32, 23974, 67955, 50276, 169380, 22573, 33974, 158446, 31763, 72636, 43931, 91615, 59177,
    17097, 24055, 17158, 63810, 81326, 167851, 135887, 7261, 218957, 188247, 22601, 7781, 33684,
    34041, 187714, 136751, 32088, 44971, 84478, 64129, 136069, 17132, 33988, 66286, 66027, 141207,
    65885, 196897, 233156, 114315, 92285, 8969, 35475, 96390, 51342, 59971, 68080, 7457, 100145,
    906, 87652, 79860, 192494, 61035, 184767, 40664, 102721, 10922, 26127, 93154, 136872, 11061,
    47495, 102438, 248438, 155435, 198662, 109977, 136000, 131040, 4880, 5044, 139210, 241602,
    173796, 5625]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32, 23974, 67955, 50276, 169380, 22573, 33974, 25051, 72381, 31763, 72636, 43931, 68826, 57,
    183709, 63810, 81326, 167851, 28386, 44328, 18892, 31295, 218957, 172, 378, 34041, 66655,
    247461, 79693, 135887, 68402, 7781, 906, 66027, 96056, 59847, 102457, 8969, 45072, 66286,
    196897, 170187, 17940, 237467, 40588, 125728, 96390, 24321, 38640, 233156, 79860, 9648,
    137853, 2170, 2944, 61035, 51615, 149374, 93154, 182408, 136549, 155435, 146455, 134967,
    136000, 4927, 139084, 139252, 226722, 235186]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 33529, 39806, 22343, 6800, 23974, 67955, 22218, 169380, 50276, 22573, 33974, 25028, 158446,
    24055, 72636, 59144, 31763, 44285, 65796, 188247, 22464, 42002, 127366, 144, 59177, 40425,
    17132, 91615, 167851, 112847, 17116, 22601, 33988, 178301, 67988, 84635, 64129, 187735,
    212451, 167815, 102083, 7781, 34041, 84367, 17158, 17097, 23019, 40782, 31271, 63865, 136751,
    34454, 28044, 51342, 68080, 44971, 7261, 120877, 84478, 136069, 23214, 233156, 40477, 68051,
    7898, 113629, 233204, 147527, 17951, 114315, 134448, 32088, 19109, 46720, 68787, 96005, 1037,
    33759, 91642, 33684, 66027, 141207, 196897, 79860, 92285, 35009, 26127, 35475, 248438, 96848,
    11348, 118741, 60206, 66286, 51122, 87652, 164328, 1945, 192494, 45351, 24655, 40664, 96454,
    138135, 10922, 96506, 102526, 93154, 207108, 30036, 66866, 9984, 136872, 165011, 11061, 11081,
    52233, 52242, 26746, 99036, 226631, 93274, 79025, 31742, 114576, 61807, 101845, 52347, 69244,
    96380, 109191, 198574, 135061, 12516, 198662, 243643, 131040, 4880, 28825, 106105, 96962,
    181482, 190948, 257863, 100223, 55984, 21167, 5625, 65741, 219037, 218153, 240906, 95289,
    97372, 259427, 166818, 95612, 38386, 84142]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22273, 33945, 50313, 22310, 6832, 22677, 22725, 187309, 120535, 64006, 29207, 245561, 7754,
    80734, 127154, 615, 91730, 92357, 134791, 78733, 164002, 180763, 59971, 100170, 60045, 174482,
    45004, 23173, 31353, 17840, 98997, 97535, 73292, 2936, 99256, 32150, 108989, 74276, 101263,
    88027, 237626, 245782, 101580, 235259, 149037, 256129]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [23961, 50313, 22310, 6832, 293, 63810, 29207, 247461, 64006, 24069, 59277, 118298, 98997,
    23237, 79693, 174482, 17840, 128601, 99256, 78733, 164002, 59971, 68811, 7457, 17861, 60108,
    80761, 73292, 136812, 9133, 61035, 38843, 46087, 19294, 107952, 74276, 88027, 163483, 241602,
    15640, 135660]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [6850, 23961, 22273, 22310, 6832, 64994, 17271, 120535, 22677, 29207, 31295, 187309, 245561,
    64006, 24069, 87620, 79693, 7754, 18884, 50946, 174482, 615, 32057, 70663, 164002, 118298,
    180763, 59971, 68805, 45004, 86061, 17840, 73292, 125232, 157421, 23027, 45997, 32150, 109101,
    92357, 178379, 74276, 134791, 4050, 163483, 237626, 38400]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [6850, 23961, 293, 17271, 64994, 120535, 63810, 31295, 86493, 87620, 24069, 18884, 245561,
    79693, 70663, 174482, 17903, 247461, 128601, 32057, 80926, 2588, 78733, 118298, 180763, 68811,
    1279, 70344, 25314, 844, 17861, 167231, 189782, 18447, 125232, 248393, 61035, 34778, 32150,
    8969, 19941, 182408, 46925, 178379, 74276, 134791, 106085, 222696, 13380, 135660, 254112,
    223861, 38400]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 33529, 39806, 23961, 22343, 23974, 67955, 169380, 50276, 25051, 22573, 33972, 24055, 72636,
    127366, 31763, 188247, 22464, 135887, 120534, 43931, 31271, 17116, 91516, 17132, 102083,
    40425, 79693, 212451, 87620, 59277, 70916, 42002, 63810, 167851, 31295, 293, 18892, 7781,
    34041, 198733, 81326, 141802, 112847, 218957, 68787, 1279, 247461, 187735, 60747, 118298,
    50552, 102189, 23237, 78733, 51342, 1037, 44971, 120877, 196897, 120348, 189782, 233156,
    102457, 46720, 38624, 112377, 66027, 206412, 70344, 38644, 79860, 32088, 2944, 61035, 96454,
    8969, 203501, 68811, 91646, 81409, 167231, 18447, 121145, 202001, 102336, 19795, 24655, 19294,
    80926, 61611, 154713, 11061, 46925, 3208, 35475, 248438, 226631, 52942, 109031, 101845, 69244,
    2588, 10734, 96390, 100174, 95988, 96005, 66286, 906, 81501, 135958, 136812, 137853, 1646,
    134224, 2862, 45351, 248393, 86520, 92285, 35009, 11808, 93154, 207108, 130185, 182408, 30036,
    66866, 32272, 11081, 96582, 52242, 47495, 246354, 66472, 99036, 47051, 31742, 96842, 107320,
    96848, 114576, 107336, 160468, 213062, 155435, 146455, 12342, 135061, 198662, 125963, 223638,
    142665, 209949, 4880, 4927, 4960, 211351, 139084, 243486, 231942, 255553, 139210, 257863,
    193389, 55984, 173796, 122890, 14236, 99971, 111112, 205204, 255769, 219037, 235184, 158189,
    135660, 196615, 174916, 166701, 259427, 30766, 84116, 180156, 89544, 196828, 237431]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22218, 25028, 158446, 65796, 59177, 59144, 7261, 84635, 17097, 135853, 17253, 97851, 84367,
    17158, 63865, 33684, 125232, 221320, 44396, 113629, 141207, 64129, 59822, 114315, 22601, 7102,
    84478, 187714, 844, 23214, 87652, 128601, 164328, 178301, 101939, 68080, 45004, 136751, 73292,
    40664, 46087, 26127, 138586, 136872, 33811, 93274, 121473, 11348, 118741, 54039, 88027, 96380,
    76978, 88362, 163483, 131040, 108239, 145953, 100223, 15640, 33321]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [28887, 57, 70577, 28386, 59144, 167191, 65796, 84367, 68433, 172, 178301, 64050, 17642, 175023,
    63865, 378, 40238, 97851, 183709, 137783, 60157, 125232, 135853, 221320, 212796, 45072, 59822,
    187366, 44396, 7102, 68402, 1049, 59828, 59847, 170187, 121760, 237467, 115499, 138447, 45163,
    614, 723, 23214, 125517, 2170, 176706, 51615, 149374, 100455, 222402, 3116, 182443, 256255,
    28147, 61895, 54039, 236685, 88362, 12482, 163483, 242947, 131040, 135426, 107694, 15640]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [6850, 167111, 25028, 158446, 23995, 44285, 67988, 17271, 59144, 84367, 144, 17097, 84635,
    17158, 173940, 6950, 7261, 7398, 178390, 178301, 70663, 22601, 64129, 51122, 844, 23215,
    17903, 136751, 128601, 125232, 115499, 68080, 24321, 33684, 141207, 8010, 233204, 164328,
    40664, 96506, 9984, 11356, 118741, 90058, 256255, 28147, 76978, 222696, 109892, 160631,
    131040, 13380, 108239, 175619, 203308, 254112, 22094, 223861]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167726, 6850, 167111, 25028, 23995, 57, 43396, 70577, 70, 28887, 6950, 175023, 135853, 173940,
    7261, 183709, 137783, 44396, 51122, 178390, 172, 277, 164328, 115499, 138447, 38504, 64050,
    1791, 68402, 45163, 1257, 614, 723, 121114, 125672, 81199, 149374, 100455, 192528, 222402,
    102436, 90058, 256255, 28147, 61895, 4250, 4350, 242947, 140033]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [169380, 57, 22343, 33529, 79448, 23961, 72381, 95, 28887, 17230, 135853, 44243, 172, 79693,
    120534, 221320, 40425, 17020, 50440, 140250, 64050, 84414, 44396, 212796, 59277, 349, 120511,
    120512, 87395, 59469, 50515, 378, 24065, 95990, 45163, 22637, 78299, 17471, 50688, 120555,
    119020, 134147, 201684, 120581, 218957, 1325, 1279, 66027, 120803, 7540, 141802, 129280,
    183709, 43913, 906, 112379, 81501, 141233, 137688, 34255, 41172, 68132, 120682, 146669, 59847,
    120604, 136069, 102158, 170187, 32064, 18142, 80825, 97923, 24355, 198050, 100749, 18265,
    167245, 118282, 44971, 129360, 120877, 156352, 117567, 120348, 70728, 43514, 170162, 120797,
    45196, 7195, 17642, 59677, 43817, 187366, 45072, 68402, 43483, 17789, 98175, 66655, 60747,
    86182, 189195, 1815, 129525, 66341, 147639, 19155, 192375, 121114, 61301, 2698, 121740,
    121145, 227400, 121152, 60824, 204045, 102701, 43546, 2210, 92092, 164915, 222663, 120981,
    105924, 46552, 102397, 121305, 121324, 3019, 145637, 98026, 152171, 137902, 89788, 101023,
    117727, 43599, 38753, 121120, 121760, 61358, 237467, 86406, 86299, 200144, 84640, 180552,
    9098, 43639, 26446, 121173, 2823, 121216, 79762, 92020, 72488, 38992, 192353, 121349, 61035,
    167342, 46023, 81628, 121945, 172827, 86454, 100455, 182408, 176726, 101148, 33811, 80052,
    46963, 34932, 127991, 211335, 122249, 78387, 1918, 198077, 19014, 1969, 157252, 121827,
    125517, 122261, 141863, 2170, 121253, 122284, 217337, 23055, 164487, 105854, 89827, 239007,
    140374, 134527, 11808, 29818, 53634, 52622, 230405, 82194, 151179, 65255, 137621, 206865,
    87829, 134550, 3066, 118510, 96582, 66880, 61165, 96335, 203501, 119552, 10152, 11287, 47598,
    121450, 2432, 121468, 121494, 109401, 34866, 9528, 175892, 164836, 117919, 41514, 129711,
    32675, 102573, 121029, 121044, 254782, 121087, 69688, 60685, 164666, 152098, 121098, 122155,
    122202, 136373, 122229, 65614, 96390, 167876, 108532, 52443, 1945, 137853, 121205, 84702,
    129478, 46683, 219203, 134710, 149374, 174527, 47335, 182306, 138447, 117763, 98044, 136549,
    147663, 141415, 54424, 164795, 97669, 96742, 183297, 96782, 26211, 121994, 92844, 96848,
    43721, 87951, 121514, 11405, 42748, 2492, 109031, 3946, 3977, 85739, 159096, 195425, 122037,
    26873, 92971, 125364, 99491, 192637, 53183, 195083, 185065, 212418, 90786, 122112, 121590,
    137944, 90145, 32689, 88226, 134841, 122357, 121651, 108173, 122182, 38690, 155435, 169100,
    44068, 18848, 121702, 19073, 86622, 200098, 65511, 41435, 47495, 96340, 125710, 44025, 97601,
    130326, 172983, 85050, 134611, 84775, 117929, 205592, 241246, 181049, 165109, 205601, 218718,
    54709, 88369, 231246, 264736, 239865, 134967, 12424, 134976, 109687, 62257, 170926, 193105,
    4250, 249882, 12472, 170957, 12482, 202131, 170982, 179381, 265233, 213404, 148139, 122451,
    264731, 86848, 4556, 254887, 90262, 122522, 165346, 4644, 171075, 122533, 119257, 90348,
    36311, 130824, 254920, 229906, 254955, 142974, 251752, 248778, 171156, 122624, 127223, 83214,
    36445, 110190, 83267, 36477, 83306, 126130, 143064, 122710, 79534, 122725, 122745, 242325,
    4837, 116354, 85934, 122787, 55652, 122815, 255003, 116388, 138976, 39480, 139007, 131086,
    88880, 122854, 227649, 83585, 98388, 13605, 255021, 204401, 236435, 20918, 231441, 165671,
    165688, 235987, 143344, 106136, 206073, 239288, 199309, 255031, 239309, 265488, 255044,
    171411, 229976, 145977, 139252, 157915, 211480, 122890, 122908, 5482]
private theorem eq36c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [207960, 122943, 21302, 228456, 123049, 99971, 161270, 226722, 216945, 251323, 123420, 224823,
    5727, 128251, 123507, 123545, 230017, 123574, 123590, 123625, 191279, 194157, 56659, 206997,
    255109, 56734, 14693, 62921, 150693, 144245, 14763, 117113, 146080, 219785, 243345, 242960,
    228572, 260268, 104434, 246039, 249615, 219839, 255138, 232863, 118946, 107520, 226008,
    239269, 243193, 191368, 244508, 48946, 132307, 112779, 41683, 94531, 42148, 123648, 224942,
    177859, 75697, 6190, 166280, 123727, 221791, 123731, 97729, 37518, 27582, 144444, 118982,
    37551, 68514, 106996, 23787, 94708, 123779, 123798, 182753, 6339, 101482, 135551, 146157,
    123875, 57253, 123910, 144588, 23793, 106499, 94850, 123952, 123977, 123987, 124005, 57394,
    249219, 124025, 184389, 124060, 187609, 216698, 39522, 128414, 124080, 49196, 156145, 98654,
    49272, 97279, 139973, 233791, 255230, 27725, 95132, 175471, 254097, 149712, 240318, 234740,
    133188, 237193, 133222, 255252, 158189, 222305, 233172, 238106, 162655, 178056, 205290,
    135685, 251518, 133431, 215631, 106321, 250349, 58023, 133484, 250146, 41827, 166707, 111858,
    95341, 124201, 124211, 124271, 184404, 124374, 197730, 233864, 245595, 162027, 133713, 133733,
    166910, 124474, 207307, 200013, 76522, 220977, 255307, 124531, 192136, 38318, 124569, 162164,
    84116, 124604, 255316, 234383, 89544, 167057, 97455, 124640, 124678, 222088, 159421, 124751,
    124752, 16737, 124768, 124796, 87343, 167083, 230649, 124815]
private theorem eq36c450 : m36c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [23974, 63761, 22392, 95797, 67955, 100718, 225230, 167166, 163969, 42333, 28386, 50340, 44328,
    22468, 98123, 293, 50371, 28402, 176242, 7139, 266, 170030, 81326, 40238, 17116, 63944, 7070,
    40778, 86138, 22713, 33599, 17253, 31271, 50313, 22458, 127408, 7102, 91646, 25560, 127366,
    95887, 112340, 39847, 95964, 24321, 59828, 184167, 198733, 28202, 44730, 100174, 45113,
    134208, 118234, 50642, 17839, 167863, 120750, 125012, 17940, 65949, 80713, 41000, 140292,
    51255, 34509, 91754, 65089, 170123, 101939, 1157, 33757, 34569, 119687, 1234, 127433, 234071,
    70984, 91791, 120782, 91868, 25915, 91705, 34372, 51458, 8063, 69194, 68466, 201876, 125577,
    118298, 146914, 115136, 23214, 127445, 73249, 129561, 71391, 127753, 100789, 155419, 8142,
    86240, 117739, 117744, 120374, 125226, 134300, 170289, 52037, 136831, 175060, 100176, 45431,
    92262, 127594, 52538, 30036, 205562, 134734, 11837, 194225, 130022, 134597, 26761, 127498,
    211206, 61936, 54076, 127177, 41585, 20483, 189741, 52429, 136770, 47268, 226471, 52007,
    25771, 66331, 8785, 179741, 42605, 80836, 185005, 127836, 51772, 125321, 101712, 137569,
    151876, 78094, 3116, 101209, 64251, 99589, 180968, 127632, 159127, 127673, 149431, 52955,
    107336, 43836, 82483, 190283, 53208, 115649, 134805, 202052, 74091, 176290, 71662, 53367,
    85760, 122385, 81118, 127509, 109504, 127461, 125859, 164407, 100806, 127818, 25659, 51588,
    125335, 134698, 46117, 73576, 66866, 136636, 129663, 47514, 185389, 73947, 164619, 40588,
    127856, 158589, 160468, 61807, 64516, 125728, 30147, 30225, 118351, 138602, 102628, 39259,
    24803, 27022, 219253, 170841, 255442, 251393, 116053, 135045, 78516, 136399, 130618, 255371,
    128025, 199115, 12872, 128077, 126022, 83112, 142852, 120129, 142896, 218764, 13144, 244138,
    86902, 13453, 116429, 139084, 93522, 250077, 188427, 131434, 93711, 30385, 116833, 128149,
    135426, 224798, 128218, 117048, 230520, 212628, 243928, 139466, 228968, 148507, 139478,
    177709, 193409, 132074, 132160, 171834, 30562, 75632, 216808, 233044, 211783, 128298, 166295,
    148734, 168212, 135513, 27591, 188166, 99310, 43854, 186558, 37649, 128325, 211949, 132706,
    57364, 117424, 37729, 75954, 220466, 153953, 144681, 191595, 106297, 264873, 139784, 191630,
    260878, 140013, 135609, 197322, 144831, 135660, 150426, 135711, 133440, 240324, 231604,
    144987, 126574, 197364, 128502, 133520, 30766, 192111, 222029, 127318, 126666, 126726]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70285, 29127, 44189, 6829, 44122, 167191, 70612, 72651, 63810, 42045, 44374, 22609, 68844,
    65188, 254, 68826, 78733, 28559, 25267, 80732, 59408, 59572, 7491, 31979, 156587, 125002,
    69101, 128778, 65796, 59443, 169965, 125065, 7581, 128764, 31199, 59144, 95948, 45004, 96415,
    17455, 137664, 50807, 2717, 102338, 59317, 40304, 96056, 50782, 59822, 28022, 66679, 189224,
    61371, 125181, 178402, 8821, 145563, 125667, 198903, 90004, 128869, 85838, 120845, 60206,
    118271, 18361, 45248, 113179, 50881, 219105, 136297, 46428, 125496, 192324, 176706, 81529,
    46720, 102721, 81788, 96520, 115711, 194248, 225053, 47530, 105915, 2454, 128960, 174092,
    54110, 39202, 115773, 12004, 53163, 61184, 150584, 138284, 157506, 205829, 193122, 248722,
    207570, 163483, 109977, 210919, 135185, 151619, 169636, 183129, 129068, 223847, 107623,
    140741, 250089, 145938, 119500, 143874, 191115, 165880, 177583, 140042, 80632, 49734, 180505,
    126587, 129214, 84293]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [31751, 59100, 44096, 40410, 6829, 33544, 118218, 44374, 63810, 44122, 28558, 78554, 32012,
    50424, 80673, 31460, 17998, 247460, 68844, 125161, 72793, 34095, 124965, 80732, 128764,
    101935, 31199, 95944, 18361, 156587, 102171, 95841, 168414, 70612, 68826, 1049, 45276, 137664,
    50928, 97868, 51230, 59443, 28078, 118271, 1791, 125065, 128636, 137813, 50807, 31979, 146689,
    39202, 53163, 175957, 45004, 38626, 178343, 46428, 80859, 46496, 136083, 154631, 45921,
    125667, 92354, 102721, 96520, 197604, 117866, 89913, 194248, 225053, 86712, 105915, 54110,
    71669, 138284, 157506, 259753, 140741, 145938, 131260, 119500, 177583, 205776, 148519, 151059,
    179902, 186733, 80632]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70285, 32, 39806, 50276, 29127, 72636, 109, 33974, 6829, 44122, 65796, 25051, 63865, 454,
    31199, 254, 22609, 72651, 80732, 63810, 68826, 31763, 59144, 78733, 18892, 1049, 7581, 140263,
    59443, 95948, 169965, 28559, 68844, 18242, 162925, 8821, 66286, 113179, 59572, 34041, 28022,
    233156, 102338, 85838, 120845, 40304, 70344, 723, 38644, 25631, 135958, 102457, 9648, 2105,
    2159, 176706, 2944, 169501, 96419, 145561, 8969, 46720, 81788, 11127, 68876, 47051, 101239,
    135929, 101845, 96886, 231313, 163483, 242947, 223847, 4964, 110379, 107623, 250089, 145938,
    14148, 191115, 5545, 177581, 180505, 85588, 167053]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32, 40410, 33544, 42317, 25051, 105, 72636, 211, 118218, 72651, 454, 44374, 101935, 63810,
    67988, 70577, 254, 78554, 33974, 44189, 43396, 68452, 31763, 70612, 167820, 17998, 118684,
    125161, 38644, 125033, 28078, 1049, 1209, 45276, 22984, 95948, 169965, 102189, 50782, 25267,
    34041, 7577, 233156, 34430, 77336, 120845, 60206, 34212, 137664, 51230, 65381, 207381, 46496,
    194759, 52942, 174092, 85838, 28559, 44917, 125065, 162925, 201248, 135958, 1440, 1486, 41251,
    180951, 125667, 192528, 47436, 222402, 117866, 68876, 86712, 101217, 42265, 20215, 96710,
    11320, 53022, 135921, 101845, 102884, 82037, 96884, 12342, 242947, 223847, 140741, 251250,
    119500, 14156, 191115, 151059, 132099, 246732, 132325, 198455, 263779, 140042, 140960, 180505,
    87221, 124363, 192186]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [40410, 95797, 118218, 33544, 22464, 39894, 44166, 65809, 33556, 163992, 50340, 64990, 81326,
    454, 43396, 101935, 77909, 163969, 293, 78554, 266, 225230, 412, 95944, 446, 17330, 33599,
    28386, 170030, 167820, 28558, 50371, 86138, 126798, 163650, 22458, 50424, 25095, 44328, 97901,
    91515, 80673, 7102, 17998, 67988, 100174, 32012, 28078, 1049, 125161, 124947, 125065, 179855,
    120567, 167863, 38640, 95887, 95964, 1244, 7335, 78623, 91746, 65949, 91646, 34569, 39843,
    34509, 34372, 65089, 125008, 70984, 140309, 70638, 1791, 86079, 43494, 44917, 45276, 50782,
    25267, 7695, 126849, 17371, 124917, 134164, 125033, 871, 7836, 78732, 96204, 59976, 141790,
    184167, 81150, 197575, 147566, 22984, 168414, 23154, 60206, 1209, 38626, 59828, 7530, 149221,
    34095, 40910, 124885, 17666, 25739, 174274, 128764, 188281, 173991, 44849, 50642, 51255,
    125002, 51230, 65381, 41000, 59655, 90867, 137664, 141692, 206407, 69194, 117744, 170289,
    125270, 136083, 125577, 137569, 160407, 125644, 77336, 118271, 38587, 25915, 28953, 102143,
    91434, 125193, 102482, 66331, 52037, 46496, 51772, 100789, 106627, 125628, 96417, 125335,
    101209, 42265, 53788, 9502, 125772, 61936, 125404, 35711, 164676, 101939, 1037, 1300, 33757,
    137813, 178343, 86209, 87735, 61371, 81702, 86394, 71391, 84668, 51710, 66299, 117620, 96252,
    226471, 52007, 18513, 46418, 183046, 80836, 80859, 175060, 125295, 154631, 78049, 192528,
    147899, 197604, 3116, 68876, 194248, 35818, 105915, 11320, 35540, 52955, 158589, 53022, 43836,
    54076, 127693, 54110, 175957, 150584, 74091, 99735, 4044, 118347, 176904, 25385, 129343,
    84455, 31979, 102322, 1486, 86315, 125226, 136770, 107093, 140341, 3680, 92007, 41251, 125296,
    1743, 125123, 188679, 19734, 125595, 125321, 51588, 137904, 170414, 19294, 101093, 80017,
    20007, 29829, 106758, 96532, 138169, 164737, 47436, 117866, 136636, 86712, 115550, 64251,
    216898, 99589, 185389, 54445, 221396, 53869, 180968, 40588, 92862, 107320, 19406, 135921,
    3487, 125728, 122008, 226430, 140526, 121573, 84762, 109485, 99698, 30225, 85752, 206894,
    71662, 138284, 78124, 53367, 129744, 86099, 102628, 122385, 81118, 39971, 109504, 194278,
    26977, 119951, 27022, 85776, 125898, 125904, 255371, 125957, 126009, 235565, 229160, 242957,
    218754, 77641, 210211, 250496, 228327, 126083, 135185, 13144, 126117, 169636, 246169, 130926,
    190730, 79200, 65660, 255387, 202283, 118609, 103623, 86915, 79672, 4964, 169174, 116439,
    139132, 47881, 140741, 251250, 241253, 131434, 153215, 255076, 252633, 208947, 107694, 21486,
    171691, 224798, 177672, 148507, 140854, 193409, 151059, 166106, 217946, 67580, 246732, 132325,
    149679, 126298, 6161, 144363, 166295, 215390, 27591, 260754, 126316, 6320, 126320, 198455,
    169231, 157057, 195264, 111565, 253520, 244237, 211996, 57364, 262361, 63358, 126483, 37729,
    75954, 140013, 242113, 253599, 133152, 140960, 180532, 240324, 144987, 126560, 238390, 126591,
    236335, 126592, 40181, 214216, 201730, 192111, 222029, 126664, 126726, 162199, 50207]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31751, 59100, 44096, 22392, 7021, 42333, 44374, 63761, 64958, 7133, 29207, 127132, 24159,
    40238, 25560, 72793, 237581, 184635, 127366, 70612, 137775, 31199, 31460, 45020, 128636,
    140292, 95841, 92262, 26761, 50313, 120782, 18361, 198733, 50928, 24610, 84867, 170379, 10570,
    45004, 84804, 134300, 188814, 8801, 127818, 45815, 201876, 45921, 97584, 77979, 138426, 9952,
    115520, 194225, 39206, 18714, 62021, 32743, 20483, 119500, 93611, 222913, 255590, 194408,
    205867, 56759, 81033, 132160, 186733, 153953, 126653, 127318, 192186]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [31751, 59100, 44096, 24005, 63831, 22392, 7021, 25028, 25051, 126883, 7133, 64958, 44256,
    63761, 127132, 68452, 16928, 24159, 25560, 72793, 51436, 25153, 31460, 201248, 120640, 127366,
    50785, 237581, 137775, 95841, 24099, 45020, 50552, 140292, 119804, 24610, 84867, 241221,
    31199, 68369, 40460, 24500, 68430, 81481, 7666, 84804, 8801, 151861, 45921, 46666, 80888,
    46102, 46784, 77973, 138426, 140480, 102754, 194225, 89930, 77385, 26761, 12017, 126995,
    32742, 119500, 93611, 222913, 202505, 255590, 81307, 219800, 81033, 139570, 153953, 251352,
    127316, 192149, 192186]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [70, 100718, 42317, 22392, 25028, 16826, 63761, 67955, 25051, 72636, 44189, 211, 44410, 42333,
    17116, 44374, 17004, 70577, 31271, 24099, 24159, 198, 176242, 254, 63810, 127408, 98123,
    167166, 34547, 118234, 118308, 40238, 34041, 8142, 50313, 63944, 120845, 34212, 17526, 72793,
    140292, 198733, 86240, 201876, 24635, 92262, 178379, 149431, 160468, 159605, 22713, 189741,
    7666, 162925, 95860, 201248, 135958, 164295, 120374, 134300, 185005, 168039, 241221, 11837,
    129684, 101217, 107336, 64516, 101845, 10362, 134805, 61230, 93414, 10570, 127461, 85131,
    255442, 251393, 135045, 4319, 12872, 74893, 139084, 132099, 132160, 229599, 146175, 111927]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [59100, 44096, 41983, 42317, 70, 24005, 25051, 44410, 25028, 80688, 72636, 16826, 126883, 70577,
    24099, 127132, 42333, 211, 101693, 17116, 198, 176242, 167166, 44256, 127408, 25153, 24159,
    40238, 72793, 140262, 201248, 237581, 51241, 34547, 34428, 34212, 17526, 33568, 17398, 188744,
    121716, 119346, 45815, 84867, 31199, 25438, 120845, 40460, 7666, 95860, 72706, 34409, 135958,
    117672, 170257, 214453, 29939, 87711, 164295, 194486, 151861, 45921, 219196, 241221, 11837,
    89930, 178379, 159605, 61230, 10570, 208835, 216344, 215193, 222913, 132160, 171847, 174834,
    251356, 210696, 222106]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167726, 32, 23974, 39806, 67955, 70, 95797, 100718, 25051, 31255, 7034, 72636, 211, 28498,
    98123, 105, 454, 176242, 254, 81326, 44155, 33972, 31763, 63810, 22458, 7139, 42333, 72651,
    17116, 70577, 22464, 31271, 293, 43396, 25095, 6986, 95948, 170030, 50340, 70916, 126798,
    1049, 118234, 198733, 18168, 28402, 85838, 162925, 155324, 125012, 169965, 18242, 91646, 7581,
    234029, 34372, 91754, 65089, 127366, 167851, 118684, 604, 175023, 233156, 95887, 86079, 1234,
    953, 137783, 147527, 43931, 18892, 7781, 45113, 66286, 34212, 34041, 78622, 17825, 60157,
    51090, 64263, 1157, 70344, 8142, 115040, 115136, 65912, 100174, 1084, 65847, 38624, 112340,
    189741, 59828, 129312, 723, 38644, 25631, 1440, 2944, 32272, 11837, 120845, 1791, 91868,
    96415, 24321, 102189, 91705, 117744, 47268, 10852, 112358, 127836, 194759, 100789, 168039,
    92262, 92277, 127594, 9317, 80926, 90765, 77336, 3116, 11127, 68876, 130022, 134597, 248438,
    93232, 47051, 20215, 9465, 230388, 52942, 125720, 107336, 160468, 256255, 101845, 127689,
    96884, 45608, 96204, 34127, 1033, 34569, 135958, 189916, 136780, 108020, 60856, 2105, 2204,
    151869, 127578, 86520, 125141, 125628, 96419, 38676, 35009, 183564, 137908, 141902, 96454,
    19294, 101093, 115499, 232243, 192528, 66866, 222402, 3097, 165033, 47533, 141349, 42265,
    73947, 53869, 164619, 127498, 11320, 149431, 54475, 3446, 101239, 20299, 135929, 28147, 61895,
    102884, 54076, 231313, 255442, 251393, 12342, 147484, 193854, 142665, 242947, 139084, 131203,
    188427, 255553, 143429, 104054, 14156, 128149, 260058, 186417, 186453, 231111, 132099, 132160,
    226046, 200478, 6393, 263779, 242113, 255769, 89016, 176140, 135660, 228736, 174916, 144987,
    180505, 67806, 87221, 124363]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [29127, 63761, 50276, 22573, 28386, 63865, 163969, 17720, 97851, 50642, 41000, 17940, 96005,
    113179, 115128, 102096, 34509, 102136, 91791, 178301, 101939, 119687, 140263, 135913, 102457,
    179741, 42605, 185005, 201876, 168952, 84566, 82171, 127632, 53022, 61807, 95964, 59572,
    134208, 59822, 146914, 79860, 51939, 102336, 125232, 150520, 32458, 45997, 46720, 92218,
    129909, 81788, 136789, 30036, 205562, 96710, 96726, 115561, 3906, 61936, 237450, 110379,
    75080, 145938, 153188, 14236, 148507, 97130, 216808, 15640, 133520, 30766]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16826, 118218, 167820, 28386, 38504, 68452, 86138, 77909, 163969, 179855, 25028, 67988, 50642,
    125033, 91791, 64990, 28078, 1209, 184167, 59881, 173940, 164030, 125065, 125161, 137664,
    34509, 70984, 226471, 52007, 179741, 96710, 61936, 80688, 33757, 41000, 43494, 95860, 51255,
    65381, 170242, 96252, 107093, 207381, 41261, 201876, 125321, 151876, 78049, 47436, 61151,
    178379, 53788, 99615, 27022, 237450, 170841, 177015, 78516, 103523, 110427, 140741, 243928,
    148507, 246732, 216808, 63185, 140013, 230767, 246919, 133520]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [29127, 50276, 41992, 230, 16919, 277, 91516, 38504, 144, 25028, 6950, 173940, 17720, 17132,
    31934, 73053, 91791, 115128, 40947, 22573, 51342, 961, 33757, 119687, 113179, 96064, 102096,
    135913, 206412, 34509, 3718, 185005, 168952, 82171, 178379, 95964, 24290, 96005, 134208,
    87620, 102136, 102457, 79860, 170242, 51939, 107093, 99388, 167911, 108548, 115250, 45997,
    84566, 129909, 207108, 81788, 154713, 136789, 205562, 149402, 226631, 109124, 96710, 79025,
    3906, 237450, 151314, 4350, 125963, 130707, 110379, 55984, 153188, 14236, 227024, 56697,
    97130, 217076, 248894, 63185, 99182, 205212, 214019, 174932, 133520]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16826, 118218, 50276, 230, 416, 22573, 28386, 38504, 399, 86138, 23995, 16919, 44410, 25028,
    144, 6950, 67988, 464, 115128, 50642, 7360, 51458, 28078, 1209, 163969, 22415, 173940, 64990,
    961, 155723, 135913, 34509, 29509, 66086, 3718, 82171, 43674, 109124, 80688, 164030, 33757,
    43494, 125065, 125161, 95860, 184167, 206412, 70984, 65381, 107093, 207381, 168952, 179361,
    81788, 78049, 154713, 149402, 61151, 180968, 237450, 177015, 125963, 190892, 140741, 258105,
    153188, 148507, 63185, 140013, 205212, 230767, 111927]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167726, 32, 16826, 25028, 70, 118218, 25051, 120330, 28900, 72636, 137, 64990, 6911, 454, 211,
    63810, 105, 44410, 44376, 254, 70577, 59393, 176242, 98123, 7080, 97901, 169965, 63987, 17116,
    80688, 28386, 17004, 25095, 167820, 7139, 173940, 43396, 38504, 293, 50333, 33972, 446,
    170030, 42333, 86138, 22713, 163969, 50340, 95944, 77909, 67988, 7360, 39894, 28078, 90890,
    162925, 155324, 65089, 44155, 126798, 184167, 179855, 118308, 188744, 95887, 34041, 25739,
    34547, 125012, 149221, 17526, 198733, 33568, 34509, 38644, 86240, 17398, 1300, 1049, 125161,
    50642, 28953, 723, 51255, 70984, 1157, 17984, 59828, 137664, 147566, 125033, 65912, 96204,
    1791, 164030, 38587, 1209, 24145, 43494, 95860, 201248, 70344, 65381, 78049, 3116, 47533,
    164806, 100170, 86079, 102189, 1244, 29481, 125065, 34212, 135958, 121716, 96252, 107093,
    194486, 183046, 127836, 92277, 160407, 179361, 155503, 192528, 77336, 11837, 115550, 35818,
    134597, 20215, 73917, 53788, 11320, 149431, 230388, 10362, 61936, 54076, 23154, 120845, 1033,
    33757, 34569, 117672, 170242, 1440, 164295, 85685, 10852, 66086, 207381, 2105, 80836, 189946,
    68124, 194759, 125628, 137908, 9317, 241016, 101093, 80926, 80017, 47436, 89930, 178379,
    101217, 109124, 42265, 10179, 221396, 164619, 127498, 54475, 107320, 109136, 39097, 66241,
    101845, 102884, 27022, 170841, 251092, 251393, 177015, 4319, 125963, 103523, 165388, 139084,
    140741, 255553, 258105, 262302, 252633, 208947, 5491, 94257, 148507, 193962, 132099, 246732,
    216808, 43245, 171949, 195143, 63185, 227815, 140013, 76106, 15681, 135660, 230767, 133347,
    180532, 111927, 87221, 126592, 128498, 124363, 252936]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [67955, 100718, 33544, 31763, 44166, 23974, 95797, 22464, 22415, 44256, 44189, 230, 80673,
    50371, 118234, 7577, 234029, 70638, 160468, 53022, 31271, 112340, 8142, 115136, 86394, 46496,
    84926, 78554, 85838, 95964, 880, 117744, 226471, 175060, 24635, 100789, 125321, 92262, 137569,
    47514, 130022, 255442, 135045, 47725, 132160, 6364, 238390, 180505]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167111, 33544, 30871, 95797, 22415, 127132, 126883, 33556, 44256, 44166, 40507, 230, 59310,
    416, 172766, 91515, 163992, 80673, 50371, 188721, 399, 24500, 95964, 140262, 40910, 42020,
    102143, 86394, 53022, 78554, 7666, 124885, 78029, 213270, 84867, 138169, 61121, 255442, 47725,
    215193, 132325, 205314]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [67955, 100718, 31763, 22464, 17158, 23974, 95797, 399, 22415, 28402, 28498, 230, 6986, 59310,
    144, 7577, 23995, 44189, 16919, 31271, 416, 128751, 31295, 40507, 188721, 189741, 129312,
    234029, 42020, 127594, 127366, 158453, 85838, 7781, 45113, 880, 112340, 155723, 167851,
    115136, 953, 25631, 117744, 3718, 24635, 115250, 168952, 92262, 183564, 130022, 73947, 160468,
    255442, 147484, 135045, 47725, 190892, 75538, 231111, 230112]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [167111, 33544, 30871, 67955, 31763, 23974, 17158, 126883, 44256, 230, 44166, 40507, 22415,
    59310, 144, 416, 91515, 234029, 80673, 399, 24500, 7577, 24267, 127366, 28498, 188721, 95896,
    42020, 86394, 81775, 53022, 158453, 31271, 140262, 78678, 953, 78029, 42598, 19717, 79005,
    61125, 130022, 62196, 255442, 261660, 47725, 157186, 263598, 230112, 205314]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,3,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,1,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,3,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,-1,-2) (1,1,0) R11.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,-1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.NegZ
