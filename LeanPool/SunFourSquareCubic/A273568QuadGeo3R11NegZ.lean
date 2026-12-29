/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R11Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R11.NegZ
/-- Packed bitset 0 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask0 : Nat := sunMask% [
  "6464ff6666efc44c5f44544fffcccffffffff4f44f4ff44fd4444f66f6efc5644ff6666fc4445fcccfffff",
  "ecffffffff67766f44444ffddfddefeeefccddcfceccccdccdcffffffffcceccccceffddddddeeefeeddec",
  "ecccfeccffffffcfccfcfcccfeffffffddddddcccccdf44c45666eef766e6f444c45g13/44eeffccfcf544",
  "d44e66e66cdeccc555d55c64e446f6ef6f44c4fffffff464c6fe66feff444f766f6ff44ccfd4444f45444f",
  "ffffffff464fc44c4ff5cf4f46666f6d764f4g12/5555f7f455f6ffffffdcccfccf44f4eccccffeeeefeee",
  "feg20/cccceffffffdcdccefeeeeecdeececccccecceccedeccg14/cccccfcccccefccccdf666eff54c5df",
  "44444f444cffffffff4c45cf445cff44444f66f66f56c44f44444fccffcf5fff5ff444ffffffff4f454fff",
  "fff67d445f7e6ef5fcc4f47c444f7cf66fffffff7d44c47c4cf5fe45467f666c7e44447c444c7f4f447ccf",
  "4f7f44effffff77f55567cf446445cf6666ef555d5f44444ffccccffffffff6454f44444f54444f666e7fc",
  "5644f555d5fcc444f444ffffc4f4fffffff4444cf55555f766667g12/6cc447744447fffffff5446d644c4",
  "f74465d6666f7e56445f4474df555556444fdf4fc4fffffff64464f64454566e667ffffff66fe6fffffff7",
  "7f777fffffff6fe6e6fe6ffffe66666e666fff7776ee666f6e66677f7f7f6e66fffffff66ef66eeeeefe74",
  "c65666eff4e4c6d46cc6f56dc76fffffff75d7d464c6fd64df4666f66c76e744f4ce4c66c66465ff4fe4e6",
  "6ffffff464f64564c6fecfffdeefeffdeccfdcccffcddccfffffffffcdcfdfcecffdcccfdfeeefeefeefed",
  "dddfffcccffffddfdfeccffffffffccccffccccfc6444c5666fffececcd4444c454c5c6fffffff444cc444",
  "4dfffcccc777ff7c574c4ffffffcc44c44464f4f445c6ffffffcccccc5444f4f4f4f5ff66fff44cfdf444f",
  "4f444f6fffffff644fcf54ffff444fff666f6f564f4f4f4f4fffffff644f4fc4cfffffffff444f4f666f67",
  "444456666ef55ff5f64444d564446fffffff5557d44444f544445777f77cf664f444444f446444444f4f4f",
  "446ffffff4f4444446f44eccccdeefeefcecccdcecccfdccccffffffffcccccccfccfddfddfeeeeeecdecc",
  "ccccccccccccfccccfcfcccceffffffcccccceefeeefdcecdefefefcdcccdcdcefcddccfefffffffdfcccc",
  "fccefddcdccffefeeffffffefeefecdcccfcdccffffeeeeg18/7777f7ffffff666e6f66e66f766666fffff",
  "ff6666effffff7667766666e6e76666666666e666666666f6fee667ffffff666666eeeefeeefced66e6ff4",
  "76cff46676456646efffffff6647c46f46ff67664f77777cf6466f6f46fd664744664f4g12/4e74f44664e",
  "464444df666ff444c4fd4446c55444efffffff5fdfd44444f5464fc66e66fc5644c444c4cc44f4e4454fcf",
  "4444effffffc5444d444f4ce66767e666efeeeeefe6666ff66666fffffffe6f6ee6e66ff66766e66666e77",
  "666e66ef6e66666fffffff7f777ffffffe67666e66ff66444cfe66fef4c4ccdffffffd444dffffffffc45c",
  "c4444cff444c46666efc564dc4f44c4c446c46666fff666e6ffffff5445c4c444cfe44465e666ffc44c6fc",
  "4f46cdccceefffffff4456ccc446fd555ffe67676c7e464d55775c44464d644f4f44466ffffffc44464df5",
  "5f5e5f4f7eefeffd4fffdc4f4g15/4f6fcccfdffd4f4f4e6fef6ffffffcff4f4c4f4f4c4f4fff6fff6ffff",
  "ffc6f4ffccf4f4644c4566feefddddddcccccc544c46fffffff44c4c444c4f544e44666e66d57d554f5c44",
  "c46f44444cf4f44c4fffffff444c4c6f6f6ffccccdfeeeefdddccddcccccdcdcfffffffffcccccdcfcffdc",
  "eccefeeeeffffcccffffffdcfcccdcccfcg12/dcecccffffff65464f6766ef654ccf65f447f544c6ffffff",
  "f5444effffffff4446677e66ffffff77666fe544466544f6f74447ffffff654cc6654456ffffffeeefef65",
  "fc4fecccccg13/ce44ceccccf7ff444f6e666e7e666ffffffe4c64464cff4fcccceffffff64c44475d5556",
  "c445dffffffdd5f5d4f4f4c5d444efffffffc454ccceccf5c444c6e676ecf644f4c4c4ccd444c5d5dfdfe4",
  "44effffff4c444cffffff6676676676efccdccdf47444545446fffffff454fcffffff5f544466766fcdfcc",
  "c44f444c45cf4fffffff45546ffffffc45444465444"]

/-- Packed bitset 1 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask1 : Nat := sunMask% [
  "6444ff6666ef444c5f44444fffcccffffffff4f44f4ff44f54444f66f66fc5644ff6666fc4445fcccfffff",
  "ccffffffff66666f44444ffdddddeeeeefcccccfccccccdccccffffffffcccccccccffddddddeeefeecdec",
  "ccccfcccffffffcfccfcfcccfeffffffddddddcccccdf44c45666eef666e6f444c45g13/44c4dfccfcf544",
  "d44666e66cdeccc555d55c44c446f6ef6f44c4fffffff444c4f666f6ff444f566f6ff444cfd4444f45444f",
  "ffffffff444fc4444ff54f4f46666f6c564f4g12/5555f5f445f6ffffffccccfc4f44f4eccccffeeeefeee",
  "feg20/cccceffffffdccccefeeeeecdecceccccceccccceccccg14/cccccfcccccefccccdf666eff44c5df",
  "44444f4444ffffffff4445cf4454ff44444f66f66f56444f44444fccffcf5fff5ff444ffffffff4f454fff",
  "fff67c445f7e6ef4fcc4f47c444f7cf46fffffff7c44c47c44f57c45467f666c7e44447c444c7f4f447c4f",
  "4f7f446ffffff57d55547cf4464444f6666ef555d5f44444ffccccffffffff4444f44444f54444f66667fc",
  "5644f55555fc4444f444ffff44f4fffffff44444f55555f666667g12/644445744447fffffff4444d64444",
  "f7444556666f7e56445f44545f555556444f5f4f44fffffff64444f64454566e667ffffff66ee6fffffff7",
  "7f777fffffff6f66e6fe6ff7fe66666e666fff77766e666e6e66677f7f7f6e66fffffff66ef66eeeeef664",
  "c65666eff464c6d464c6f564c76fffffff75d7d464c6f564df4666f66c76c744f4c64c64c64464ff4f64c6",
  "6ffffff464f64464c6fecfffdeefeffccccfdcccffcdcccfffffffffcccfdfcccffdcccfdfeeefeefeefed",
  "dddfffcccfffdddfdfcccffffffffccccffccccfc6444c5666fffcccccd4444c45444c6fffffff444cc444",
  "4dfdfcccc777ff7c564c4ffffffc444c44444f4f445c6ffffffcccccc4444f4f4f4f5ff66fff44cfdf444f",
  "4f444f6fffffff444fcf44ffff444fff666f6f564f4f4f4f4fffffff444f4f444fffffffff444f4f666f66",
  "444456666ef55ff5f444445544446fffffff5555d44444f544445777f77cf644f444444f444444444f4f4f",
  "446ffffff4f4444444f44eccccdeefeefcccccdcccccfdccccffffffffcccccccfccfdddddfeeeeeecdecc",
  "ccccccccccccfccccfcfcccceffffffcccccceeeeeeedcccdefeeefcdcccdcdccfcddccfefffffffdfcccc",
  "fcccfddcdccffefeeffffffefeefecdcccfcdccffffeeeeg18/7777f7ffffff666e6f666667766666fffff",
  "ff6666effffff766776666666e76666666666e666666666f6f66667ffffff666666eeeefeeefced6666ff4",
  "66cff466464566466fffffff6647c46f46ff66464f77777cf6464f6f46fc664744664f4g12/4664f446646",
  "464444df666ff444c4f44444c54444efffffff555fd44444f5444fc66666fc5644c44444cc44f4c4444fcf",
  "4444effffff44444d444f4ce66667e666efeeeeefe6666ff66666fffffff66f6ee6666ff66766e66666e76",
  "666e666f6e66666fffffff77777ffffffe66666e66ff66444c5666fef444ccdffffff5444dffffffff444c",
  "c4444cff444c46666efc564d44f44c4c444c46666fff666e6ffffff4445c44444cfe44465e666ffc44c6fc",
  "4f464dccceefffffff4456cc4446fd555ffe66676c56464d55575c44464c444f4f44466ffffffc44464df5",
  "575e4f4f5eefeffc4fffdc4f4g15/4f4fcccfdffd4f4f4e6f6f6ffffffcff4f4c4f4f4c4f4fff6fff6ffff",
  "ffc4f4ffc4f4f4644c4566feefddddddcccccc544c46fffffff44c4c444c4f544c44666e66d57d554f4c44",
  "c44f44444cf4f44c4fffffff444c446f6f6ffccccdfeeeefdccccddcccccdcccfffffffffcccccdcfcffdc",
  "ccccfeeeefddecccffffffdcfcccdcccfcg12/dcccccffffff65444f6766ef654c4f65f447f54446ffffff",
  "f5444effffffff4446676666ffffff67666fe544466544f6f54447ffffff654446654456ffffffeeefef64",
  "fc4decccccg13/4c44ceccccf7fc444f6e666e7e666ffffffe4c44464cff4fcccceffffff64c44475d5556",
  "c445dffffff5d5f5d4f4f4c5c444efffffffc454ccccccf5c444c6e676ecf644f4c444ccc444c5d55fdfc4",
  "44effffff4c444cffffff6676676676efccdccdf45444545446fffffff454fcffffff5f544466766fcdfcc",
  "c44f444c454f4fffffff45546ffffff445444445444"]

/-- Packed bitset 2 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask2 : Nat := sunMask% [
  "7f7fff6667efffffffe6f7g27/6f77f67f7effffffff7f7g10/eg21/6767ffffdffdefffefffdfefcfcfef",
  "dg18/dffffdfdffdeeefeefdefeddcfffcffffffffdffcg18/edffefffff45f7ffffffeeefe6cc45g19/dd",
  "fffd6cd44e6fef6ffffffd5fdf5ffffffffeff6f6ee7g21/5g11/dffdc6ffffdddg15/7fdfff5ffffd677f",
  "feg19/55ffff67g17/7ffeffdg45/dfdddffffffffdffdfddfdg33/ddfdfffffcdffffefffffddf7fffcff",
  "ffdg20/6feeef7ffe6fffefff7fef4g40/55ffffffffdddfffd55fffdf7g16/5fffff555fff7f7ffff5dg1",
  "5/dg22/df5dffdfcffeeeefffdddffecccffdfddg15/ddfffecdcfeeeffffffdfffdg11/ccg23/dddg19/e",
  "efc47ff5d5g19/7e5ffd6efef7edff55fcfffdfffffffe7cfffeff7g13/ef5d4g17/efffffff77f7f7g15/",
  "7ffffe7667fe766fff7f7fff7f7fffffff7fffff7f77g13/eg118/deefeffffceffcfcfffffddg15/dfdff",
  "fffffffeeefeeffeffddfdg11/dfdfeeeg26/77fffffffeefee76eg28/eee777fffe776eg14/6f6feg20/7",
  "7g220/dfcg10/dcfeefccffdffdg14/dfdfffffddffeefeeedfccffffdg36/efffffcdefffffffffcdffff",
  "fefddg17/dfffdfdfddffffeeffffffeg12/ddg27/7f7ff7g12/eeeeef777f77g18/777f77766fe6ffffff",
  "f6fff7fffffff66ff6feff77g24/eeeeffffeefff66f777f777g20/67677f777ffff6677g13/666f7g18/e",
  "7f7f7ff7ffff77g10/65ffff7g17/55ffff76ffff6fffff57ffff5g11/4fffff6g17/54g18/efffffffff7",
  "f777g13/7ff7ff6f766eefefef7f7f7f7fff7g30/effff6ff7fcfffefeffffddfffffffff7dg16/7dffff6",
  "cc4fffeefff6cddfffef6ffffffff6effff6ef7g20/5f7dee6fffffcfffffffffddg17/dff7fffffffee7f",
  "76ffffffddfff5ffffffff4ff4g30/eefeffffffffeefcg21/dfdfffff4f4f7fff7g11/cg13/6g24/7f676",
  "effeg13/5d5f7g14/55d7fffffff777f77f5fd55cffff4g14/6f7g26/efeefffdddddffcccg19/dfdfffee",
  "ccffeeeeffffecdg44/7f5fffffffffdfdg12/7g28/77g20/7ff7ff7f77g16/77ffffffeeefffffffdg38/",
  "6ef6eefef6g14/4cffefeeg15/7fdf7d7f5f5dg10/ddef5f4d7f777g16/dff5f544cff777fef745g15/ddf",
  "dff767g19/7f7f6ff776ffffddcdfffdcdg30/777feffdffcdd7f4g15/777g20/"]

/-- Packed bitset 3 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask3 : Nat := sunMask% [
  "ffffffeeefefffffffeeg60/eg21/efeg13/efffffffffefeg27/dg10/dffeffcfffeffffffffdg25/efff",
  "ffdg13/efcecdg24/dfdfdg27/eg45/ceffffffdg17/dfffdg30/ddffffeg21/eg48/dfffdffffffffdffd",
  "g47/ddffffeg12/cg27/eeg10/efffffffcg41/dg14/dfffffdg38/dg46/dffeeg10/ecfcffdg53/ccg45/",
  "eefecfffdfdg21/dg10/dffddfcfffdfffffffeg22/efffeg53/eeg48/eg139/dg16/dg23/dg17/eg40/ef",
  "feeg28/eeefffffffffeeg263/dg47/dg10/ecg41/efffffddg20/dg21/dfdfdg13/eg12/ddg94/eg46/eg",
  "44/eg76/dg29/eg10/dfffffdg11/cg80/eg59/dg45/eedefffffffffeddg20/eeg25/dg19/dg17/dg23/d",
  "g46/eeg10/eeg23/dg27/eg13/eg29/effeg33/dg16/dffddfffffdg14/eg133/dg110/eeg70/ccffffeeg",
  "25/dg58/edg15/dffffffeg42/dg38/dffcg43/"]

/-- Packed bitset 4 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask4 : Nat := sunMask% [
  "ffffff6e6feg69/eg21/7g19/dfeg26/dffffffdg10/dffeg15/dg31/dg10/eeffffdd5g19/ddffffeeff6",
  "g26/eff7g42/dfffffdfdg21/dg30/ddg75/dffddg51/dfdfffffddg11/dfffffdffffdg20/efeeeffffff",
  "fffeg48/ddfffffffffddffff5dg22/5g18/ddg38/dfddffffdffeeeefffdddffffddffdfdg16/ddfffefd",
  "cg10/dg15/ccg23/dddg22/ddfffdddg19/7f5g10/dffd5g13/e7g23/5ddg17/eg28/7fffff7e6ffffffff",
  "f7f7g21/7g134/effeffffffffdfffffffddg15/dfdg17/eg50/7g13/77g29/eeefffffffff6eg39/7g223",
  "/dg10/ddffffdg29/ddffffffffdfcdg47/ddg10/cffffffffddg21/dfdfdg55/7ffff7g108/effffffffe",
  "g67/7g23/7ffffffff7g11/7g29/6g28/cg43/eg35/7e7fffffffff7f7g41/7g15/ddg10/dg17/dffffffd",
  "efffffffffdfdg50/7fffffdfffffffffddg17/dg70/eeg35/dfffffffff7g61/eg16/dddg17/ddg15/dfd",
  "d5g49/effefffdddddffdddg19/dfdfffeeccg10/ecdg156/eeefffffffdg62/ccg143/76ffffddddfffdd",
  "dg37/dffcdg21/7g20/"]

/-- Packed bitset 5 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask5 : Nat := sunMask% [
  "fffffffeeg45/eg25/eg21/eg10/defffffffdfeg26/dg11/eefeeffffedfcfffeffffffffdg21/efffeff",
  "fff47f7ffffffffeg26/dfffff7ff77g31/7ff7g33/dffddfffffdfdg21/dg30/ddg26/eg48/dffddg11/d",
  "ffffdg42/ddg11/df7fffdffffdg20/7fffff7ffe6fffefffffef4g40/55ffffffffddfffff5dfffff7g16",
  "/5fffff555fff7f7ffff5dg40/7fffffdfffffffffdfdfffffdffdffdg23/dg14/dg11/ddg48/d57ff7d5g",
  "19/7ffffdfefef7fdff55fcfffdfffffffe7dg20/ef7f6g17/efffffff7ffff7g21/7667ff766fff7f7g22",
  "/7g13/eg119/eefeg16/ddg15/dfdfffffffffeeefefffefffdfdg11/dg41/eefff77g29/eeefffffffff6",
  "eg39/7g223/dg10/ddffffffffdffdg14/dfdfffffddg16/dg42/ddefffffffffcffffffffddg17/dfffdf",
  "ffddffffeeffffffeg41/7ffff7g42/77ff77776feffffffff6fff7fffffff66ffffffff7g24/efeeffffe",
  "effff7ffffff77g22/77fff77g22/67g23/7fffffffff77g10/7fffff7g17/55ffff7g17/5g11/4g43/eg2",
  "7/7ff7ffef767eefefef7f7f7f7g55/dg11/dg17/dfffffdfcfffffffffdfdg46/7fff7fffffcfffffffff",
  "ddg17/dff7ffffffffeg10/ddfff5ffffffff4g33/eeg35/dfdfffffdfefffff7g11/eg40/67feg16/5dff",
  "7g14/5dd7g14/5fd55g20/7f7g33/dddddffdddg19/dfdfffefccffefeeffffecdg46/7g24/7g28/77g20/",
  "7fffff7f77g24/eeefffffffdg38/6effeg19/4cg27/7ffffdg10/ddff7f5f7f777g27/777g21/dg27/7ff",
  "f6ff776fffffdddg36/77fffffdffcdf7g17/7f7g20/"]

/-- Packed bitset 6 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask6 : Nat := sunMask% [
  "fefcffffffffefecffcefcfffffdg21/efeffeffeffdffffffeeeffcedcffceeg21/eefffffddffdffffff",
  "ffdfefffcfeg14/cffecfcg11/eefeeffeffdfcffeeffffffffeffcg22/effdfc6567eeff77ee6fe5ec4g1",
  "4/deeeffdeffff7ff7fffffffddfcfdfffffff7ee766ffef6f7ff7g14/7fffffefefffffeffeefefffefef",
  "eg13/efefeeefefffefeffeefefefffeg38/effefefdfdg33/ddfdfffffffdffddffffffffdffffdddddff",
  "fffffdffdg34/6ffff56dfdf56d4g14/dffddf46dfff7fd5df76f66f56cffffecc4g39/eefffffffffef6f",
  "ffee7fffff7g10/eeeffe6fffff67efff6f6ffefffffeff6fff6f6fffef6fff77g17/ee7d5ffff777ff7f5",
  "f5ff5575ffddg11/dfdfffffff77f75f777f7fffffff555fffdd577ff57fffff7f7g13/777f7f7f7f77g12",
  "/6cf447f55557fffffffdcefdffffff76f65df6fef7f5f6f5f64fcdffffff6464fdg18/6f7f6f7fee67fff",
  "fff6efe6fffffff77f77g11/eefffffffff66e66e666ffffff6ef6e6f6e67677f7f7f7ff7g13/eefeffff6",
  "ce766feff7e4c6d46cc6f57ddf7ffffffffdffdcecdffdffdfe666fe6d76eff4f4ce4e6fe76467fffffff7",
  "7g12/767f6ffcfffdfefefffeccffeccfffdfddfffffffffddffdfcfcfffffffffeeefefffeffddddfffcc",
  "cfffffdfdg25/c4ce5f7fffffceccdfc44c5f5f5d7ffffffffcecdf44cfffffccdfffffff57cf5fffffffc",
  "44f7f4e4f5g19/e7ffffefff7fff7fff66efff666g15/eeffff76ffff6f6fff666f7f76ff7fefeffffffff",
  "f666f7g19/67eff7c4ff5666ffffdffffeccfedffdg11/dffd64ffff56g10/dfefff444feff44ff64ceff4",
  "fffff7g12/767ffefeeeeffffefffecccdffffffdddddffffffffcceccccfcffdffddffeefeeffeefddcce",
  "ecccecdg25/eefeeefdffedefefffedcfcdddcffcdddg15/cfcfffdfffdcffefeeffffffefeffecdcfdfef",
  "eg27/7f7ff7ffffff666eef66e66f777f7ffffffffeeeeeffffff77f77g14/666efe66676666ef6fff777g",
  "12/eefefefffcfde7e6ffe76cfff7effcf7f5g10/effccff6fff7f6fef777ffdf64f7f7fdffd7fcffc765f",
  "6g19/7fefefc6fedf77fffffffcff4fffdg13/dfffdf44ffff6fffcf6efeff56ffdf55fddfffffff4g23/6",
  "ffefffff77f7f7ffeefeeffffffff7f777fffffffeffeef6ff7ff6f76feefeeef7f6f7f7fff7e6fe7g32/e",
  "6cffffeffffc4cfffffffffd55fffffffffcfffcfc44fffff4fcffffffff64ffff44f4fc4ff6fe66ffff77",
  "f7g19/efc65f77fffe44e6fffffffddfdg10/effecc447g13/d7f4ffd557f5ffffffff64f4g27/cf7eefef",
  "ffefffdcef4g19/dcefdffdff6fefffff7ffffffcff6f4def4f6cg23/eefefefd4c6f66feg14/5fff77fff",
  "ffffcceccf4cc7g13/d57df5ff5ce4ee6f76fffffff77f7g13/6fff6ffdcfedg12/deccccddddfffffffff",
  "cceccfffffffffeeefefeeffffcfdffffffdcfeg34/7f7f777fff777fff77ff77f77ff7g24/77ff77fffff",
  "f777g10/77ff7f77f77g12/777f7ffffffffeefffffff5ffccffcg13/deffcfccg10/6ef6ef7eg10/eef7e",
  "f4effcg24/7f5efdffffffff5f5dffffff5f5f5fffffffffdfdccffeff5ff64cff777fff76ffffffffef56",
  "fe5f7ffdff777g19/7e7f6f7777fffcfdcdf6f6ef5f755ffffffffcfeffffffff5ff44d77ff6fddfefd76f",
  "7eef47ffefffffff7777g19/"]

/-- Packed bitset 7 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask7 : Nat := sunMask% [
  "fefcffffffffefecffcefcfffffdg21/efeffeffeffdffffffeeeffcedcffceeg21/eefffffddffdffffff",
  "ffdfefffcfeg14/cffecfcg11/eefeeffeffdfcffeeffffffffeffcg22/effdfc6567eeff77ee6f65ec4g1",
  "4/deeeffdefff77ff7fffffffddfcfdfffffff7ee766ffef6f7ff7g14/7fffffefefffffeffeefefffefef",
  "eg13/efefeeefefffefeffeefefefffeg38/effefefdfdg33/ddfdfffffffdffddffffffffdffffdddddff",
  "fffffdffdg34/6ffff56dfdf56d4g14/dffddf46dfff7fd5df76f66f56cffffecc4g39/eefffffffffef6f",
  "ffee7fffff7g10/eeeffe6fffff67efff6f6ffefffffeff6fff6f6fffef6fff77g17/ee7d5ffff777ff7f5",
  "f5ff5575ffddg11/dfdfffffff77f75f777f7fffffff555fffdd577ff57fffff7f7g13/777f7f7f7f77g12",
  "/6cf447f55557fffffffdcefdffffff76f65df6fef7f5f6f5f64fcdffffff6464fdg18/6f7f6f7fee67fff",
  "fff66fe6fffffff77f77g11/eefffffffff66e66e666ffffff6ef6e6f6e67677f7f7f7ff7g13/eefeffff6",
  "ce766feff7e4c6d46cc6f57ddf7ffffffffdffdcecdffdffdfe666fe6d76eff4f4ce4e6fe76467fffffff7",
  "7g12/767f6ffcfffdfefefffeccffeccfffdfddfffffffffddffdfcfcfffffffffeeefefffeffddddfffcc",
  "cfffffdfdg25/c4ce5f7fffffceccdf444c5f5f5d7ffffffffcecdf44cfffffccdfffffff57cf5fffffffc",
  "44f7f4e4f5g19/67ffffefff7fff7fff66efff666g15/eeffff76ffff6f6fff666f7f76ff7fefeffffffff",
  "f666f7g19/67eff7c4ff5666ffffdffffeccfedffdg11/dffd64ffff56g10/dfefff444feff44ff644eff4",
  "f7fff7g12/767ffefeeeeffffefffecccdffffffdddddffffffffcceccccfcffdffddffeefeeffeefddcce",
  "ecccecdg25/eefeeefdffedefefffedcfcdddcffcdddg15/cfcfffdfffdcffefeeffffffefeffecdcfdfef",
  "eg27/7f7ff7ffffff666eef66e66f777f7ffffffffeeeeeffffff77f77g14/666efe66676666ef6fff777g",
  "12/eefefefffcfde7e6ffe76cfff7effcf7f5g10/effccff6fff7f6fef777ffdf64f7f7fdffd7fcffc765f",
  "6g19/7fefefc6fedf77fffffffcff4fffdg13/dfffdf44ffff6fffcf6efeff56ffdf55fddfffffff4g23/6",
  "ffefffff77f7f7ffeefeeffffffff7f777fffffffeffeef6ff7ff6f76feefeeef7f6f7f7fff7e6fe7g32/e",
  "6cffffeffffc4cfffffffffd55fffffffffcfffcfc44fffff4fcffffffff64ffff44f4fc4ff6fe66ffff77",
  "f7g19/efc65f77fffe44e6fffffffddfdg10/effecc447g13/d7f4ffd557f5ffffffff64f4g27/cf7eefef",
  "ffefffdcef4g19/dcefdffdff6fefffff7ffffffcff6f4def4f6cg23/eefefefd4c6f66feg14/5fff77fff",
  "ffffcceccf4cc7g13/d57df5ff5ce4e66f76fffffff77f7g13/6fff6ffdcfedg12/deccccddddfffffffff",
  "cceccfffffffffeeefefeeffffcfdffffffdcfeg34/7f7f777fff777fff77ff77f77ff7g24/77ff77fffff",
  "f777fffffffff777ff7f77f77g12/777f7ffffffffeefffffff5ffccffcg13/deffcfccg10/6ef6ef7eg10",
  "/6ef7ef4effcg24/7f5efdffffffff5f5dffffff5f5f5fffffffffdfdccffeff5ff64cff777fff76ffffff",
  "ffef56fe5f7ffdff777g19/7e7f6f7777fffcfdcdf6f6ef5f755ffffffffcfeffffffff5ff44d77ff6fddf",
  "efd76f7eef47ffefffffff7777g19/"]

/-- Packed bitset 8 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask8 : Nat := sunMask% [
  "g27/dg26/eg12/efffffffdfffeg22/eefffffffffdffffffffdfffffdg22/dg11/eefeeffeffdfcfffeg3",
  "4/efffff67g37/dfffff7ff7g20/7ff7ffffffff7ff7g14/7g58/effffeg47/eg48/dffddg16/dg55/df5f",
  "fdg20/5fffff7fffff7ffe6f5fcfffffcf4g58/7fffff7g16/7fffff77ffff7f7g15/7g39/777ffffdfdff",
  "55f5ffdg23/7f75ff77fffffffffd5fffffdfffff5g24/7f7g20/dfdf7g25/6fe5df6fff7fffff5f6fffdf",
  "ffffffcfdg20/ef7f6f7fff67g10/efffffff77g25/76e77e766ffffff6ff7f6fff77ff7fffff7ff7g13/e",
  "fffffffffeff6ffffffffeg38/6eg22/6ffffffff7g14/6ff6ffffffffefefffffffffddfffffddg15/dfd",
  "fffffffffeeefefffeffddfdg42/e7fffffffffecdff5ff5g27/eefffffffff7ef5fffffffff6fffff7g22",
  "/7g116/dg14/dffdffdg21/deg16/ceg11/eg27/effffefffffffffdddfffffffddffdg14/dfdffdffddff",
  "effeeffffffdffefefdfedg26/effeeffffedefffffffffcffffffffddg17/dfffdfffddffffeeffffffef",
  "fffffdffdg31/7ffff7ffffffffeeefffffff777f7g19/77f77g14/6f6ffe7f67ff6ffffffff77g24/efe6",
  "fffffeg11/7g28/77ffff6ef7g15/7g33/77g10/5g23/55ffff6fffff6g11/5g11/4g23/6g120/eg17/77g",
  "16/77fffff6fcffffffff66fffff6f6fffffffff7ffff77f7g25/77fffffcfffffffffdg18/dff7g19/d5f",
  "ff5g42/eefffffffffdfffdg23/dfffffefefffff7fffffffffefcfff4g38/66g16/5fff77g13/5dd7g14/",
  "5fdf5fffdffefff7ffffffff77f7g13/efff6g19/dffdddddddg23/eeefefeeffffefdfffffffdfeg36/7f",
  "7g12/7fffff77ff7g24/77ff77ffffff77g18/7f77g12/7fff7ffffffffeefffffffdg38/6ef7effeg45/7",
  "ffffdg10/ddffffff7f7f7g27/777g16/6g10/7f7g19/7fff6f7777fffffdddg30/7ff66f77fffffdfefd7",
  "7f7fef5g11/777g20/"]

/-- Packed bitset 9 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask9 : Nat := sunMask% [
  "64ff57644545fdfddd5d5f5555f555ffffffc4454fffffff4f5545556d65ffffff44f5f5fcdddf544765ff",
  "ffff4f45f5ffffff46fd6564ffd4655444eccccc5d55575f5555ffffffc4446f64f4c44654447666664444",
  "4544fff44454564455f5755ff566f6feffffff655444f4ff466f6f44feefefffffffd55f55ffffffc44f4f",
  "fcdfcc667f7654fff444ff45f4fff4767f766f4ff5555f5d464ff4ffffff445ff4feffcefeeeeeffdddddf",
  "dddfdfddddffffffcefdcfefdcdcdedccddffdfddecccdeefefefedcdfcecdedffdfddceccffffffffcfdc",
  "cc7ffff7fffddfffdddf5f5557g12/df555fff55575f7557dfffff5f555fffffff7f77775f5f77ffffffff",
  "55f7ffffff5fdfd764ff54ecfdccecdcfcd55555ddddddffffffc4544f64745c46544455746444544f44f4",
  "f4g18/4654f4g12/6cff54f4cff4eccfdc55d75555ff75ffffffc4f65f65fe5456d65454e6f444c6fdffff",
  "ff54d65effffff75df55cefefcffffff44d65464ff4cf44644eccecc555755f55755ffffffc64f4f645644",
  "5656445466f444666744fef4445656444765dfdfddg12/445f44ffffff646447ecfcdd5d75f5557555ffff",
  "ffc4644f6ff44546744554ec7545f64544fff54476575465f5557f5fceecfdffffffcf744f67ff66ffffff",
  "eeeeeef77777777f77ffffffe7eeff6676666677667666666666e766f6f6667676f66767777f776666f6ff",
  "ffff667f666fff6f66e66feefeef77f77f77f7ffffffffe6e66feeffef6ffe6f76e66f6ee67f66f6ff66f6",
  "ff66e76ff7ff7ff6e6ffffffff66f66fffffff646446ffffff555f575f5557ffffffc4444ff45446f676f6",
  "766e6644f44744f4f6445456544f67555f5fceceffffffffc45f467fff467f5555ffcccc5f5555g12/df44",
  "6f7f74445f74447f64645f44455ffcf45f54f65fc5675f5f55ffd5fdffffffdfd464g108/64fff46444f4f",
  "fffffddddfdf555f5ffffffd75dff64f5f4465ff4546ff44f54f544f4fff456f64445ff5d5ff54e44f4fff",
  "fff44f4f464ffcc75555ffddddf75555d55d55dffffffc4444fe4544c46544fd47fee444c4d54f4fc44545",
  "ecf456fffffff4654fcg12/e4ff54e44f44eccfecffffffd55f55ffffffe5ff4fe55f64d75f55d46f64e66",
  "f67e6fff6c45fd6ffffffd75f57e6fff6ffffffc55f4464ff646445f4ecccecddddfd555575ffffffc4546",
  "f64d4644654645f64eff444fff4f4f4445476f44fe555ff755755f5g12/efff67ef6667ffeeffff7f7fff7",
  "777ffffffef6e6feffeefef7f67ff7777ef6e67ffffffef7f77ef6767ffffffefe6f7fffffffff667f4ff4",
  "4f44456fcccccf55555f7f777fffffff54f4ff45446f6fc44f4f464fffffff4f4f5fffffff44565fffffff",
  "e44f4fffffff67f6665ff44755555efccdc755f75g12/e5c45f75f4444ff444ddecfc45544547f4fc45545",
  "e45456555df5557c4f6ffffff45544464ff546f6445ecfccf557555757555ffffffd5755f747444467444f",
  "fffff6464ff4ff6f4447f5f666767777ff756f4f4g13/4ff4fe44f44eccfccd5df55ddffddffffffc64f4f",
  "ec5f64c65fc6d4ff64e44f45d4fff4ffffffcf4ff5d55f5dd75ff5fffffff45f44f5ff55ecfdccecffcc75",
  "f57ff5f555ffffffe4f44fecfcccffffff74f4f6ffffff6cf6f474f456effdef75ff5566f4f4ffffff64f4",
  "c46fff66664544eccdccffffff5d5555ffffffc4454ff45d445755f5ffffff44f545ccfdff667f76ffffff",
  "d55f554667f4ffffff445545fdffddecceccfddddddffdddddddddffffffeeeeeffcdceccefcccdcececff",
  "cccdcffdfcccdcdg25/dfdcdff7ff66677666effeee7777ff7777f7fffffff776ff67f6fe6776e77776666",
  "7f66767fff66776767f77677f7f77g18/66fffc67445ceffcddffdddd57d75dffffffce44g14/76667e464",
  "6ff67f4fc4e545e46c5fd575f5d4644g14/66fff4fffffffedccc775557575555ffffffc6754feedcde465",
  "444f67574ffffff46f4f44e54f65655657f5f556675f4g12/7fff6e75664cfdecccddfddd5575ddfffffff",
  "5644ff57c4c57744d556ffc5de44d57f4fe55755e77676ff7ff7ff764fcfffffffdfccf"]

/-- Packed bitset 10 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask10 : Nat := sunMask% [
  "64ff55644545fddddd555f5555f555ffffffc4454fffffff4f5545556565ffffff44f5f5fcdddf444565ff",
  "ffff4f45f5ffffff44f54564ff54645444eccccc5555555f5555ffffffc4444f64f4444654447666664444",
  "4544fff44454564455f5555ff566f6f6ffffff455444f4ff446f4f44eeefefffffff555f55ffffffc44f4f",
  "ecdfcc667f7654fff444ff45f4fff4667f764f4ff5555f55464ff4ffffff445ff4feffccfeeeeeffdddddf",
  "dddfdfddddffffffcefdcfefdcdccedccddffdfdcecccdeefefefedcdfcecdeddfdfddceccffffffffcfdc",
  "cc7ffff7fffddfffdddf5f5557g12/df555fff55575f5557dffdff5f555fffffff7f77775f5f77ffffff5f",
  "55f7ffffff5f5f5764ff54ecddccecdcfc555555ddddddffffffc4544f64545446544455746444544f44f4",
  "f4g18/4654f4g12/64ff54f4cff4eccfdc55d75555df55ffffffc4d65f65f65446d65454e6f444c6f5ffff",
  "ff44d656ffffff55df55cefefcffffff44d65464ff44f44644eccecc555755f55755ffffffc44f4f645644",
  "4656445466f444464544f6f4445656444765dfdfddg12/445f44ffffff646445ecfcdd5575f5557555ffff",
  "ffc4644f6ff44546744554647545f44544fff54474574465f5557f5fceecfdffffff4f744f66ff66ffffff",
  "eeeeee777777777777ffffffe766ff66766666776676666666666766f6f6667676f66767777f776666f6ff",
  "ffff667f666fff6f66e66feefeef77f77f77f7ffffffffe6e66feeffef6ff66f76e66f66e67f66f6ff66f6",
  "ff66e76ff7ff7ff6e6ffffffff66f66fffffff644446ffffff555f575f5557ffffffc4444ff45446f676f6",
  "76666644f44744f4f6445456444f67555f57ceccffffffff445f467fff447f5555ffcccc5f5555g12/df44",
  "4f7f54445f54445f64645f44455ff4f45f54f65f45655f5f55ff55f5ffffff5f5444g108/64fff46444f4f",
  "fffffddddfdf555f5ffffffd555ff64f5f4465ff4546ff44f54f544f4fff454f64445ff555ff54644f4fff",
  "fff44f4f464ff4c75555dfddddd55555d55555dffffffc4444f64544c46544f547f6c44444d44f4fc44545",
  "e4f456fffffff4654fcg12/e4ff54e44f44eccfccffffffd55f55ffffffc5ff4fe55f44d75f55d46f64e66",
  "f67e6fff6c45f56ffffffd55f55e6fff6ffffffc55f4464ff646445f4ecccecddddfd555575ffffffc4546",
  "f6454644654645f646ff444f5f4f4f4445476f44f6555ff755755f5g12/efff67ef6667efeeffff7f7fff7",
  "777ffffffef666feffeefef7f67ff7777ef6667ffffffef7f77ef6767ffffffef66f7fffffffff667f4ff4",
  "4f44454fcccccf55555f77777fffffff54f4ff45444f6f444f4f464fffffff4f4f5fffffff44565fffffff",
  "644f4fffffff67f6665ff44755555edccdc555f55g12/c5445f65f44447f444ddecfc45544545f4f445545",
  "6454565555f554744f4ffffff45544464ff546f6445ecfccf557555557555ffffffd5755f647444467444f",
  "fffff4464ff4ff4f4447f5f666767777ff746f4f4g13/4ff4fe44f44eccfccd55f55ddffddffffffc44f4f",
  "e45f44c65f44d4ff64c44f45c4fff4ffffffcf4ff5d55f55d75ff5fffffff45f44f5ff55ecfdccecffcc75",
  "f55f75f555ffffffe4f44fecfcccffffff74f4f4ffffff64f4f464f456effdef75ff5566f4f4ffffff64f4",
  "446fff66644544eccdccffffff555555ffffffc4454ff455445755f5ffffff44f545ccfdff667f76ffffff",
  "555f554645f4ffffff445545fdffddecccccfddddddffdddddddddffffffeeeeeffcdccccedcccdcececff",
  "cccdcffdfcccdcdg25/cfdcdff7ff66677666effeee7777ff7777f7ffffffe776ff67f6f66776677776666",
  "7f66767fff6677676677767777f77g18/66fffc67445ceffcddffdddd57555dffffffc644g14/76667e464",
  "4fd47f4fc46545e46457d575f5d4644g14/66fff4ffffffeedccc575555575555ffffffc6554feedcdc465",
  "444f67574ffffff46f4f44654f64655655f5f554655f4g12/77ff6e75644cfdecccddfddd55755dffffffd",
  "5644ff5744c57744d556ffc55644d55f4fc55755e77676ff7ff7ff764fcfffffffdfccf"]

/-- Packed bitset 11 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask11 : Nat := sunMask% [
  "7fffffff45cffffddfdffffffff55g29/efffffffeffffffffddfffcg11/6fffffffff7g11/effffeefcff",
  "fdfffffdg31/efeeefefefcffffecfffffffdg14/eg16/57ff7fffffffeg42/6ffff55fffff5ffff7fff4f",
  "f7ffff7fff6ff6ffffffff7g17/dffdffffffdfdffdg32/dfeg15/dffdg24/7ffffffffdffffffffdffddg",
  "21/7ff7g12/7f55dg10/7ffff7ff7ffffffff7fffffffff7fdfd7ffffddffffcdfffffdfffffdffffdg29/",
  "e6fffeeffffef4g23/7g16/55ffdffdffffddfff755ffff75g17/7fffffffff7f7fffffdfffffffff7g28/",
  "df5dffff5dffdfddffdfdffff755ff5755g14/7777ffffffff7ff7ff7777fffff7ffff5ffffff5g20/5f55",
  "ffffffff74cfeffcddff75fdfffdddg12/7fff7g10/ef7efff45fffff5ffffffff75f5g20/755f7g11/eff",
  "eefffffff7ffff7g12/7ff777fffffffff6667ff7f7ffffffeffe7ffffff7ffff77fffff6g129/ddffffff",
  "fdfffdfffddg41/dg38/7fffff7fffffffeeefff77g40/66effffefefff6ffffeg24/7g115/dg17/dffdff",
  "dg30/efffffeg13/cg26/dffffddffffffffdfdffffddfffffdg33/ddddfffcfcffffdg35/55ffffffefff",
  "efffffffff5ff5g14/7f77ffffffff7f66ff7f67efffffffffdg18/effffffff5f557ffff7g39/7f7fffff",
  "fff6feg10/6f7eff6ffff6fffffff77ff7ff7g18/effefffffeg11/77g28/7f7g16/7ffff7f7g11/7fffff",
  "ffff7f7fffff7ff5g11/7ff7fffff7g17/7g11/eg11/7ffffffffcg23/7g12/5dfeffcdg29/77fffffffff",
  "efeeff4f7dffdfffffc5g18/6fffffffff557g112/7fef6fffefcfffffffffdg21/77g10/76ffffffdffff",
  "7g20/7ff7g17/7effdffeg14/5f7g29/6g11/efff5g13/7g22/77ff4ddcfffdddffffff5fdd57g16/77g18",
  "/cfffffefff7fffffffff7f7fff6ff7g16/ddffffffffdddddffdddg32/eeefffcecdcffffccffcdg145/e",
  "fefdfffffdfffffdg33/6fffff6g13/dfffefffff7g129/7fff7fff76fcfffdddg38/7ffffffccddffcfeg",
  "20/7g15/"]

/-- Packed bitset 12 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask12 : Nat := sunMask% [
  "ffffffff77g70/eg21/7g19/dg65/dg32/7g74/eff7g48/dg146/7g11/7ffff7g32/dg11/dg10/dg34/eg4",
  "9/5g10/dffff7g43/dfffffffff7g28/dfddg14/dfdg59/dg29/dg16/efffff7fffffddg35/d5g15/df5g2",
  "1/5df7g44/7g17/7f7g17/7g158/ddg86/7g13/77g41/6g11/7g29/7g232/dfdg46/ddg11/dg36/dg20/dg",
  "77/dfdd7ffff7g185/7g21/7f7ffffffff7g11/7g102/eg47/7f7g41/7g116/7fffffdfffffffffdg88/7g",
  "21/dg47/7g37/7g18/dfdg59/7g35/ddddg45/eddg166/dg63/eg135/7fffffff77fffffdddg45/dfdg42/"]

/-- Packed bitset 13 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask13 : Nat := sunMask% [
  "ffffffffefeg47/eg21/eg41/dg41/efefffffffeg13/dg31/d7g53/eg23/7g38/dffdffffffdfdg53/dg4",
  "5/dffddg37/7ff7dg10/7ffff7g21/7fffd7fffffdffffeffffffdfffffdffffdg29/e6fffefffffefcg40",
  "/d5g16/dg34/7fffffffdfffffffff7g28/dfddffffdfffffffffdfdfffffdfffffdg47/dg27/dfdg22/df",
  "ffffdddg27/ef7efffd5fffffdffffffff75f5g20/75df7g15/eg40/7e67ff7f7g17/7g150/dfffffffddg",
  "41/dg58/7g42/6fffffffefff6g29/7g115/dg17/dffdffdg36/eg13/eg26/dffffdfffffffffdfdg11/dg",
  "40/dffffffdg35/ddg10/efffffffffdffdg28/eeffffffefffffffffdg31/7ffff7g50/6feg10/6ffeff6",
  "ffff6ffffffff7g75/7g23/7f7g21/7f7fffff7ff7g14/7g99/eg41/efefff7f7fffffffffeg31/7g114/e",
  "f6fffffcfffffffffdg34/6ffffffdg47/eg20/dg31/7g11/efff7g37/7g18/dg41/cfffffeg13/7g35/dd",
  "dddffdddg32/eeeffffedddffffcg152/efffffffdg39/eg19/dfffeg135/7fffffff76fffffdddg45/cdd",
  "dffcfeg36/"]

/-- Packed bitset 14 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask14 : Nat := sunMask% [
  "ffffffff47dfffffdg11/dg51/dg11/6fffffffff7g19/dfffffffffdg35/efefffffffffdfffffffdg35/",
  "7g71/dg11/6ff6ffffffff7g27/dg37/dg92/7g12/7f77g11/7g42/dffffffdg10/dg34/eg91/7g17/dfff",
  "ffffff7g28/dfddffffffffdfdfffdfdg59/dffffffdg22/ddfffffffff6dffffedg11/dg35/d7g39/7g22",
  "8/dg15/dg87/7g55/76g11/7g29/7g234/dg47/dg69/dg17/7ff7g14/7ff7g10/dg18/effffffff5fd7g45",
  "/7f7g44/7ff7g107/7fffffffff7f7g117/7dffffedg30/7g15/7f7g10/dg18/6fffffffff7f7g122/dfff",
  "ffffffdg22/7g44/7ff7g87/7g13/7g35/dg29/7g47/7g26/dfddg44/cefdg226/dfffffffff7g137/77ff",
  "ffffddg47/dg26/7g15/"]

/-- Packed bitset 15 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask15 : Nat := sunMask% [
  "ffffffff4feg17/dg29/eg17/dfffdg11/6fffffffff7g23/dfffffdg41/dg49/7g50/effffddfffffdg20",
  "/effeffffffff7g27/dffffdg32/dg107/dg12/7g42/cg17/dg29/eefffffffffefeg58/55fffffdg17/7f",
  "ffffffff7g17/7g28/df5dffffffffdfddg10/55ffdfddg15/777ffffffff7g19/5ffffffdg20/7f55ffff",
  "fffff6cg17/dg28/effffffdg40/7g236/dg95/7g55/effffffffeg33/7g246/dg40/efcg65/dg28/eefff",
  "fffeg28/eg68/7g31/77ff7g72/7g37/7fffffffff7f7g118/dg46/efeefffffdffffffffeg19/eg126/eg",
  "17/dg22/7g11/effffffdg25/7ff7g18/eg52/eg15/7g13/7g29/cg54/cfffffeg22/7g30/dfffddg38/cf",
  "fddffffcg166/dg33/7g19/dfffffffff7g194/dfffefeg36/"]

/-- Packed bitset 16 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask16 : Nat := sunMask% [
  "feff5f7ecfefffffdf7fff7ffff75g25/7fffeffffffffef7fffeffdffeffefffffffffefffffffffeefff",
  "ffdfffdffffffefcfffdddfffdffffdg12/ecfffcfffffffeefeecceffdccfffcg11/dfffffffefffeffff",
  "ffefdfecffffef6fefe6g31/ddffcg13/dff55fffffff7ff766ffff7f7ff7ff7eff6ffffffcddffffeffcf",
  "feffeeffdfddffffdfdfdfddg12/efdffcg12/dedfdffffffffeffdfdeffedfffffffeg12/dfccfffff7ff",
  "ffffffdfff5fdf77g36/5fd77g10/7775fff77g34/effcfefff5ff5fddffdg13/74fffeffffff7fff6e54f",
  "eff5ffefeg19/7fff7g13/dffddffffffefcffdf5ff5755ff75g12/e5ff76ffffff7ef6fe4ccffdffffffd",
  "4f6fefffffff7fff7g12/ccdfdcffff5df7f7f7fddfdff5df55fddfddg24/7ff7ffdff77755ffffddf7775",
  "5ff75g18/dddfddffffff6ff6e7fcffdd5dfff5ddffddg24/7effff4ff655f4fffdd5f7d7ddfffdfffffff",
  "eefffffffffcffecfffff67ffffffeeeeefffffff77fff7g24/7ee66effffff6ef6fee6f676f7f7f7f7ff7",
  "ff7g10/eeffefffff6f66eefffefeef7fff7f77g16/eeg10/7eeeff6eeeff6efeffe6ffff66ff6ff7ff7ff",
  "6efffffffffeeffeg19/ddffffdg18/dg22/ddfffffdg28/ddffffffffc7ffd7f5ffcecdffdfd5g23/4fff",
  "ffffff6eeffc6d5fffffcfffffffff7g22/dffdg109/cfff566cff4ffffffdddffdfddffdg12/74fffcg12",
  "/5fdffd46fffff4fff64cfffffffff7feeff6ffffffdcfffcfcffcdfffffffddfdfffffffddffdg13/ecff",
  "fcfffffffeffeeffffffdcfffccfffdfcfffeffffffffefffeg13/cffddffdffdecdfedfffffffddffdg12",
  "/efdffcfffffffeefeefeefffeefffeccffdg14/efffeg13/efff566f7ffeeceedffdffd77d775g31/6c6f",
  "ff6f6fce6f676f6ffe5f7ff77f7g20/77fff7f7g10/7ffff777g27/7ffffff77g10/77fff7f7g11/7g13/c",
  "ffc5f7d7f7ffdecdfdfff5f7f7f7g13/4fff7fffffffef6effffffff5fffdfffffff4f7edfffffffeg11/e",
  "ffeg223/e6cff5eccfffffffffddg16/ecfff6fffffffeffffe4ffffd5fffcffffffcffff5fffffff7fff7",
  "g13/dfff5eefffcfcfffdfdfffffff7f5g13/cfffcfffffffefefeffffffecfefcfcf6f6eg10/7feg20/67",
  "7fcffcg12/5fffd5g14/df74g16/55cfffffefff76g10/7fffeff7ffffffcfdfcffdffddfffffffddfdddf",
  "ffdddddfdg14/cdffcfffffffeeeefffcedddffffdg40/777ffff7ffffff77fffff7fff7g12/77g10/7fff",
  "7fffffff77fffff7ff7fffff77ffff77g19/efffdffeffdffffddffffdd77ff5dg24/7eef7ee6efff67fff",
  "efeffde7ffffdf7fffff7g128/6ffffffffdfecdg36/7fffff5df65d57f6fed5f77eg10/7g14/dfecf"]

/-- Packed bitset 17 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask17 : Nat := sunMask% [
  "ffffffffefffffffdg11/dg29/eg17/dg36/dffffffefdg41/efeeffefffeffffcg11/dg28/ef7g57/55g1",
  "0/7ffffff7ffff7g33/dffdffffffdfdg33/dg52/7g12/dffff7g36/5fd7g11/7g54/5fffffdg29/6efffe",
  "fffffefeg58/7fffff77g27/7g17/7g36/dffff7ffffdfdfffff5fffdfdg34/77fdfffffdfff7g54/7ffff",
  "ddg30/eff655fffffdg11/dg28/6fffffffeffeefffffff7ffff7g26/e66eg15/e7ffffff7ffff7g23/ef7",
  "ffffffffeeg39/efff7ffeff7g21/7g37/dfffffdg87/cfffffffffeecdfffffdg38/d6fdg155/dg12/dff",
  "ffdg36/dfffffcg55/dfdg11/dg42/cffffdg35/ddffffffefffefffffffffdffdg28/eeffffffefffffff",
  "ffdg36/7g21/777g39/6ffeff67ffffff7ffff77g130/c5g10/cdfffff5fffff7g28/eg12/dg258/efefff",
  "efcfffffffffdg41/dg16/7g29/7eg10/dg53/cfff7g13/7g42/5fffd5g16/7g25/efff7g11/7g33/dfddd",
  "fffdddfdg29/eeefffdeddg46/7f7g22/7g28/7fffffff7fffffffff7ffffff7ffff77g26/efffffffdfff",
  "ffddg32/effeefeg13/dffffffdg136/6g12/dg45/edd7ff7feg36/"]

/-- Packed bitset 18 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask18 : Nat := sunMask% [
  "ffffffffdg58/eg34/eeg24/dg21/ecg11/eefeefceffdecfffdg11/dg22/eeffffff6feff6g49/dfff5ff",
  "fffff7ff7ffffffff7ff7g13/eg16/eg10/dfffdffdg14/dg61/eg19/5fdff7g38/d7g11/7ff5g48/5ff5g",
  "20/cg14/6ef4fefffffeg60/7fffff7g25/7ff7ff7g14/7g13/7g25/7f7g10/df5ffddfdg25/7g11/5dfff",
  "fddf7fff5g37/6f7ffffff5dfff7g31/effffcff6f5f6fffdffffffddg22/effeg27/7g40/6efefff7f77f",
  "f7f7f7f7ff7g25/7feeffffffff7fff7f7g29/7fefff7feeff7ffeffffffff7fffffffff7g17/eg19/ddff",
  "ffdg18/dg22/ddfffffdg54/dfd5g38/d6f5g15/7g140/66cfffffffffdfdg22/6g16/5fdfff46fffff5ff",
  "ffccfffffffff7g42/ddffdg13/ecg11/efffeffffffdcffffdg43/dffdg13/ddffdg14/dg13/eeffefffe",
  "fffffddffdg37/76f7g14/77f777g31/7f7fff6f6fff7f77ff6fff7ffff77g134/d7f7g11/5f7f7g15/6g1",
  "1/efeeg20/6f7g249/7dg15/dg17/eg17/e6ffffd5g10/effff5g30/effffcg31/eg11/efefefffffffffe",
  "fdfff7ffeg10/7g24/7ffffeg12/5ffff5g14/dg20/5g10/7g25/eg29/dddg28/eeeffffdefdg48/7ffff7",
  "ffffff77fffff7g28/7fff7fffffff77fffff7ff7ffffff7ffff7g27/eg13/ddg31/eef7ef6eg13/dfffff",
  "fdf7g184/7fffffddfffd77f7ffd5g34/"]

/-- Packed bitset 19 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask19 : Nat := sunMask% [
  "ffffffffcfeg11/7g35/eg17/dg15/eg33/dg41/dg43/dfffffffff7g57/ddg10/7g11/7fffeffeg72/dfd",
  "g20/dg84/dfdg12/7g42/eg11/5g35/6eg70/57g23/7fffffffff7g14/dff7g28/dfddfffffffff7g12/55",
  "g36/dg11/dfff7ffffffdg20/dfddfffffffff6eg49/cfffdg239/7g37/dg111/d5g38/cfdg39/dg117/ef",
  "fffeg53/dg41/dg166/eeg35/eg100/77g134/dg14/5g23/7g10/eg271/eg40/7g12/eg34/7g18/eg52/eg",
  "15/7g13/7g26/dffcg60/eg22/7ffffffffdg21/dfffddg38/cffdg48/7g51/7g17/7g11/77g40/ddg32/e",
  "ffeefeg13/dffffffdg240/"]

/-- Packed bitset 20 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask20 : Nat := sunMask% [
  "ffffffffcg83/efffffffffeg23/dg23/effffeffffffffefeedfeffdg29/eg10/ecffffff6ffff6g53/dg",
  "10/77g10/7g13/cg27/dg53/dffffffdg22/dg19/7fff77g36/dfdg12/777g52/5g24/eg10/6eg70/5g24/",
  "6fffffffff6feefefffffffffdff7g13/7g16/dcfffffffff7f7g10/55g48/dg29/dffffdffffff6ff6fff",
  "fffff5g41/cg11/dff7dg15/efffffffffcffeg58/e66eg16/7g11/7g13/efffefffffffffefffffffff7f",
  "ff7g39/eg25/7fffeg13/eg19/dg83/dg62/6feffcffdg41/dg114/7g11/dg43/dffdg23/7fffff7ffffff",
  "dffffdg42/effffeg11/eg12/dg22/eg20/dffdg35/eg10/eeffeg32/eg236/d7g47/eeg271/efcff7g30/",
  "effffeg12/eg53/effffdg35/efffffffffefeg15/7f7g11/7g29/eg65/7g17/7ffffffcg61/eeefffcffd",
  "g48/7ffff7g46/7g17/7g11/7g41/dg33/effeefeg13/dffffffdg192/dg14/77g29/df"]

/-- Packed bitset 21 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask21 : Nat := sunMask% [
  "ffffffff47efffffffff7g55/dfffdg11/7fffffffff7g121/7g55/ddffffff7g11/5fdfddffeffeffffff",
  "7f7ff7g62/cfeg15/dffdffffffffeg59/7f77g14/dfdfffffff7ff77g37/efffcg11/d5g21/7g14/efffe",
  "g30/eg34/75g22/77g24/dff7g28/d75dffffffff4fffffffffdffff5g23/7g12/eg19/dffdg20/7ff5fff",
  "ffffff6cg34/77g17/cg11/5g11/5g16/77g181/7ff7g12/7g13/7ff77fffffff7g77/5g29/7f5fdffffff",
  "fdfffd5g38/cfcg15/dfffdfdfdg15/dff7g238/dg41/ddffffffeg81/77g47/6g11/7g45/7f7g40/77ff7",
  "ff7g21/7g85/7fffffffff777g117/7dg36/7g12/eg14/7dfffffffdfffd7fffff6fffffffff7f7g118/cg",
  "35/77g16/cg19/dfdf5fff7ff7ffffffff5fdg76/7g13/7g27/7g62/7g11/dg10/6g18/eg11/dffffdg38/",
  "cfedg38/dfdfffffff7f7g33/7ff7g26/7fff7fffffffff7ff7g40/dg37/eg15/dfffffffff7f5g145/dff",
  "fddg41/dffffff7ff77g15/7g15/"]

/-- Packed bitset 22 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask22 : Nat := sunMask% [
  "ffffffff57g70/dg11/7g131/7g75/7g10/effffffff7g95/eg59/7ff7g27/7g42/dg84/eg59/7g27/7g28",
  "/dfddffffffffdg74/dg23/dfffffffff6dg94/7g224/7g77/7g29/7g472/7g47/6g11/7g45/7f7g44/7ff",
  "7g107/7fffffffff7f7g117/7dg36/7g27/7dg18/7fffffffff7f7g118/dg36/7g44/7ff7g87/7g127/6g1",
  "16/dfdg185/dg231/7g15/"]

/-- Packed bitset 23 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask23 : Nat := sunMask% [
  "ffffffffcfeg65/dg25/7g177/ddffffff7g11/7fffffffeffeg74/dfeg18/dg71/7g14/dfffffffff7ff7",
  "g127/eg34/7g24/7g24/dff7g28/df5dffffffffdg38/7g59/5fffffffff6cg53/cg11/dg28/77g181/7g1",
  "5/7g13/7fff7g171/efeg331/eg81/77g47/6g11/7g88/77fffff7g238/dg49/eg34/eg167/7g47/7g87/7",
  "g13/7g90/7g22/6g18/eg55/cfedg48/7g35/7g29/7fff7g12/7g94/dg247/"]

/-- Packed bitset 24 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask24 : Nat := sunMask% [
  "ffffffffd7g70/dg219/5ffffdfffffeg167/7g27/7g127/eg34/7g52/7g28/d77fffffffffdg98/5fffff",
  "ffff6g35/7g42/7g16/77g181/7ff7g12/7g13/7fff7fffffff7g77/5g29/7g389/eg82/7g47/6g11/7g95",
  "/7g107/7fffffffff777g192/dg215/dfdffffffff7ffffffffdg78/7g13/7g102/dg10/eg116/dg435/"]

/-- Packed bitset 25 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask25 : Nat := sunMask% [
  "ffffffffdfeg270/dg18/5fdffdfffffeffffff7ffff7g62/cfeg27/eg62/7g14/dg12/7g55/7g71/eg34/",
  "75g23/7g24/dff7g28/d77dffffffffcfffffffffdffff5g36/eg46/5fffffffff6g78/7g16/77g181/7ff",
  "7g12/7g13/7fff7fffffff7g77/5g419/eg130/6g11/7g88/77fffff7g288/eg23/dg10/eg130/eg53/eg1",
  "9/dfdffffffff7ffffffffdg78/7g13/7g90/7g11/dg41/dffffdg38/cfedg48/7g35/7ff7g26/7g16/7g3",
  "06/7ff7g32/"]

/-- Packed bitset 26 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask26 : Nat := sunMask% [
  "ffffffffcf6fffffff7fff7g17/5g17/6g17/dg13/6ff7g128/6fefe6g52/ddffffff7ffff6ffffff5fdfd",
  "fffeffeffffff4fdff6g22/dg13/cfffeg18/dffdfcg11/dfdffffdffffffeg11/dfffcg40/77ffff7f7g1",
  "4/dfffffffff7ff7f7dg35/efffceg10/57g15/64g16/66effffeg25/effffeg30/5fff57g12/effe7ffff",
  "ff7ffffffffe6fcefefffffffff5ff6deffffff7ffff7g14/d654ffffffffdff5g11/5g12/dg10/7g11/dg",
  "42/dffff5ffffff6ff64fffffff5g17/cfff5g17/7fefffcfffffff4ff6dfdg11/eg11/cff66g181/7ff7g",
  "12/7g13/7fff7fffffff7fffd7ffffff5fffd7g34/7g19/dfffff5fff5g13/dfffdg37/dff77ffff7g11/6",
  "6cffcfcg13/dfffffdfdfdg15/d7fdg252/cfffdg31/cffffedg39/55g24/efff6g17/6cg17/6g17/6ffff",
  "ffeffff6g18/dffffdg15/e6g21/dg21/dfff77fff7f7g128/d7dg11/dg17/dffff7g11/7g35/7g236/efc",
  "f46g10/77g16/cffffff7g10/6eefffcg19/dfdfdg15/dfc6ffffffefffccg10/7g13/eff64g16/6feg15/",
  "6d6g10/57eg25/dffcg24/eg35/6ffff6ffffffdfdfff6ffff6ffffff4fdff5ffffffeffeg26/efffeg21/",
  "cfedg48/6ff767g27/6g17/e6feg11/6ff6g12/77g40/ddg12/dg22/eeg11/cfffdfdffffdffff5g166/75",
  "g18/dg12/7ff7g30/df"]

/-- Packed bitset 27 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask27 : Nat := sunMask% [
  "ffffffffcfefffffff7g39/eg17/dg145/6fefeg53/ddffffff7g11/5fdfdfffeffeffffff7g27/dg39/df",
  "cg11/dffffffdg22/dg63/dfffffffff7ff7g91/eg35/eg34/57g23/7fffffffff7g14/dff7g28/df55fff",
  "fffffdffdg11/5g23/7g59/5fffffffff6efffffff7g45/cfffffff5fffdg28/7g182/7g15/7g13/7fff7g",
  "19/dg65/dg85/cfcg23/dg15/d7g290/cg93/6g36/eg100/77fffff7g128/d7g47/7g272/eg40/7g11/eeg",
  "23/dfdg27/eg50/7feg15/7g13/7g29/cg60/6g11/dg10/6ffffff7g11/eg55/cfedg48/7g51/7g13/7g16",
  "/7g40/ddg35/eeg15/dg11/dg199/7ff7g32/"]

/-- Packed bitset 28 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask28 : Nat := sunMask% [
  "ffffffffcfffffffff7g203/6fffe6g53/dffffff7ffff6ffffffffdfdffffffeffffffcffffeg22/dg39/",
  "dg13/dffffffdg22/dg63/dg12/7f7g36/efffeeg10/7g17/7g16/eeeg35/eg34/dg33/eeffeg11/dfffdg",
  "29/ddffffffffdff5g11/5g78/dffffdffffff6fffefffffff5g21/7g17/7feg11/4ff7dg25/cg185/7g15",
  "/7g37/5g39/7g25/dfff5g13/dfffdg58/6eeg28/dg18/dg256/dg31/cg93/eg36/eg51/eeg43/dg139/d7",
  "g12/dg307/efcff7g72/dfdg27/efffecg10/7g16/64g16/6feg15/7d7g10/77g26/dffcg60/6ffff6ffff",
  "ffdfdffffffff7ffffffcg45/eg21/cffdg48/7ffff7g46/7g13/7g15/7g78/eeg11/dfffdg11/dg166/77",
  "g31/7ff7g30/df"]

/-- Packed bitset 29 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask29 : Nat := sunMask% [
  "ffffffffcfeg47/eg163/6fefeg54/dffffff7ffff7ffffff5fdfffffeffeffffff7ffff7g36/dg22/dffd",
  "feg18/dg71/7g14/dg14/7g36/eg16/7g35/eg35/eg30/dfff77g16/7ffffff7ffffffffeffdefefffffff",
  "ffdffeg28/df75ffffffffdg14/5g12/dg22/dg58/efffffff7g21/7g23/efffffff7g33/7g181/7g15/7g",
  "13/7fff7fffffff7g11/7ffff7g34/7g25/5fff7g55/dg22/dg24/dfdg17/dffdg288/cg93/6dg17/7g17/",
  "6g11/7g224/dg321/efffeg47/6eefffeg19/dfdg17/dff7g77/7g11/7g90/7ffff7ffffffdg17/7ffff7f",
  "fffffeg55/cfedg48/7g51/7g13/7g16/7g41/dg35/eeg195/7g18/dg12/7g35/"]

/-- Packed bitset 30 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask30 : Nat := sunMask% [
  "ffffffffcfeg47/eg167/e6g53/dg11/6ffffffffdffffffffeg11/eg62/dg20/dg142/eeg28/7g17/eeff",
  "ffeg30/eg68/eg50/dffffffffdff5g11/5g23/7g364/7g42/7g34/7g29/7g126/dg293/eg40/77g46/6g1",
  "8/7g17/6g11/eg224/dg323/effeg11/7g83/eg11/dg10/7g17/7g36/7g10/77g29/cg65/6g17/6g11/dg6",
  "2/cfedg52/67g46/6g29/7g78/eg28/7g167/7g67/"]

/-- Packed bitset 31 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask31 : Nat := sunMask% [
  "ffffff4ec7fc4ecffc4fcff80ac3fd0ac3fa8bd3fbffdff92bf3fe3fe3fe5ac3f89bdff91fd3fb6ec7fc1b",
  "f3fb0aeffe6fe3fb8aebf8ffffff139f110f8f00068f000f8f0102ff12ffffffa28f00229f003eaf22128f",
  "0013bf11339f13ffffff02af1303bf3402ff098aaf88ffffff43920422bf27fe9fff8f9205ffffff0ad287",
  "829f2403b206ffffff529214ffffff179317ffffff02935f02b22402920c8aba8cfffffffa8202fa8f00ff",
  "9f00fa8681fa8212fedfc2fa8f10fa962ffab222fa8210fb9313fb9313fa92f4fb9317faa22ffa8208faea",
  "8afffffffa8200428f20068f00ffffff0282120ac282939f15139311baa22a929200fb931157f757228204",
  "02821722a23422a22ag12/22a322abaffaffffff22a22322a2322ee6a2afaf2233b3337ba222f6e666ffff",
  "ff33bf33ffffff22a23326b2263fb33baaaaafffffff028250028f3006cf520282110282f20ae292928f10",
  "0292103aa23a3aa232ffffff13f393ffffff0282d302a274028f188aaa98fffffff39311ffffff57df5513",
  "f3199b9b9f1bd3939f9ff177d7553bb333f3b3331b93f313933333bf1537931313b33557d7ff9bbf99ffff",
  "ff0a964003cf40068f600286411397571fd7d3ffffff029650baa6621f864413b7551397d322c6c402c653",
  "8aaeec028648caaef8g12/028f000f8f00f2820f8e8a9a0ac3c2838f000f92003aa222128200139b111393",
  "1f22a22e02831306a62c028208ceeeccffffff1fa2001f9f001fcf001f82f3ff8212ffffff9f8f409fb300",
  "bfaffa5fc6441f9b115fd7577f820c1f8213bfaaae3ff22a9faf88fffffff39b1f139ff517dff5139b17f7",
  "9ff71bdbb7939f151f9b15fbbb371bfb17179b15139b17339b1513fb1f1fbb3d139b1d9bbb9dg12/038f80",
  "0f8f8f0382c503829a0fc286ffffff079a803fa2b21382a41b9fb1ffffff37828f0bf29313b3b5038a898b",
  "ea88g114/028faf82ff28068f24f2822112c3320ac2a282af28f292f2ffffff128260fffffff393f3ae8aa",
  "f02823302a22462862f9bfbb9ffffffcaf7028aaf04ffffff8aa7f1aaa612fae68fceef468eb60fbaa6bff",
  "fffff9bbf1f9fb7f3eaa626aeae93faa6248abe08ceeeccffffff139311028f011f9f118a8a89028212fff",
  "ffffecfcc0292003ab222128240139b3113d3172296a606831312a2240a8208g12/8acace8acf8effffff8",
  "aca8d8afada8bcacaffffff8bda8dffffffdffa889bdb999bdb9beafacc9fdb9b8aeaac8adafa8fea88fff",
  "fff8a8a989a9fdafeafba8a8a9dffffff8aca9aca8f98ffffffbaaabafaaaba9bdb999b9f9baa8a9ccecfd",
  "ffaaabc8a8b998bfe99fffffffa9780f29f84f69f80f2b6a9fb9e9efaff83f29f80f2fe84fabea2ff97f5f",
  "39f91f3ffb3f296c4ff9edbf6b6fcf39faafafefbg114/028282939f93268f9202838b8aaa9b2ac282828f",
  "cf0292867aa2b256c6c63fb3b713939b2282a60af29313b3ff9282aeaaaafbffffff8282f1828ff0a68ff0",
  "8282ffb2a2f2cecff68a8fff82d2f0ffffff9292f49393f1f3fff3aaf2f48282fb82b2f4ffffff8afaf8ff",
  "ffff0af70402ff82f6ff102ff60113f712faff82f2ff8422f6223af6a212ff0f13f71f17f71722f60403f6",
  "3322f62462f62ag12/57c6f4cfcfccffcf4447c6c557d7574fc6c6cfcffd5fd644ffffff57c64457d77fff",
  "d75767ceff47c65767ef6647d64fcfeedcffffff13fb5f029f08ffffff028a0946ce5e0ada8afffffff3bb",
  "bb3aaa3a128a083fbb3bffffff23aa0c028a1bg24/13df51dfdfdd17ff11139f1913ff131bdff3f7df11ff",
  "ffffbbbf37f39f1113bf1f13ff1fffdf55f3ff1b13bf37179f199bbf99fffffff3824f139f11068f0f8282",
  "410283120bc68fc6cf450293003aa222b2a22213933113931322820402825302af2506820afeefccg12/32",
  "cf0126ef23ffffff46d6570ac2838fcf1102d6813af223ffffff13d3113bd3fb32c24502f21323e22703f2",
  "1daaea89ffffff139311139f31ffffff139b119b9b9f3bd3939b9ff91f93113bf3b713931f33b3b333b333",
  "f3931d1b9313ffffff339f19dbbbd9"]

/-- Packed bitset 32 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask32 : Nat := sunMask% [
  "ffffff4ec7fc4ecffc0fcff80ac3f90ac3fa0ac3fbffdff92af3fa3ae3fa1ac3f81bd3f91bd3fb6ec7fc1b",
  "f3fb0aeffc2fe3fb8aebf8ffffff139f110f8f00068f000f8f0102ff12ffffff828f00029f003aaf22128f",
  "00139f11139f13ffffff028f1302af3402ff098aaf88ffffff02920422bf27fe9fff0f9205ffffff0ad287",
  "829f04029204ffffff129214ffffff139317ffffff02931f02b22402920c8aba8cfffffffa8200fa8f00ff",
  "8f00fa8201fa8212facf82fa8f10fa920ffaa222fa8210fb9311fb9313fa82f4fb9313faa22ffa8208faaa",
  "88fffffff28200028f00068f00ffffff0282120ac282939f111393113aa222128200f3931157d757228204",
  "02821302a23422a22ag12/22a222aaaffaffffff22a22322a2322ae2a2afaf2233b3333aa222f6e666ffff",
  "ff33bf33ffffff22a23322a2263fb33baaaaafffffff028210028f10068f100282110282f20ac292828f10",
  "0292103aa23232a232ffffff13f313ffffff02821302a234028f188aaa98fffffff39311ffffff57df5513",
  "f3119b9b9b1bd3939f9ff157d7553bb333f3b3331393f1139313339f1513931313b33557d7fd9bbb99ffff",
  "ff028640028f40068f400286411397531fd7d3ffffff0296503aa6621f8640139751139753228644028653",
  "8aaeec0286488aaef8g12/028f000f8f00f2820f8a8a9a0ac382828f000f92003aa2221282001393111393",
  "1f22a22602831302a224028208ceeeccffffff1f82001f8f001f8f001f82f1ff8212ffffff9f8f001f9300",
  "bfaffa5fc6441f93115fd7573f82041f8213bfaaae3ff22a9faf88fffffff39b1f139ff5179ff5139b15f3",
  "9bf71bdb97939f151f9b15fbbb3713fb15139b15139b17339b1513fb171fbb35139b1d9bbb9dg12/038f80",
  "0f8f8f0382810382920fc282ffffff0392803ba2b2138280139f91ffffff23828f03f29313b3b50382898b",
  "aa88g114/028f2f02ff20068f20f282210283320ac2a2828f20f292f0ffffff128220fffffff393f3aa8aa",
  "f02823302a22402822f9bfbb9ffffff8af6008aaf00ffffff8aa6f18aa612fae68fceef448ab60fbaa63ff",
  "fffff9bbf1f9fb7f3aaa6268aa613faa6248aa608ceeeccffffff139311028f011f9f118a8a89028212fff",
  "ffffecfcc0292003aa22212820013931113931322820402831302a224028208g12/8aca888acf88ffffff8",
  "aca898afa9a8aca8affffff8ada89ffffff9ffa889bdb999bdb9baafa8c9fdb9b8aeaac8acaf88fea88fff",
  "fff8a8a988a8f98feafba8a8a99ffffff8aca9a8a8f98ffffffbaaababaaaba9b9b999b9f9baa8a9ccecfd",
  "ffaaabc8a8b998afa99fffffff29680f29f80f69f80f29681fa9e9afadf83f29f80f2f680fab6a2ff97f1f",
  "39791f3ffb3f29684ff9e9bf2b6f4f29f88fafefbg114/028282139f93068f920282838a8a9b0ac282828f",
  "8f0292823aa2b256c6c63fb3b313939322828602f29313b3ff02828aaaaafbffffff8282f1828ff0868ff0",
  "8282ffa2a2f2cecff68a8fff8292f0ffffff9282f09393f1f3fff3a2f2f48282f382a2f4ffffff8afaf8ff",
  "ffff02f60002ff00f6ff100ff60102f712faff82f2ff0022f6223af62212ff0f13f71f13f71322f60402f6",
  "1302f62422f62ag12/47c6f4cfcfccffcf4447c64557d7574fc6c6cfcffd47d644ffffff57c64457d75ff7",
  "d75767c6ff47c65767ef6647c64fcfeedcffffff13fb1f028f08ffffff028a0946ce5e0aca8afffffff3bb",
  "3b3aaa3a128a083fbb3bffffff228a0c028a1bg24/139f11dfdfdd17ff11139f1113ff131bdff3f39f11ff",
  "ffff3bbf33f39f11139f1f13ff1ff7df55f3ff1313bf35139f199bbf99fffffff2820f139f11068f0f0282",
  "010283120ac28fc6cf450293003aa22232a22213931113931322820402821302af25028208feefccg12/02",
  "cf0126ef23ffffff46c6570ac2838fcf1102d2013af223ffffff13d31113d3f322c20502f21322e22702f2",
  "198aea89ffffff139311139f11ffffff1393119b9b9b1bd3939b9ff91f93113bf33313931f33b33333b333",
  "f39315139313ffffff139f199bbb99"]

/-- Packed bitset 33 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask33 : Nat := sunMask% [
  "ffffffffdfffeeffffefcg10/affffbfdbffffffffaffbfffffbfffafbg10/dbg14/aeefffffffffaeg16/",
  "8fff01cecfcg19/a2ffb0a2ff10beff2ag29/7a7g10/8bbf8cffffffeffff477ff77g18/cfffcfd7ff75e7",
  "ff6fffffff57fff5ffffff77ff77fffffff7ff7g26/abff2faff04ffff88fffffffabf3ffedfcfff9f3ffa",
  "ff2ffbff2afabffafffffffbdf9ffafff4fbbf77fabg10/bff8efffffffefffff6ff66fe8f88g24/17f315",
  "bafbae92b3g14/66ff44g30/eaaffaabfffag13/2af7f7ff7ffafaff273f77bfff6fef6e6g26/a6b6g26/6",
  "7ff76feeg10/7ffffeefefff6ef7666f6f67ef6fe7ee6f6ffffff77f7fffffffff7f7f7g12/eefffefffff",
  "ff3f7g10/dfdffffffffbdfff7bdfdf9fdfff77f75f3bf37ffff3ffffffff13d3ffb3ff5ffffb7g13/9bg1",
  "0/ag11/8effe9fffffff7bf5f1ff7ffffffff86f651beff6b5ff6f5ffffff17b7d3bffecffffffffeaefff",
  "fffffcfbeg14/72ff23g13/eafbfbffbffffffff3ff2f2g18/33b33ff6f66ef3bf3bf7f7g22/eef6ffff66",
  "ffffeeffffffffeg11/effeffff66fffffe7feef6ffffff7ffff77ffefffffff7ffeg13/eefffffff7ffff",
  "93fff59fdg10/79fff9bdfbfd3ff3fbffffffbff3fbbfff7ffffffd39f17b3ff15f3ff3fbfbfffffffff9b",
  "bf9dg16/ccff8fcffffffff38fffffc28g10/aa2fff2baf3a2f4g13/7f29ffbfbbbg17/cg114/a2g10/cec",
  "faefffffff2ff7f5fdfff82ff78f6f2f2ffffff16e2f0fffffff7d3f3eefffff7f777a2e2ffffffff9ffbb",
  "dfffffffbf7fa9bff9dg13/aaf9ffae68fceeffe8ef68ffaffbg13/9fb7fbeaf6aeffffbbfaa6ffffffffe",
  "efeeeffffffffdffdcefffdg13/ecg11/cffc8afb98fefffedeeefdffffff9bdb9faafebfffbbbfbabag20",
  "/aecaff8eff8eg13/affdf8bdacfffffff9ffbddffffffdffafaffffffdfdfdfeafaccfffbbbaaeaffffff",
  "ffcffedcg115/b97f0ffff84feffc8fffffffb9f9ffffffff29ff0f6fec4fefeaafff7f5g13/2f6ccfffff",
  "ff6f6g128/bf82ff9bffffbe8g10/aafff3acaff9affff3af2f6ffffff5ee6ffffffff1b9ffb3afff6fbf3",
  "f3bbb3ffffffffbabaffffffffb39ff18effffaeaffbfffffff6effffeefff8a8fffc6f6f4ffffffd6f6f4",
  "g12/aaf2f4fbbbfbb3b3g20/aff7f4baffa2feffbag10/3ffaffaffaffb4aaf622fff6eg16/7f7afff2cfb",
  "f733fafeg22/effeg20/df5f7fdfdfdfcffddffffcffffff5ffff5g10/776g13/efffffffffcfffddg31/e",
  "cfdfeefaeg10/bfbfefafbffeaf8g53/7g11/bfffffff3ff3f7ffffff7fff3ffffffbbff3fffbffbffffff",
  "f3ff3fffff77f3ff3bg12/bbbfbffffffff7c7ff57ff5dfecfdffffffff7df5f5fd7dfd6cf7d56ff5efef6",
  "7ef6e6feffffff5fd75f77f77df7f77ff6eg27/3afff1aeefabfffffff6df5ffaf38f8fcf3302f6c1g19/b",
  "d3fb32f245fff33ba3e2ffffffffaafag11/3fdf3ffbdg13/bbfdf7bf3ffffffff5ff31d7ff3ffdbbfffff",
  "ffff73b37ffbfb9g19/dbbbdd"]

/-- Packed bitset 34 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask34 : Nat := sunMask% [
  "ffffffffdfffeeffffefcg10/affffbfdbffffffffaffbfffffbfffafbg10/dbg14/aeefffffffffaeg16/",
  "8fff01cecfcg19/a2ffb0a2ff10beff2ag29/7a7g10/8bbf8cffffffeffff477ff77g18/cfffcfd7ff7567",
  "ff6fffffff57fff5ffffff77ff77fffffff7ff7g26/abff2faff04ffff88fffffffabf3ffedfcfff9f3ffa",
  "ff2ffbff2afabffafffffffbdf9ffafff4fbbf77fabg10/bff8efffffffefffff6ff66fe8f88g24/17f315",
  "bafbae92b3g14/66ff44g30/eaaffaabfffag13/2af7f7ff7ffafaff273f77bfff6fef6e6g26/a6b6g26/6",
  "7ff76feeg10/7ffffeefefff6ef7666f6f67ef6fe7ee6f6ffffff77f7fffffffff7f7f7g12/eefffefffff",
  "ff3f7g10/dfdffffffffbdfff7bdfdf9fdfff77f75f3bf37ffff3ffffffff13d3ff33ff5ffffb7g13/9bg1",
  "0/ag11/8effe9fffffff7bf5f1ff7ffffffff06f651beff6b5ff6f5ffffff17b7d3bffecffffffffeaefff",
  "fffffcfbeg14/72ff23g13/eafbfbffbffffffff3ff2f2g18/33b33f76f66ef3bf3bf7f7g22/eef6ffff66",
  "ffffeeffffffffeg11/effeffff66fffffe7feef6ffffff7ffff77ffefffffff7ffeg13/eefffffff7ffff",
  "93fff59fdg10/79fff9bdfbfd3ff3fbffffffbff3fbbfff7ffffffd39f17b3ff15f3ff3fbfbfffffffff9b",
  "bf9dg16/ccff8fcffffffff38fffffc28g10/aa2fff2baf3a2f4g13/7f29ffbfbbbg17/cg114/a2g10/cec",
  "faefffffff2ff7f5fdfff82ff78f6f2f2ffffff16e2f0fffffff7d3f3eefffff7f777a2e2ffffffff9ffbb",
  "dfffffffbf7fa9bff9dg13/aaf9ffae68fceeffe8ef68ffaffbg13/9fb7fbeaf6aeffffbbfaa6ffffffffe",
  "efeeeffffffffdffdcefffdg13/ecg11/cffc8afb98fefffedeeefdffffff9bdb9faafebfffbbbfbabag20",
  "/aecaff8eff8eg13/affdf8bdacfffffff9ffbddffffffdffafaffffffdfdfdfeafaccfffbbbaaeaffffff",
  "ffcffedcg115/b97f0ffff84feffc8fffffffb9f9ffffffff29ff0f6fec4fefeaafff7f5g13/2f6ccfffff",
  "ff6f6g128/bf82ff9bffffbe8g10/aafff3acaff9affff3af2f6ffffff5ee6ffffffff1b9ffb3afff6fbf3",
  "f3bbb3ffffffffbabaffffffffb39ff18effffaeaffbfffffff6effffeefff8a8fffc6f6f4ffffffd6f6f4",
  "g12/aaf2f4fbbbfbb3b3g20/aff7f4baffa2feffbag10/3ffaffaffaffb4aaf622fff6eg16/7f7afff2cfb",
  "f733fafeg22/effeg20/df5f7fdfdfdfcffddffffcffffff5ffff5g10/776g13/efffffffffcfffddg31/e",
  "cfdfeefaeg10/bfbfefafbffeaf8g53/7g11/bfffffff3ff3f7ffffff7fff3ffffffbbff3fffbffbffffff",
  "73ff3fffff77f3ff3bg12/bbbfbffffffff7c7ff57ff5dfecfdffffffff7df5f5fd7dfd6cf7d56ff5e7ef6",
  "7ef6e6feffffff5fd75f77f77df7f77ff6eg27/3afff1aeefabfffffff6df5ffaf38f8fcf3302f6c1g19/b",
  "d3fb32f245fff33ba3e2ffffffffaafag11/3fdf3ffbdg13/bbfdf7bf3ffffffff5ff31d7ff3ffdbbfffff",
  "ffff73b37ffbfb9g19/dbbbdd"]

/-- Packed bitset 35 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask35 : Nat := sunMask% [
  "ffffffffdfffeeffffeg55/dg45/cffffdcecfeg19/eefff4fffffffeffeg30/7g12/cfffecffffffeffff",
  "677ff7g23/dffffffdg13/7fffdfffffff7ff7ffffffff7ff7g30/effffcdffffccg16/cfffdg29/dfdg29",
  "/eeg13/7ff7fffdg27/dg12/7f7g14/77ff7g31/effffeeg29/effffefffffffffefff6feg60/7fffeg18/",
  "effffff76fffeff7ff6ff7g14/7g13/7g12/effffefffffff7f7g30/dg11/df7ff77g16/7fff7ff7fffff7",
  "g13/dg11/eg11/cefffdg24/cefeddfefffffff6fdfffffffff7dg14/eg10/cffeg15/effeg34/eg21/7f7",
  "7ffff7fff7ff7g27/eeffffffefffffeg29/efffffff7feeg14/7g13/eg13/eg39/dg35/dg27/dg21/cdff",
  "cfcg15/cecg10/eeffffefffff6fdg15/7dg24/dg115/7g10/cecg17/dfffc6fffcfeg10/5feffdfffffff",
  "7dfffeefffffffff7feefffffffffdffffdfffffffff7fedfffdg20/eeecfcefffecfffcffeg16/dff7ffe",
  "ff7effffffffeg24/dffddefffdg26/dffcdefffdfeffffdeeefdffffffdfdg16/eg23/effffceffeg21/d",
  "eeg22/eg14/eeffedg140/d7f7ffffcdfeg23/6dff5fefffdfefeeg20/6f7cffffffffeg132/c6ffffffff",
  "fecg16/edfffdefffffefeffffffff5ee6ffffffffdfdfff7efffffffff7g25/7dff5ceg23/eefffcedg15",
  "/d6g16/effff5g30/effffdfefffffeg17/efffffefff5fffffffffeg17/7ffeg12/eg24/eg29/dfdfffdf",
  "fddffffdffffff5ffffdg10/7g15/efffffffffcg42/efeeg14/efefffffefdg53/7g46/7g14/7ff7fffff",
  "77ffff7g27/cfffffffddfecg17/dffffedffdfffffffef67ff6e6g10/dfdffffffdf7fffffeeg27/7ffff",
  "dg22/cfcffff7cefecdg20/d7ff77f755ffff7g32/7fffdg30/dfffdd7ff7ffdg12/7f77g31/"]

/-- Packed bitset 36 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask36 : Nat := sunMask% [
  "g124/9fdfffdg29/bfffffbg43/dfffbg12/77fff7g23/dfd7ff75f7g11/7fffdfffffff7ff7g11/7g30/7",
  "ffff3fffffbg23/3fffff3fffff3g17/bffffff7fffff7g16/bg23/99g24/57ff1ffbffbff3g17/7ff5g36",
  "/bfbfffbg29/773ff7bfffffff7g194/dfffffff7fff5g20/bfffffbffffffff7g13/dbg22/dffffdg24/d",
  "fffddffff7f7ffffdg36/dg18/bfffbg35/bg19/3ff7fffff7ff3ff7g35/7g43/7g17/7g41/dg29/dg29/d",
  "g29/dffffdg16/dg23/9g11/bfffffbbf3g17/7fffffbffbbg148/bg24/9fffffbg11/dg11/bg28/bdffff",
  "fffbfffbdg27/dfdfffffdfff9ffbffbg18/bfbffbfffffbbfbg28/dg34/ddffff9ffffffdffffdffffffd",
  "ffffffbg11/bg239/bg14/dg20/bg214/dg17/5g11/dfffff7g10/7g25/7fffbg30/dfffffd7fffdg29/df",
  "ffffbg29/7ffffbfffffbbg13/bffbffbffb5fbffbbg28/3dfbff33g58/dfdffffddffffdffffff5ffffdg",
  "10/7f7g23/dg124/7g11/bg31/bff3ffffffbfffffff3ff3fffff77f3ff3bg13/bffbg41/dff7ff7dffff5",
  "fffff7g17/dff7fffdg36/7g27/9fdfffb3dffff9g34/3bg31/bffbg31/7fff3f7g18/3g29/bffff"]

/-- Packed bitset 37 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask37 : Nat := sunMask% [
  "ffffffffdg11/dg17/dg35/dg17/eg33/dfdfdg19/eg15/eg47/cfffffffeffff4g24/cfffcg19/dffffdg",
  "10/77g10/7g41/ddg16/dg33/dfdffffffdg84/dg17/7fff77g30/effffeg30/effffefffffffffefeg95/",
  "efffffffffefeg47/efffffffff7g12/dg15/dfdg31/dfdg27/dg11/eg11/dg39/7fdg14/7g16/efffffff",
  "ffcg80/77ffff77fffff7g27/eg53/eg15/7g13/eg33/dg58/7fffff7g18/dg43/cfcg16/6feffeg18/7g2",
  "5/dg126/dfdg39/dffffdffffffffdg14/7g12/dffffdfffffffff7feg28/dfeffffeg24/dffffffff7g73",
  "/eg11/eg14/dg69/dfdfeg183/d7g12/dg34/eeg22/7g143/6g68/7ffff7g32/dffdg26/efffeg40/dg30/",
  "effffdg28/effffffeg27/7f7g10/77g26/eg29/dfdg35/77g14/efffffffffcfffdg37/efffeg16/effff",
  "effdg53/7g46/7g17/7fffff77ffff7g55/dg20/67effefffffffffdfffdf7ff7g10/eg177/7fffffdg14/",
  "77g25/dfffdd"]

/-- Packed bitset 38 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask38 : Nat := sunMask% [
  "g38/dbffffffffeffbfffffbg17/bg48/9fffdfdg19/efffbfffffbg37/eg13/bfafffffffeffff67fff77",
  "g22/dfffffffefffeg12/dffffff7fff77g10/7g27/bffffffffcfffff9g14/dfffffbg14/bffbg20/dffb",
  "fffffbg32/6ff9fbg28/bbfffffafffbbg50/efaffaeffffag14/affffff7ffefbffafffffbffffffffeg2",
  "7/efbeg65/efffffeg59/7g22/dfff7fdfdg11/dffffbg14/7fdg157/bbg14/bfbffffbg11/bfbg21/33ff",
  "ff77fffbf3g27/eff6g20/eg14/effffefffffffffeffeffffff7ffff77g10/7ffeg14/eg46/3g11/3g17/",
  "17g10/3g51/8fffffc7dg10/aabffffbbffbbg17/3ffffffbg147/dfbg24/bfffbfbfffffffffbf9ffffff",
  "ffdffbg15/bg12/bg10/7faffffbg15/af9ffff7dffffffeefff8fffffbg16/7fbfff7bfffffbfffaeg46/",
  "cg14/efffff9g20/dg18/ag30/ag21/dbg13/dg29/dffffbffffbg13/eg130/dg11/bg17/dg29/dg141/e6",
  "g28/eg12/ag20/7fffff7ffff7fffff7g15/ag10/bffbg32/bg38/dffbffffffbg20/efffffffffa7ffffb",
  "g11/7g11/b7fffeabg21/7f7g10/37fffeg22/eg23/df7f7fdfdg35/77g14/efffffffffeg37/efdfeg22/",
  "bffeff8g53/7g24/7g10/bg10/3fffbffbg10/3fffff77ffff3g28/7ff7fff7dg16/5f7ff7dfffff7fffff",
  "dffff67ffffffeg10/df7ff77fffffffffeg27/7fffffffffbg17/9fefffbffffeeg21/dbff7ffbffffff3",
  "fefeaffffffffeffag19/dg14/bfff7ff3g14/7ff3g14/7fb37ffffb9g21/bfff"]

/-- Packed bitset 39 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask39 : Nat := sunMask% [
  "g17/cg12/eefffafffbfbffffffeffbfffffbfffffffffbfffbfffbfbfffffffbfffbffffffefeg17/bfff",
  "dfff9fff9f9fffffeg13/efcfefeebf9g15/bfdg14/effdfcfbfbfffffffceafafffffffeffffe7fff77g2",
  "1/ecfc7dff467f6f7ffffff57f6fdffffffdfdfdffffffff7f77g26/abbfaffff34ffffaffff6e5fa8f3ff",
  "ffff3fb8f3ffab62ffbf223fba7fffbdbg13/5fbb737faafbffa8efefafaaeffffffffbag10/9fa9g18/db",
  "9f3f57b33ffafaafd3b6fffbfbfbg13/2befffffffffaaefeg13/aaffaeffffag13/aaffbeefff6efef767",
  "3b77bfbfff3f7e6fefffffffbbffbffffffffeeffe6b6ffffbffffafeffffffffefffffffff7g10/77f7ff",
  "ffffffeffffef7f6ff6ff7ff67f7ff6g23/6ffffffffefffffffeg10/bbbg10/dffffbffdffb9fdf7ff7dg",
  "11/dg13/db9bffdb9g11/bf1fdbb3ffffffffdbbfbfffffffeeg10/ceffedfffeef57ff57g12/cefeddfef",
  "7677ff6ffdfffddffffffeefecffffffffeeeffcfeefdfffffdg16/b9ffbffbffffffffbfbbfbf3f7fffff",
  "fffb3b1g13/bbbf9fb9bfff7f7fff3b7b3f7b7bfffdffdg14/effeffff76dfdfedfffef7ffcf56g10/55df",
  "f7cfffffff5fe6fcffffffdfffdf7ff6fffff7d7ffefffffffffdfefecffffffffbfffdg15/dfff9ffffff",
  "bb7dfff1ddfbb55fffb37ffffffdf9bdfdffb9ffffb1fffff3fdfbbffdffffdffbbfdg16/91fffffffff6c",
  "5fb8ffbfff287ffffffffba85ffffb3f3b6g15/7f2fffbfe97f3b3bffbfefdg134/dfbfffffffffdffbg11",
  "/9fffbfbg11/dffffffffdffbfffbffffffbbffffbfffdfffffffbdffffffeafffadffffcfffffffafff9f",
  "aaf9ffefedfdfffdfcebf8ffaffbfffffffdbbfdfffbffbeeffaefeee9bfabebfcabefcceefecfffffffbf",
  "bfbffffffdffffdfafff9dafffag11/cdffff9fafafbfbfefaffffffdffbfffefefefeffffdbfaffdafefc",
  "g12/eaeeffcfff9ffffffffbfeefcaffdaebfefaffffffcffe9dg12/dfffdfdbdf9beefeccffff9beeeebf",
  "eafefecfefacffffffffbfffdfffdfffffbffffeg11/e9fff8f9g11/bfffafffdfdfdfdfff9g11/dfffaeb",
  "fdfafffdffefffffffffbg23/bffbg17/dffbfffffff7g18/dfffffdffff7fffbdg125/aag10/bfbbfbffe",
  "bfaaffbfffee6fbffeff2b2a7ffffff77e6feffbbfffbbbbf76ffb6faf6b3fffffffaaffffaabg10/bbfbg",
  "20/bfffffffffdfbfffdffffdg12/dg14/3fdffb7ffdff3ffffffffdffbfdffffffefffff6fffb7feffb9f",
  "fffff73ff73feffe7f3ffa572f623ffffff77g16/76ff25ffffffe7f6bg21/eeffdfffdcffffeffffef55f",
  "df777fffdfcfcffddffedfffffff7feefeffdfffffffff6ffeffffffffefefffcfdeffcffefcg25/6ff7f4",
  "6ef5f6fff9fffffffffbfbf7fff3f77afffffbfffffffff67ff1ff6af1g35/dffffffbf3ff5f73ff537fff",
  "f7g13/bff37ffbffbfbfffffbff9fffff57f3ff1bg13/bbfbg13/5ffff1ffbffff7ff7bd79ff37fffdfd7d",
  "f5557bb537ffb73f7bffbdfbbf9dfdfff77fb77f7bf53d7bfffdf9ffffffffdg12/7ffff1eeffabfffffff",
  "6df57efff8bcffff1defea9g20/dbff7ef2fdf7f613e7e2bfeffeffeeeafdfffffffbfbfbffffb9fffffff",
  "7ff5ffbbf9f7ff3ffffffff7ff33b7bf3bffffffffbbbfbfbbbbbfffb9ffbbf9bfffffffb9ffffbbbfd"]

/-- Packed bitset 40 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask40 : Nat := sunMask% [
  "g17/cg12/eafffafbfbfbffffffeffbfffffbfffffffffbfff9fffbfbfffffffbfffbfbffffefeg17/bfff",
  "dfff9fdf9f9fffffeg13/efcfcfeebf9g13/dfbfdg14/effdfcfbfbfffffffceafafffffffeffffe7fff77",
  "g21/ecfc7dff467f6f7ffffff57f6fdffffffdfdfdffffffff7f77g26/abbfaffff30ffffaffff6e1fa8f3",
  "ffffff3fb8f3ffab62ffbf223fba7fffb9bg13/5fbb737faafbffa8efcfafaaeffffffffbag10/9fa9g18/",
  "d39f3f53b33ffafaafd3b6fffbbbfbg13/2b63ffffffffaaefeg12/eaaffaeffffag12/eaaffb6efff2efe",
  "f7673b773fbfff3f7e6fefffffffbbffbffffffffeeffe6b6ffffbffffafeffffffffefffffffff7g10/77",
  "f7ffffffffeffffef7f6ff6ff7ff67f7ff6g23/6ffffffffefffffffeg10/bbbg10/dfdffbffdffb9f9f7f",
  "f7dg11/dg13/db9bffdb9bff7fff7fffb71fdbb3bfffffffdbbfbfffffffeeg10/ceffedfefeef57ff57g1",
  "2/cefeddfef7677ff6ffdfffddffffffeefecdfffffffeeeffcfeefddffffdg16/b9ffbffbffffffffbfbb",
  "fbf3f3ffffffffb3b1g13/b9bf9fb9bbff7f7fff3b7b3f7b7bfffdffdg14/effeffff76dfdfcdfff6f7ffc",
  "f56ffffffdfff55dff745ffffff5fe6fcffffffdfffdf7ff6fffff757ffefffffffffdfefecffffffffbbf",
  "fdg15/dfff9ffffffbb7dfff15dfbb15fffb37ffffffdf9bdfdffb9ffffb1fffff1fdfbbbfdffffdffbbfd",
  "g16/91fffffffff6c5f38ffbfff287ffffffffba81ffffb3f3b6g15/7f2fffbf693f3b3bffbfefdfffffdg",
  "128/dfbdffffffffdfbbg10/b9fffbfbg11/9ffffffffdbfbfffbffffffbbffffbfffdfffffffbdffffffe",
  "afffacfffdcfffffffafff9eaaf9ffefedfdfffdfcebf8ffaffbfffffffdbbfdfffbffbeeffaefeae9bfab",
  "ebfcabefcceefecfffffffbfbfbffffffdffffdfafff9dafffag11/cdffff9fafafbfbfefaffffffdffbff",
  "fefefefeffffdbfaffdafefcg12/eaeeffcfff9ffffffffafeefcaffdaebfefaffffffcbfe9dg12/dfdfdf",
  "dbdf9beefeccffff9bcaeebfeafefecfefacffffffffbfffdfffdfffffbffffeg11/e9fdf8f9g11/bfffaf",
  "ffdfdfdfdfff9fffffbfffffdfffaebfdf8fffdffefffffffffbg17/bfffffbffbffbg14/dffbfffffff7g",
  "18/dfffffdffff7fffbdg125/aag10/bfbbfaffebfaafbbfff6e6f3ffeff2b2a7ffffff77e6feffbbfffbb",
  "bbb76ffb6faf6b3fffffffaaffffaabg10/bbfbdg14/7ffffbffbffffffdfbfffdff7fdg12/dfbg12/3fdf",
  "fb7ffdfb3ffffffffdffbfdffffffefffff6fffb3feffb9ffffff73ff33feffe7f3ffa562f623ffffff73g",
  "16/66ff25ffffffe3f6bg21/eeffcfffdcffffeffffef55fdf577fffd7cfcffddffeddffffff7feefeffdf",
  "ffffffff6ffeffffffffefefffcfdeffcffefcg25/6ff5f46ef5f6fff9ffffffff7bfbf7fff3f57afffffb",
  "fffffffff67ff1ff6af1g35/dffffffbf3ff5b73ff137ffff7g13/bff37ffbffbfbbffffbff9fffff57f3f",
  "f1bg13/bbfbg13/5fff51ffbffff7ff73579ff37fffdfd7df5557bb517ffb73f7bffbdf9bf9dfdfdf77fb7",
  "7f7bf53d7bfffdf9ffffffffdg12/7ffff1eeffabfffffff6df576fff83cffff1cefe89g20/dbff76f2f5f",
  "7f613e7e2bfcffeffeeeabdfffffffbfbfbffff39fffffff3ff5ffb9f9f7bf3fbffffff7fb33b7bf3bffff",
  "ffffbbbfbfbbbbbfffb9ffbbf9bfffffffb9ffdfbbbfd"]

/-- Packed bitset 41 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask41 : Nat := sunMask% [
  "g35/bg41/bg52/9g29/bg17/dg31/dg45/dfd7fff5f7g11/7g26/7g36/7g11/5g53/7fffff7g40/b9g24/5",
  "7ff3ffbffbff3fffffbfffbg13/bg53/bfffbg11/773ff7bfffffff7g41/bg20/7g11/7f7g15/7f7fffff7",
  "fffff7g54/bg17/bffdffbffffffffdg11/dg13/dfffffdbg29/bg22/dffffdffffff77ff77g12/dfffddf",
  "fff7f7fffffdfffdg11/dg24/dg17/bfffffbg11/bg17/bg13/bfff9fbg11/bfffbg34/77fffffdg10/77g",
  "11/5dfffdfffffff5ffffdg12/7g10/7g12/dffffdg12/dg29/dfffbfdg17/dfffffdfffbg11/bg18/dg29",
  "/7fbffffffffbg11/bfffffbbf3g17/7fffffffff7g148/bg12/bg11/9fffffbg11/dg11/bg28/bg156/dd",
  "ffff9g18/dg282/bffbg264/7fffff7g29/bg30/dfffffdffffdg71/7fffffbfffffff3fffbfffffff3fff",
  "5f7fffbfffffff7g21/dg54/7fff77ffffdfffffffdfffdfffffff7g17/7g23/dffffdg25/7ff7ff7ff7ff",
  "fffdg11/bf7fff3f7g17/77ff5fffff7g42/bffff7ffffffbg22/3ffffffbg10/bfffff77ffff3bg35/3g1",
  "1/bf7fff3ffffdff7ff75ffff5bg17/bg10/77fffffbg17/dg17/bg24/dffff9dfffb9g34/bg26/bffffff",
  "ffbffffffff7ff5ffbg16/7fff3f7fffbffffffffbfffffbffbfffff9g20/bffff"]

/-- Packed bitset 42 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask42 : Nat := sunMask% [
  "g35/bfffffbg35/bg52/9g29/bg17/dg31/dg45/dfdffff577g75/7g11/5g29/7g29/7g40/bbg22/7fffff",
  "fffbffbffffffffbfffbg67/bfffbg10/7773ff7bfffffff7g11/bfffbg25/bg20/7g11/7g17/7g89/dg11",
  "/dg11/dg13/dg39/bg31/77ff77g12/dfffdfffff777fffffdfffdg54/bfffffbg11/bfbg15/3g13/bffff",
  "fbg11/bg38/7ffffffdg10/7g12/ddfffdfffffff5g17/7g23/dffffdg52/dg17/dg36/dg29/7fbfffffff",
  "fbg11/b7ffffbbf3g17/7fffffffff7g148/bg12/bg11/dg29/bg28/bg337/dfffdfffffbg17/bg17/bg17",
  "/9g25/dg36/bffbg20/bg182/bg26/7ffb7fffffff7g14/bff7fff7fffff7g29/bg30/dfffffdffffdg48/",
  "dffffdg12/7ffff7fffff9g11/bfffffff7fff577fff3ffffff77g16/77fff5g54/7fff77g24/7g17/7g28",
  "/dg25/7ff7f77ff7fffff9g11/bf7fff3f77g16/77ff1g48/bffff7ffffffbg22/37g16/bfffff77g41/3g",
  "11/bf7fff3ffffdff7ff75f7ff53g17/9g10/77g23/dg17/bg24/dffffddfffb9g53/dfffffffbfffbg16/",
  "dffbffbg17/bbfbffbg14/bffbbfffffffbg22/"]

/-- Packed bitset 43 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask43 : Nat := sunMask% [
  "g31/efffffffbffffffffeffbfffffbg19/bg46/9fff9f9fffffeg13/efffeffeff9g32/effffefbg10/ef",
  "feg41/dfffdff5effeffffffff7ff7fdg59/7g13/edg11/dffffefffffffffbg29/7feg36/9fag20/b9fbf",
  "fffbbffafbaff3b7g56/effffag13/aafffeeffffefef76fbfffbfffffff7e7fefffffffbbffbg12/e6b6g",
  "58/efffeffefffffeg70/dffffbfffffbdfff7ff7dg11/dg21/dg13/7g14/bg128/bbfffffbffffffffbfb",
  "ffffbg11/bb9g19/b9bfff7f7fff3bfbff7f7g30/7fffffedffffffffcfdg12/dffffcfffffff7fe7fcg12",
  "/7ff7g10/eg14/eg32/dg13/3ffffbffffff3g29/3fffbbg10/bbg30/c7fb8ffffff39g10/aafffffbbf3b",
  "7g15/7f7fffbffbg147/dfbfffffffffdg14/9fffbfbg11/dffffffffdffbg10/bg17/bg18/efffffffaff",
  "fbfaaf9ffeffdfffffffeeff8g24/bffffbffeffbffabeg39/afffbfeg15/dfffff9fffbg33/bfag26/eff",
  "fbffffffffbffeffbg16/effffdg29/dffffbfeeeeffffffffefffaeg139/bffbg17/dg188/bfffbfbg17/",
  "afag21/bg11/afff7g13/afbg46/bffffffffdg29/dffbffffff3g30/b7feffbg11/7ffefffff3ffa5fafe",
  "abg36/eff6g43/7ffdf7fffffdfffcffdffffdg39/efffffffffeg37/efdfeg25/ag22/eeg44/bf3ff7ff3",
  "ffff7g18/bff3fffbffbfffffffbffbfffff77f3ff3g14/bbfbg13/7ffff3g11/bf7ffff7fffdff7fff5ff",
  "ffdffffb7bf7fffbg12/77ff77f7ff77f7g28/7fffffefffabg16/9feffff3fefeedg20/dbff7ff7fdffff",
  "ffe7e2ffffffffeefag27/7ff5ffbbfff7ff7g17/3g24/9g20/bbfff"]

/-- Packed bitset 44 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask44 : Nat := sunMask% [
  "g31/efffbg12/eg28/bg52/9fffffeg13/efffefeeff9g17/dg14/eg16/eeg44/dfeffff477fff7ffffff7",
  "g15/dg62/eg17/efffffffffbg31/eg11/eg59/effaff7fffffffffbg53/eg13/efffbeeffffefff7677ff",
  "fbfffffff7g15/bg78/eg99/dg11/dg53/bg126/bfffffbg11/bg17/9g17/dg17/7f7fffffffffdg22/7ff",
  "fffedg10/7eg10/5dffffcfffffff7g17/7g28/eg52/dfffffbg11/dg30/dg35/7fffffbffffbg11/a7fff",
  "fb3f7g17/7g11/7g146/bg12/bg11/dg29/bg28/bg467/bg203/bbffffebfffffbg16/b7g31/efff7fffff",
  "ffefffffeg57/dg66/6ffff7fefffbg19/7fff576fff3ffffff77g16/77fff5ffffffeg33/deg16/7fffff",
  "dfefffffffffdg37/eg11/effffeg25/6ff7ff7ff5fefff9g11/bf7fff3f77g16/77fffffeg38/dffffffb",
  "f7ff5ff7ffdbg22/37g16/9fffff77g36/7ffff3g11/bf7fffbffffdffffff577ffd3g17/9g10/77fffff7",
  "g30/7ffff3ffffbbg28/b9g24/7ffffdg49/7ff5fffff9g47/bg25/"]

/-- Packed bitset 45 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask45 : Nat := sunMask% [
  "ffffffffcg24/7ffffd3g22/cbg11/bfffff7g10/effffff3g24/bfffffdg11/9g11/aaffffffffafaaff8",
  "f8affffffffdfdg11/9bg11/bffbf8affffffffbfa6ffffb7g44/9ffdg10/b7ffffffff9fdfffbffefffff",
  "dfffffcffffffffbffffffffefffffdg14/dg20/affdg11/dffbfffffdff9fffffbg24/7fefffff6g14/cf",
  "7fffffffffbfb7g14/9babfffffffff7f7ffff3fffbfbg27/efeefffffeg14/e67fffe7fffffffefffffff",
  "feeeeffefeg30/efff7g24/bfffffdfffffffff8fffffffbfffffbfffffffffaeffffbg13/dfffffffffbg",
  "18/edfffffffffdff1g11/5ffffffffdfffffdffffffff3g17/bg17/7g23/9g124/37g14/bbbffffbffffb",
  "f3bffffffffb73bffbfbbfffffffff33ffff77fffbf33fff7fffff3fbg14/a722g10/33ffffffffe77g11/",
  "eag14/effefffffffff7f7fff33fffffb3ffabfefff3fbffbffag10/bg12/7g22/3g11/3fffffbg10/b17f",
  "fff37ffff1ffffbg11/b9g34/7dfffcfdg15/b6baffabaeg15/39fffff9bfffffffffbf9fffffcg116/bfb",
  "fffffffffbg12/73ffff3bfffff7bg15/bf9ffffffffd3g10/9ffbffb3f7fff7fffffbb9fffffffff7baff",
  "ffbg15/a79ffff79ffffffeffffffffbfbg18/bfff7bfffff9bffa7fefffff9g16/b3g20/ce5g11/eeffff",
  "fffffe2eg14/dff7g15/bf6fffbf9g14/dfffffffeg16/bffffdbg23/baag17/dffffbbfffbg130/97g10/",
  "bfdfffffffffbfbfffffdg15/bg24/7dfffdfdffff7g131/6g23/ag47/3f7fffff3fffffffff3fffffafbf",
  "fffffffb7f9g11/bfffffffff7g10/bg48/bg13/dg10/8dffffa6ffff1g11/1fffff9fffffa6fffffffff6",
  "feg15/7d7g10/33fff7g22/cffcffffeeg14/df7fffcfdg35/77g14/eff6g10/dcg32/cedffffbg16/aeff",
  "ff8be8g50/df55g22/bfffdffffffffbffffffffbf3fff9f99g10/3fffff55ffff1bffbff7g45/7dffff7d",
  "g16/6fefffffeg10/dffff77fffff5g10/7g30/bg16/b9fffffbg10/eag15/dbfffffbdfffff9fffebg11/",
  "ag35/bfffff3dg16/7fffffb9g10/377fff37g23/dd"]

/-- Packed bitset 46 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask46 : Nat := sunMask% [
  "ffffffffcg24/7ffffd3g35/bg16/eg133/e6g53/dg11/7ffffffffdfdg18/eg23/dg14/dg20/bffdg11/d",
  "ffffffffdffbfffffbg77/9bg11/7f7ffffbg35/eeg22/7ffff7fffffffefffffffffeeeg35/eg34/dg33/",
  "afffffbg13/dfffffffffbg19/dfffffffffdff1g11/dffffffffdfffffdffffffff3g17/bg41/dg224/eg",
  "83/eg25/bg35/bg11/3g17/17ffffbfffff1g17/9g39/cfdg15/b6baffabg17/bbfffff9bg17/dg155/bg1",
  "5/bf9ffffffffdbg10/dffffffbf7g11/dg10/bbg22/bffff79ffffffeffffffffbfbg18/bffffbfffffff",
  "ffb7feg22/bbg20/dg14/eg10/aeg35/eg45/bfffffbg23/bfbg22/bbfffbg130/97g12/dg11/bg58/7g13",
  "1/6g23/eg47/bg34/bff9g11/bg20/bg73/adg10/bg11/3fffff9g34/7d7g10/33g29/eg26/dg38/7g17/7",
  "g11/dg32/defffffbg16/aeffff8bf9g52/77g22/bg12/bg10/3ffffffbg10/3g11/3bg51/7dffff7g17/6",
  "feg16/dg11/dg160/bfffff3g23/bg11/77g29/dd"]

/-- Packed bitset 47 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask47 : Nat := sunMask% [
  "g38/dbg84/bfffffdg23/ag41/9g15/bfag18/7g47/dg11/7ffffffffdg38/efffffdg14/dg20/ag23/dff",
  "dg38/eg26/bfbg15/bbg174/dfffffffffeg24/eg73/dffffffffdfffffdg26/bg17/7g148/77g14/bbbff",
  "ffbg35/33ffff77fffbf73fff7fffffffbg38/eg13/eeg14/effeg29/eg11/eg46/3g11/3g16/b37fffff7",
  "ffff3ffffbg11/bbg39/cfdg17/baffabfeg15/bffffff9bg11/9g147/73g11/7bg15/bf9ffffffffd3g13",
  "/bfff3f7g10/bg17/bg15/af9g12/eg10/bg18/bfff7bfffff9bfff7fffffff9g38/eeg23/ebeg14/dg18/",
  "bfefffff9g22/eg16/bffffdbg23/bfag22/bbfffbg154/bfbg46/7dg222/3g15/ag46/bg48/bg30/a6fff",
  "f9g11/3fffffdfffffbg28/7d7g10/33fff7g30/eeg14/df7fffdfdg35/77g17/7g44/efdg27/eff8g89/b",
  "g10/3fffbffbg10/3fffff77ffff3bg52/dfffffdg35/dfffff7fffff5g41/bg17/9fffffbg11/bg15/dbf",
  "ffffbdg22/ag35/bfffff3g17/7g17/77ffff3g26/"]

/-- Packed bitset 48 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask48 : Nat := sunMask% [
  "ffffffffcg30/3g59/bg126/e6g53/dg11/7ffffffffdffffffffeg11/eg59/affdg20/dg35/eg34/bg17/",
  "eg10/7g162/dg17/bg15/afffffbg13/dfffffffffbg19/dfffffffffdff1g11/5g23/3g17/bg41/9g304/",
  "bffffbfffffbffffbg13/bg35/bg11/3fffffbg12/7g10/1g17/9g41/dg15/bfbag28/9bg11/9fffffdg22",
  "6/bbg35/effffffffbfbg18/bg17/efffff9g16/b3g35/eg10/6eg17/7g17/6fffff9g39/bfffffbg23/bf",
  "ag22/bbfffbg142/bfdg17/dg52/7g155/bg65/3fffffefbg23/bg94/bdg10/7g52/7f7g10/33g26/dffcg",
  "65/7g17/6g11/dg32/deg22/aeffff8be8g52/77g35/bffffffffbf3fffffbbg22/3bfffff7g71/efffffe",
  "g10/dg11/7g160/bfffff3dg22/bg11/7f7g28/df"]

/-- Packed bitset 49 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask49 : Nat := sunMask% [
  "g38/dbg23/bg11/bg23/bg178/bffdg11/7ffffffff9ffffffffeg35/dg14/dg20/ag23/dg70/bg16/bg24",
  "/bg159/dg29/bg13/dfffffffffbg86/bg281/bfffffffff7g12/ebg27/7g12/bbfffbfffff3fbg52/bg11",
  "/3g16/b37g10/3ffffbg11/b9g39/dfdg17/baffbbfeg16/9fffff9bg11/9g134/bg12/7g29/bf9fffffff",
  "fd3g10/9ffbfffff7fff7fffffbbg48/eg10/bg18/bg23/9g52/eg11/eeg35/efffff9g39/bffffdbg23/b",
  "fag22/bbfffbg162/dg41/dg166/bg55/bfffffffffbfffffag35/7g59/bg89/7d7g10/33g50/dfffffdfd",
  "g35/77g17/6g11/eg62/bffcg80/dffffffffbg10/3fffbffbg10/3fffffddffff1bfffff7g52/dg35/dg7",
  "7/bg11/ag15/dfffffffdg58/bfffff7dg34/7f7g30/"]

/-- Packed bitset 50 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask50 : Nat := sunMask% [
  "g32/cbffffdbg11/bg10/ebf9g32/effbg22/bfff9f9g23/afffff8g15/bfbfffdfdg11/9g15/afag17/b7",
  "g20/d7g11/ebfffffffffbffcffffffffd7d7ffffffff9ffffffefdfffffffffeeeg17/affdffdffffffff",
  "cfffffdfffffcg14/affeg20/dffdg11/effag26/bg23/9fbg15/bbffffb33bg14/8fbfffffffffaffag13",
  "0/bfffdfdfffffdfff8bfffffbffff8f9ffffafffffeffffbbg24/dfffffffff8g29/dfddffffffff9bfff",
  "ff7dg11/dfffffbbfffffbfff3f3ffdf77fffff7ffbf37fffbf5ffffffffbfbg125/77ffbffbffffffffbb",
  "bffff3ffff9f99fff39g12/dffff37ffd75ffff77fff9f17fffffdff9ff9g22/7fffffb9ffffffff871g11",
  "/48fff38fffffffffeffcfffffffff75ffff7ffff8f9g12/affefbeg17/7g14/dg11/9f3ffffbbfffff3ff",
  "fffffffbb3g17/3ffffbfdff9ffdffbbg31/7ffdedfffdf9g10/aafffffbaffbbfeffbfb3g16/9ffffff5f",
  "ffef9g142/7fffd33g11/7dfff3g11/bf9ffffffffd7f7ffffffffdfbffffff5ffdfffffffbg18/eg14/ae",
  "9g17/8g29/bfffff9ffffefdffbff8g28/99ffffcffffebg11/edffff8ffffeaag10/bbg16/bffffffdfff",
  "ef8g22/bg11/eg23/ag18/bg11/dffffbffffefdg10/aeg140/bfbg17/dg29/dfff9fdfffffffffbg133/b",
  "bffffbfffffeg22/2affffebg10/3b7fff7g13/7ffffffffeeffffeag46/bg26/bg11/dffbffffffbfdg28",
  "/b2ffff9fffff47ffff1fffffdfffff85fff6ag22/7d7fff755ffff37fffefdg29/eg10/c7ffdf7fffdfdf",
  "ffcffdffffdg17/7fffff77g17/7ffdfffffeffeg16/7eg10/4fffef5g23/7affaff8ffff7bg14/af5g42/",
  "bg10/dfffdfffffff3bg10/3fffbffbffbfffffff7fffff57ffff1ffffff7g28/bfffffbg10/bffffff9ff",
  "ffff5ffff9fffffbbfffbfbfffff3ffffdfffff37ffff57fffff5fffffbg28/bbg16/9fffcf13fffeeffff",
  "eabfffffffff777ffd7fffff7f5g15/effffefeg29/57fffbbffff7dg16/7g11/3f7fff777fff71g25/"]

/-- Packed bitset 51 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask51 : Nat := sunMask% [
  "g33/bffffdbg58/eg25/bfffdfdg23/efffff9g35/9g17/eg52/eg34/dg38/effdg11/cfffffdg20/affeg",
  "20/dffdg65/bfbg15/bbg34/affeg134/dfdfffffffffeg18/efffffeg30/dfffffffffeg31/dfffffffff",
  "dfffffffdg11/dg21/dg13/7g159/bbfffffbg11/b9g21/dfdffff77fff9f1fffffffff9ffdg29/dffffff",
  "ffc7g18/cfffffffffeg18/7g25/eg46/3ffffbffffff3g29/3ffffbfffffffdfffbg40/dfdg10/aafffff",
  "baffbbg24/9g10/efdg165/bg11/bg10/dg13/bfffffffffdfffffffbg33/aeg18/9g29/bfffff9ffffeff",
  "ffbffcg130/bg35/bg30/dffffbg17/aeg160/dg29/dfffdfdg178/bg37/7g15/bg46/bg38/dffbffffffb",
  "g30/b7ffff9g17/dfffffbffffeag23/dg11/77fffeg31/eg14/dfffffdfdg11/dg45/dg41/eg29/ag25/d",
  "g57/dffffffffbg10/3fffbg19/57ffff1g59/dffffff7ffffdg29/77ffff57g40/bg17/bg10/eefffffbg",
  "15/dg24/eg41/bfffff7g17/7g23/7g26/"]

/-- Packed bitset 52 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask52 : Nat := sunMask% [
  "g33/bfffffbg88/dg31/9g35/dg15/eg54/eg22/dfdg48/bffdg11/cg11/eg14/bg26/dg90/bfbg26/effe",
  "g142/dfffebfffffbffffefdffffafffffeg40/cg29/dg11/dbffffffdg11/dg16/bfbffdg13/bffffbg12",
  "/bg132/bfffffffffbfffffbg11/bbg21/dfdfffffffffdf9fffffffffdffdg22/7ffffffdffffffffcg13",
  "/5dffffcg23/dfffffffffdfdg15/eg20/7g14/dg18/bffffffbg10/bg18/3ffffbfffffffdfffbg31/7ff",
  "feffffffbg10/aafffffbag11/bg27/eg148/dg14/dfffbg22/dg13/bfffffffffdfffffffbg18/eg15/eg",
  "18/9g29/bfffff9g12/cg142/eg23/bg30/dffffbg17/ag195/dg146/bg10/eg22/bbg45/efffffebg95/b",
  "g31/7g28/c5fffeag23/dffffff5fffffffffeg31/eg10/d7ffdfffffffdfffeffdffffdg45/dg37/7fffe",
  "g25/7ag11/bg14/efdg42/bg22/7g11/3g23/77ffff1g59/dffffff5ffffdg18/bg10/77ffff7g42/bg50/",
  "dffffffffdg52/5ffffbg35/bg12/bg25/"]

/-- Packed bitset 53 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask53 : Nat := sunMask% [
  "g38/dbg114/afffff8g21/dg13/9g15/afag52/ebfffffffffbffdffffffffdfd7ffffffff9ffffffeg12/",
  "eg18/efffffdffffffffcfffffdg20/ag23/dg68/bfbg15/bbg22/bfbg12/ag146/8bfffffbffffffbffff",
  "afffffeffffbbg103/bfffffbg17/7g148/77g14/bbfffffbffffbfbbffff9g12/dfffffffff77fffff7ff",
  "f9f1g12/9g29/9ffffffff87g12/eaffff8g12/cfffffffff7g10/bfbg12/eg52/bffffbbfffff3g29/3ff",
  "ffbg11/bg40/dfdg10/aafffffbaffbbg24/9g12/9g147/7g17/bg11/bf9ffffffffd7g10/dffffffff7g1",
  "0/bg53/9g29/bfffff9g12/8g52/efffffefffffeeg41/cg58/ag30/dffffbg17/ag141/bg49/dg184/bbg",
  "52/ag46/bg48/bg31/6g28/bffffeag22/7d7g10/7ffffeg31/eg14/dfffffdfdg35/77g17/7ffffffffeg",
  "35/eg29/bff8g22/dg57/dffffffffbg10/3fffbffbg10/7fffff57ffff1ffffff7g64/dg23/dfffff7fff",
  "ff5g65/bfffffefffffag15/dg29/eg36/bfffff7g17/7g17/7f7g30/"]

/-- Packed bitset 54 in the quad geo3r11neg z certificate. -/
noncomputable def certificateQuadGeo3R11NegZMask54 : Nat := sunMask% [
  "g33/bfffffbg88/dg31/9g21/dg13/9g15/eg54/eg22/dfdg28/eeg21/dg11/cg26/ag23/dg87/bg22/efb",
  "fffffffffeffeg147/bfffffbg11/afffffefffffbg77/bffffffdg11/dfffffbbg28/bffffbg12/bg132/",
  "bfffffffffbfffffbg12/9g21/dfdfffff7fffdf1fffffffffdffdg22/7ffffff9ffffffffcg13/6fffff8",
  "g35/bg17/bg33/dg18/bffffffbg29/3ffffbfffffffdfffbg42/dg10/aafffffbafffbg24/dg12/dg160/",
  "7ffffbg22/dg11/dfbffffff7ffdfffffffbg34/eg18/9g29/bfffff9g12/cg166/bg30/dffffbg17/ag19",
  "5/dg180/bbffffebg46/bg95/bg31/7g33/eag23/dg16/eg31/eg14/dfffffffdg11/dg42/7ffdg26/eg14",
  "/eg53/efdg77/3g23/77ffff1ffffff7g59/7ffffdffffffbg22/77ffff5g65/7g11/bg15/dg66/bg74/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R11NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R11NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R11NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo3R11NegZMask3
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R11NegZMask4
private noncomputable def m8 : Nat := certificateQuadGeo3R11NegZMask5
private noncomputable def m9 : Nat := certificateQuadGeo3R11NegZMask6
private noncomputable def m9c0 : Nat := certificateQuadGeo3R11NegZMask7
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R11NegZMask8
private noncomputable def m13 : Nat := (sunMask% ["g3240/"])
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R11NegZMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo3R11NegZMask10
private noncomputable def m16 : Nat := certificateQuadGeo3R11NegZMask11
private noncomputable def m17 : Nat := certificateQuadGeo3R11NegZMask12
private noncomputable def m18 : Nat := certificateQuadGeo3R11NegZMask13
private noncomputable def m19 : Nat := certificateQuadGeo3R11NegZMask14
private noncomputable def m20 : Nat := certificateQuadGeo3R11NegZMask15
private noncomputable def m21 : Nat := certificateQuadGeo3R11NegZMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R11NegZMask17
private noncomputable def m23 : Nat := certificateQuadGeo3R11NegZMask18
private noncomputable def m24 : Nat := certificateQuadGeo3R11NegZMask19
private noncomputable def m25 : Nat := certificateQuadGeo3R11NegZMask20
private noncomputable def m26 : Nat := certificateQuadGeo3R11NegZMask21
private noncomputable def m27 : Nat := certificateQuadGeo3R11NegZMask22
private noncomputable def m28 : Nat := certificateQuadGeo3R11NegZMask23
private noncomputable def m29 : Nat := certificateQuadGeo3R11NegZMask24
private noncomputable def m30 : Nat := certificateQuadGeo3R11NegZMask25
private noncomputable def m31 : Nat := certificateQuadGeo3R11NegZMask26
private noncomputable def m32 : Nat := certificateQuadGeo3R11NegZMask27
private noncomputable def m33 : Nat := certificateQuadGeo3R11NegZMask28
private noncomputable def m34 : Nat := certificateQuadGeo3R11NegZMask29
private noncomputable def m35 : Nat := certificateQuadGeo3R11NegZMask30
private noncomputable def m36 : Nat := certificateQuadGeo3R11NegZMask31
private noncomputable def m36c0 : Nat := certificateQuadGeo3R11NegZMask32
private noncomputable def m37 : Nat := certificateQuadGeo3R11NegZMask33
private noncomputable def m37c0 : Nat := certificateQuadGeo3R11NegZMask34
private noncomputable def m38 : Nat := certificateQuadGeo3R11NegZMask35
private noncomputable def m39 : Nat := certificateQuadGeo3R11NegZMask36
private noncomputable def m40 : Nat := certificateQuadGeo3R11NegZMask37
private noncomputable def m41 : Nat := certificateQuadGeo3R11NegZMask38
private noncomputable def m42 : Nat := certificateQuadGeo3R11NegZMask39
private noncomputable def m42c0 : Nat := certificateQuadGeo3R11NegZMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R11NegZMask41
private noncomputable def m44 : Nat := certificateQuadGeo3R11NegZMask42
private noncomputable def m45 : Nat := certificateQuadGeo3R11NegZMask43
private noncomputable def m46 : Nat := certificateQuadGeo3R11NegZMask44
private noncomputable def m47 : Nat := certificateQuadGeo3R11NegZMask45
private noncomputable def m48 : Nat := certificateQuadGeo3R11NegZMask46
private noncomputable def m49 : Nat := certificateQuadGeo3R11NegZMask47
private noncomputable def m50 : Nat := certificateQuadGeo3R11NegZMask48
private noncomputable def m51 : Nat := certificateQuadGeo3R11NegZMask49
private noncomputable def m52 : Nat := certificateQuadGeo3R11NegZMask50
private noncomputable def m53 : Nat := certificateQuadGeo3R11NegZMask51
private noncomputable def m54 : Nat := certificateQuadGeo3R11NegZMask52
private noncomputable def m55 : Nat := certificateQuadGeo3R11NegZMask53
private noncomputable def m56 : Nat := certificateQuadGeo3R11NegZMask54

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [81885, 25310, 8125, 165453, 123599, 115869, 75917, 49938, 32871, 150802, 70222, 51801, 49448,
    277662, 203191, 70207, 115913, 141187, 51645, 198519, 120428, 70329, 92346, 51890, 118602,
    368, 513, 175141, 33275, 8771, 82803, 129584, 273886, 223591, 175178, 20664, 648, 8622,
    109915, 190699, 95166, 294347, 100239, 71193, 52690, 166090, 128309, 52642, 1895, 38800,
    168056, 79952, 206360, 154780, 49531, 151183, 141237, 85581, 241879, 224212, 52168, 166484,
    93083, 28674, 157562, 47281, 203358, 157594, 26409, 27475, 217144, 222625, 128229, 26394,
    104160, 163209, 194200, 21213, 35617, 9690, 70911, 1666, 9391, 192770, 59918, 28644, 35191,
    9279, 228865, 21341, 141226, 131035, 31725, 1528, 21146, 39682, 52509, 70575, 52296, 110154,
    80293, 184088, 29436, 79210, 21682, 116361, 52876, 110165, 75101, 156825, 154826, 22199,
    137157, 96259, 138476, 166622, 216296, 280383, 166150, 10900, 141355, 116372, 128324, 158175,
    157907, 152123, 274114, 93538, 143612, 108908, 157705, 204445, 198078, 84848, 142869, 60766,
    71254, 72448, 142535, 108827, 60822, 2004, 189873, 137187, 154879, 22984, 173728, 218973,
    151890, 86801, 175253, 175411, 107617, 116820, 60972, 172193, 144634, 32818, 2146, 172227,
    247982, 252507, 265390, 131597, 109581, 116481, 85945, 10764, 53116, 121496, 71980, 219575,
    61201, 231986, 53206, 151926, 151945, 54273, 142886, 34055, 21931, 119823, 38821, 75418,
    285914, 154745, 23250, 23273, 180770, 36890, 173978, 111333, 129905, 232381, 103123, 111381,
    175449, 138912, 54748, 142287, 175642, 163641, 112279, 123187, 232148, 55122, 156794, 192859,
    144126, 117194, 128435, 53989, 147064, 82313, 48987, 158613, 138686, 240274, 204901, 62519,
    206577, 175561, 295227, 144544, 144570, 12466, 77315, 175382, 23623, 136357, 248396, 96677,
    147241, 174944, 111872, 249854, 71627, 117441, 131471, 184461, 23320, 216401, 268557, 142268,
    22513, 169567, 84988, 78005, 122556, 83568, 112134, 55870, 96993, 23332, 81976, 92860, 163852,
    299150, 37348, 111017, 214331, 23431, 234962, 291655, 117055, 137322, 117084, 313489, 72750,
    79976, 62219, 163670, 75529, 112319, 37032, 169082, 124692, 12200, 32068, 72801, 13279,
    144678, 167322, 158383, 175478, 54000, 302790, 232429, 105188, 97339, 12308, 175501, 26862,
    4104, 121526, 175786, 23554, 152351, 252781, 158402, 146403, 232472, 63399, 280436, 287191,
    138752, 205811, 83779, 103479, 111154, 129733, 136340, 237565, 121776, 128453, 143077, 124811,
    158717, 163732, 175573, 263480, 175759, 156803, 147272, 152575, 253401, 138823, 169475, 83885,
    211976, 232539, 146598, 175766, 63988, 216369, 37828, 22932, 124852, 63021, 122050, 129191,
    83384, 151905, 75445, 118719, 26753, 123183, 141526, 29686, 204781, 118749, 230280, 118761,
    53750, 112204, 54849, 128997, 266664, 12063, 167207, 229373, 163622, 199640, 119897, 55103,
    111544, 244024, 78102, 214493, 180468, 37588, 217195, 276778, 63444, 175685, 83257, 111783,
    175727, 175740, 122179, 164006, 103495, 254110, 94715, 175824, 152671, 241640, 4580, 144714,
    11619, 112693, 55660, 123488, 64054, 175855, 304326, 319774, 164080, 125069, 129474, 175881,
    221817, 291675, 316077, 186222, 268809, 175925, 271304, 303808, 318794, 73240, 290139, 175978,
    142378, 175994, 176028, 41971, 223938, 269486, 142387, 208860, 159203, 98126, 14382, 98166,
    94792, 176067, 132365, 290823, 231565, 291699, 176089, 152758, 219905, 313967, 179396, 329328,
    159423, 293151, 5383, 232779, 176153, 132532, 64864, 314692, 147818, 5400, 152829, 132561,
    176170]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [235790, 263965, 98289, 302673, 206846, 166938, 274436, 176202, 261940, 176245, 65104, 250093,
    176281, 225594, 304381, 176294, 305237, 141845, 257594, 144376, 290701, 108211, 132695, 65179,
    268840, 176329, 159574, 176342, 291458, 176358, 148122, 250135, 166287, 176374, 42388, 65493,
    169898, 65706, 15031, 274057, 173619, 200599, 159844, 292655, 246563, 176467, 159878, 42561,
    200667, 139602, 176501, 200703, 141907, 176517, 176541, 301999, 168544, 81420, 308667, 160011,
    250273, 284737, 276017, 284594, 164492, 88148, 323309, 125556, 303688, 316135, 324302, 231752,
    73548, 316145, 56342, 176662, 176677, 112896, 160390, 6032, 94320, 42883, 278391, 137606,
    311012, 160464, 176720, 316164, 258033, 286310, 298973, 305431, 299173, 209531, 254690,
    269837, 325848, 211467, 56652, 316203, 15764, 176826, 211474, 176874, 176911, 294034, 6652,
    50439, 56766, 6718, 261424, 250542, 177033, 323844, 177075, 140257, 136681, 66838, 117573,
    177203, 167572, 256760, 220463, 177216, 316225, 140285, 28047, 148682, 197486, 187138, 38029,
    66990, 256578, 177241, 201282, 317619, 263495, 177263, 174324, 297108, 177269, 160585, 177280,
    256191, 140444, 133685, 324312, 153292, 316002, 67217, 177343, 153358, 246973, 6914, 289396,
    155790, 155823, 7160, 157193, 306130, 315710, 171254, 90388, 171290, 282259, 316295, 299197,
    291350, 315918, 299533, 174627, 167779, 178080, 297640, 285931, 316318, 162337, 315154,
    106824, 173359, 178147, 18589, 178201, 58543, 286055, 162527, 119974, 262961, 321695, 316331,
    294944, 202677, 313458, 35422, 38563, 210717, 291266, 178254, 295998, 78978, 311264, 288894,
    79022, 212913, 310089, 243768, 227687, 101534, 316360, 178416, 178467, 81811, 319027, 118022,
    180135, 104030, 178556, 316372, 245400, 185489, 178585, 178618, 310649, 268462, 309236,
    178636, 156224, 157433, 162832, 303474, 298605, 222589, 153871, 223502, 293906, 75747, 162899,
    118051, 115573, 279086, 58803, 19893, 203064, 154316, 292545, 178892, 128173, 45642, 171790,
    178924]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8088]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8088]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [74545, 31658, 25242, 115848, 49809, 115795, 27319, 141155, 59001, 8268, 28357, 25401, 25569,
    31664, 76700, 82751, 20316, 20638, 28405, 168016, 39212, 198009, 236033, 79317, 116015,
    109839, 70540, 29085, 36548, 48492, 144388, 70292, 33511, 143472, 110284, 115932, 52141, 8644,
    277746, 240411, 8526, 50738, 70799, 102561, 306333, 82822, 1154, 51950, 25853, 1398, 116130,
    21273, 31776, 59276, 171828, 135791, 20741, 244561, 109855, 49560, 33232, 76789, 261502,
    110288, 59985, 155087, 39575, 118227, 116348, 21403, 240808, 38732, 32924, 39655, 243889,
    80551, 110048, 8931, 110377, 118248, 145569, 84770, 28753, 137784, 21473, 151020, 49483,
    25922, 76094, 9203, 38768, 101686, 145462, 76761, 79923, 110234, 137173, 74625, 52880, 110191,
    31929, 80522, 206498, 9741, 33648, 116122, 110265, 100301, 9463, 100628, 116934, 75853, 60099,
    192763, 121695, 82927, 151144, 48056, 8993, 145409, 59630, 168348, 122330, 1621, 52831, 76858,
    25984, 25884, 79695, 77839, 230821, 179011, 124207, 87186, 165719, 173747, 96226, 74802,
    50028, 116315, 21535, 110014, 116797, 85373, 74749, 28611, 145487, 70993, 82662, 35675,
    175243, 154837, 208119, 180399, 11649, 141278, 207377, 33358, 23244, 104673, 109964, 1314,
    231425, 28630, 61168, 60541, 206008, 151881, 156879, 157758, 224423, 77939, 21883, 199467,
    95230, 29205, 22421, 180934, 37311, 197102, 82009, 122534, 34109, 32041, 290725, 182142,
    237105, 105063, 100900, 13867, 41377, 212653, 83682, 62304, 111051, 123222, 40670, 224839,
    278157, 72843, 168186, 138979, 83774, 117356, 158685, 117406, 152466, 165756, 108030, 112403,
    63494, 33022, 37713, 105427, 32104, 118211, 59599, 143775, 60769, 76161, 21703, 242098,
    302958, 180428, 116915, 35988, 95237, 180454, 130445, 232222, 54822, 183709, 157983, 111479,
    93475, 117150, 119057, 54955, 3769, 158297, 72772, 72100, 30425, 221634, 2697, 124406, 183730,
    224996, 55191, 118357, 83700, 93736, 12280, 181024, 166586, 80979, 83718, 111058, 63864,
    243908, 26817, 168501, 163696, 246270, 158645, 141605, 124486, 141621, 21977, 112392, 23583,
    117327, 122174, 274231, 51028, 100952, 237682, 2865, 224849, 72974, 12433, 100974, 168422,
    4373, 107991, 168521, 77721, 144698, 83279, 117418, 123248, 22736, 112430, 143090, 156711,
    266449, 112467, 259681, 62830, 37072, 46465, 41054, 97614, 83860, 151761, 158817, 208340,
    141654, 83335, 117439, 30601, 49659, 62947, 147395, 29973, 37765, 30639, 63704, 203677,
    122656, 116767, 112063, 81204, 105499, 164098, 164114, 266769, 261771, 237144, 139370, 137401,
    141838, 159243, 225374, 307917, 186376, 200295, 321529, 166902, 219995, 314723, 78405, 159558,
    238137, 125315, 159631, 283612, 65578, 159791, 242572, 148240, 42500, 264201, 174159, 272603,
    274093, 65930, 73442, 133107, 133122, 250303, 160218, 181258, 117500, 231412, 43310, 122780,
    308808, 197794, 309574, 317199, 126123, 24469, 328465, 258161, 246878, 160618, 143353, 143570,
    160927, 140604, 275192, 202311, 58176, 119661, 189659, 162067, 217870, 267753, 183985, 229043,
    18362, 162329, 259200, 165290, 118003, 275663, 81792, 162767, 171586, 298328, 162858, 166444,
    173644, 173452, 275698, 19906, 239308, 256351]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 8096, 38695, 58943, 25348, 166047, 35133, 217101, 138000, 20444, 59429, 8921, 74578,
    130377, 70943, 108740, 59600, 38880, 9144, 81918, 82789, 50787, 52940, 151075, 25814, 142812,
    85479, 211911, 258763, 296487, 155154, 31744, 108571, 27406, 25688, 1442, 52425, 151214,
    120634, 60046, 165781, 60513, 141376, 8552, 153976, 9228, 70765, 163266, 39550, 1172, 82253,
    118174, 138166, 28768, 59878, 60388, 216244, 32404, 145302, 224269, 124190, 1951, 86119,
    86390, 189837, 138970, 3972, 80761, 37641, 120772, 111852, 105371, 62738, 292574, 104914,
    158812, 111975, 12970, 37855, 143676, 109034, 239543, 328392, 309954, 302297, 257850, 153026,
    274071, 15438, 301150, 122745, 160537, 254916, 67130, 220659]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8088]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8096, 79155, 109, 39161, 74533, 8153, 32258, 75816, 28439, 192622, 138000, 81918, 217101, 276,
    51757, 25814, 204555, 74578, 154321, 228189, 20607, 82259, 20434, 50787, 50908, 27406, 36607,
    181588, 155168, 192635, 59171, 217106, 245970, 50919, 21414, 211911, 120438, 8488, 198637,
    163266, 39550, 151214, 60046, 768, 165781, 9723, 32404, 86161, 141376, 168100, 138629, 72148,
    147611, 12970, 8552, 185613, 108571, 79250, 9228, 52713, 985, 109973, 138166, 28688, 1951,
    86119, 91244, 151969, 119863, 61148, 179243, 36800, 86438, 289053, 157987, 13834, 80730,
    92622, 248715, 103300, 155016, 54069, 12405, 208321, 111199, 120772, 62702, 292574, 158812,
    147694, 239543, 263843, 167465, 193558, 291720, 166960, 169977, 148262, 167561, 122745, 66647,
    160537, 24431, 313566, 280110, 115116, 18282, 327142, 329603, 69322, 319393]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [109, 28349, 25529, 32258, 166047, 28439, 35133, 145177, 228189, 70943, 81918, 109882, 59171,
    51757, 204555, 74578, 25688, 39863, 1686, 878, 51688, 108571, 145523, 75043, 49981, 8959,
    9723, 163266, 768, 168387, 146715, 155168, 116499, 192635, 36452, 50787, 92473, 1643, 21414,
    83117, 296487, 155154, 71924, 158234, 8488, 32741, 245970, 178988, 198637, 166496, 52713,
    9144, 100599, 165781, 216244, 310107, 151036, 107571, 146005, 136789, 199809, 158575, 166767,
    169621, 72148, 80782, 246149, 12849, 197623, 12970, 45741, 8552, 248624, 52797, 27649, 70765,
    203250, 165699, 53132, 1172, 985, 145683, 154643, 145323, 154668, 21082, 1951, 122074, 119806,
    163584, 165771, 86438, 157987, 169374, 158079, 102426, 54978, 92622, 155016, 141597, 12405,
    185937, 158424, 102159, 155302, 120772, 80020, 166131, 158812, 111983, 129621, 146587, 62940,
    109034, 239543, 315425, 286084, 159311, 302295, 167465, 193575, 46553, 106116, 166960, 302311,
    169977, 148262, 233184, 249659, 181788, 160323, 167561, 301150, 160492, 209537, 313566,
    137863, 106669, 269204, 18617, 264914, 178226, 327142, 162575, 319393, 45428]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [74545, 32258, 141155, 166047, 35519, 59001, 25529, 28405, 32306, 228189, 39212, 198488, 28349,
    145177, 150903, 118944, 79317, 20706, 192635, 48492, 52141, 32741, 50738, 70292, 109882,
    115932, 51950, 143472, 154517, 142170, 27345, 20444, 163184, 109942, 3089, 59376, 52053,
    35653, 31776, 8526, 49483, 184407, 59312, 628, 154565, 157504, 51987, 1398, 51688, 82822,
    92473, 49560, 145462, 21273, 240808, 95820, 59268, 74823, 59608, 153980, 171828, 28541, 25692,
    39863, 70799, 85479, 93060, 21579, 110284, 39575, 116238, 9966, 212082, 1172, 9144, 59878,
    240411, 155087, 1651, 878, 166520, 243889, 82253, 118248, 91496, 9741, 310107, 21303, 27417,
    151036, 21082, 33232, 283219, 166597, 206498, 163219, 110234, 276676, 35675, 151020, 137173,
    38768, 39892, 8931, 110377, 47629, 53132, 207309, 103076, 168340, 25884, 154668, 146005,
    131432, 178988, 59985, 121695, 82927, 116319, 93051, 145548, 110000, 116789, 70829, 154643,
    230817, 179011, 60783, 165719, 146715, 137200, 155154, 104625, 75230, 26482, 155168, 91437,
    173923, 179081, 96226, 55777, 120099, 9203, 100599, 104211, 154837, 144095, 192738, 21844,
    191217, 146074, 155193, 75402, 199226, 45892, 111305, 172409, 229345, 167217, 48670, 5034,
    155302, 165756, 107742, 80020, 152617, 12849, 37765, 245970, 27649, 70765, 118211, 71671,
    144310, 208119, 296487, 173823, 1746, 156879, 157758, 82481, 221693, 83485, 154886, 219329,
    212128, 179232, 72698, 82509, 100786, 163573, 11983, 142695, 116991, 100825, 32041, 290725,
    13781, 237105, 158052, 158297, 41710, 122112, 92622, 55202, 158606, 32971, 2752, 123222,
    40670, 63864, 77644, 179141, 147142, 122174, 2865, 179039, 4348, 80782, 168420, 179045, 61737,
    117418, 112430, 156711, 37699, 155337, 179174, 76058, 105381, 22052, 145920, 105427, 112662,
    30601, 197623, 152730, 203677, 60099, 52880, 300558, 242098, 179225, 122074, 181738, 63732,
    143631, 296887, 165771, 13145, 157983, 111479, 86018, 122598, 63158, 277351, 97207, 32062,
    158332, 103251, 72790, 169621, 163935, 155016, 23465, 179135, 62335, 80979, 204876, 280387,
    63341, 26817, 13403, 72148, 224839, 119248, 168186, 112392, 37619, 117327, 242247, 185937,
    274231, 2848, 102159, 83801, 207437, 4373, 83287, 22736, 219499, 112453, 166131, 83855,
    120794, 154169, 22822, 97614, 151761, 208340, 154197, 204206, 37103, 111983, 62898, 104257,
    87148, 139059, 49659, 62947, 2950, 86788, 63704, 83372, 83969, 116767, 261390, 63039, 315774,
    181086, 64305, 144351, 41986, 274340, 64587, 179376, 147771, 302295, 155413, 322463, 147850,
    179418, 166902, 167501, 200360, 327788, 132616, 314723, 316391, 254297, 46553, 220020, 108198,
    106116, 106135, 159631, 148165, 190075, 159789, 148240, 268872, 148298, 159834, 174159,
    164412, 179550, 132867, 194712, 159903, 193898, 189787, 36267, 24096, 246594, 133122, 204244,
    174234, 179571, 268695, 221927, 181788, 229697, 209346, 179587, 122710, 135565, 314823,
    164563, 306918, 42826, 231412, 122745, 6428, 43310, 229853, 274819, 274847, 238331, 6569,
    276873, 205466, 308808, 239996, 314370, 39042, 24469, 66907, 155622, 298228, 258161, 329713,
    223537, 67108, 67133, 155740, 207587, 226413, 43793, 275096, 179738, 7092, 312301, 67407,
    310813, 137863, 275192, 189659, 162067, 58305, 316440, 278904, 315893, 188037, 179973, 298802,
    305853, 312735, 38505, 58558, 313454, 202632, 123377, 282377, 300198, 94109, 317357, 255842,
    34945, 216811, 181568, 180053, 299628, 118003, 180086, 212303, 275663, 319393, 180118, 162767,
    267907]
private theorem eq9c0 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) c9c0
  = m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [298328, 162799, 319676, 150327, 253366, 166444, 234780, 58740, 19906, 212374]
private theorem eq9c450 : m9c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) (c9c0
  ++ c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat := [8088]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8088]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [25242, 109, 27319, 115795, 8166, 20316, 25569, 28439, 49458, 35133, 28357, 25401, 70025, 8268,
    213, 198009, 109815, 100222, 31664, 108571, 20638, 27514, 144388, 116001, 48046, 70540, 59171,
    70943, 20870, 85605, 168016, 45741, 116130, 109825, 59443, 135791, 28550, 80522, 77048, 29085,
    28467, 20741, 52713, 145569, 71048, 75972, 110991, 36548, 244561, 50787, 118174, 1686, 21414,
    22188, 180610, 92573, 166166, 109855, 110288, 74802, 1271, 145523, 75043, 85373, 21403, 76970,
    110191, 84770, 70993, 116122, 118261, 100301, 39655, 118678, 91249, 95226, 173747, 158234,
    158703, 8488, 109956, 118227, 1318, 145409, 52831, 52668, 25984, 145487, 79695, 180399,
    208142, 100628, 85774, 22421, 180934, 82009, 232130, 158079, 76296, 163692, 117356, 266449,
    146483, 48056, 110048, 8993, 70717, 1643, 122330, 145683, 138166, 28630, 217569, 28753, 33648,
    60458, 206008, 302958, 21883, 152144, 35988, 183709, 62207, 244001, 185895, 240168, 41377,
    124406, 55191, 118357, 4937, 111051, 55312, 243908, 168501, 81046, 163696, 4143, 158645,
    23583, 12433, 100974, 158685, 107991, 168521, 77721, 156997, 143090, 11495, 147217, 112467,
    37072, 72272, 294134, 141654, 117439, 55520, 94392, 152639, 32106, 146587, 30639, 112063,
    164066, 125053, 315425, 329419, 152799, 310567, 282632, 166953, 148043, 106212, 5736, 159710,
    242572, 250250, 73442, 167561, 15618, 301150, 221992, 204385, 317382, 122780, 173099, 143570,
    18362, 31474, 165290, 223899, 18785, 119689, 327142, 162575, 162778, 301540, 127914, 165369,
    39134, 275698, 228955]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [8088]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8088]
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, -2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [81885, 74545, 8125, 115795, 32258, 141155, 105, 25569, 192635, 144388, 109823, 141187, 115859,
    228189, 213922, 8499, 31664, 28363, 20316, 28439, 28405, 174, 108571, 48492, 116001, 31776,
    45741, 32322, 198519, 8488, 59171, 20607, 70292, 184407, 142170, 178939, 20783, 8701, 145267,
    207934, 50787, 157504, 20870, 171799, 231922, 294990, 20741, 629, 154553, 648, 145221, 143472,
    71185, 245970, 9203, 74802, 36560, 154780, 145523, 116348, 156825, 8931, 1318, 116797, 1398,
    203250, 116319, 93051, 49981, 39892, 100729, 31715, 52713, 109999, 32404, 110148, 9801, 35675,
    9279, 21082, 137047, 33648, 157594, 171851, 870, 122342, 154643, 145323, 76920, 118678,
    198637, 116230, 21275, 154826, 25884, 9262, 116122, 9786, 206360, 3091, 48056, 110187, 110195,
    150945, 230817, 52797, 118211, 145377, 85373, 1686, 21414, 145683, 25984, 145487, 118261,
    47321, 123139, 50028, 155087, 52509, 118174, 154803, 9391, 157612, 157621, 145569, 27649,
    29436, 138166, 82286, 219278, 151881, 91249, 165739, 4826, 266273, 27834, 96226, 75418,
    116499, 116915, 82009, 228904, 184088, 25632, 206498, 157683, 107571, 157724, 192738, 21590,
    191217, 83489, 193470, 29205, 38982, 121461, 107549, 26662, 157852, 157868, 131471, 154745,
    116934, 121488, 111305, 184461, 116192, 151144, 83400, 248340, 206008, 154879, 302958, 157758,
    268529, 46027, 259517, 53198, 53206, 204455, 60968, 26482, 154886, 157774, 27782, 155172,
    157907, 261064, 122438, 108838, 40215, 55777, 85945, 28674, 10831, 216296, 22276, 158175,
    36758, 175278, 158195, 2144, 33358, 229345, 199809, 157987, 122598, 13834, 169627, 124923,
    158592, 179135, 87270, 40670, 80979, 78102, 12291, 50235, 23583, 117327, 242247, 103479,
    112430, 156711, 97492, 158717, 147241, 263480, 80797, 158137, 154197, 294134, 51069, 83885,
    30601, 152647, 22927, 94564, 62055, 122534, 13044, 123124, 123183, 34086, 13089, 158234,
    22547, 116991, 118739, 142287, 157983, 313489, 158047, 213367, 3619, 213687, 158060, 242145,
    158575, 158287, 2611, 158079, 204836, 240168, 100900, 30349, 29839, 91635, 41710, 158310,
    158348, 76296, 92622, 138934, 122448, 158579, 221634, 156794, 192875, 37543, 2697, 224996,
    204695, 118357, 4937, 158384, 163688, 103399, 77614, 26862, 81046, 4104, 246270, 147584,
    22672, 156988, 274132, 121539, 152325, 124488, 122174, 158424, 51028, 100952, 116678, 23590,
    138432, 5034, 2865, 152433, 81133, 111164, 75563, 155312, 112453, 49048, 155052, 37699, 72272,
    97614, 151761, 265291, 93518, 54098, 158473, 122650, 4453, 179213, 208610, 152639, 130891,
    49659, 37139, 37765, 37828, 94743, 112693, 116767, 122048, 261390, 83384, 111381, 208180,
    219470, 22563, 183709, 86438, 182142, 314206, 62207, 54955, 158297, 72772, 117164, 41377,
    13279, 232429, 158613, 26817, 224839, 12405, 208210, 147167, 72942, 237682, 224849, 158677,
    185409, 120582, 128474, 37713, 158816, 147348, 111983, 21637, 206813, 2964, 23687, 119286,
    4684, 203473, 131543, 13774, 129191, 142325, 315714, 315774, 231547, 181086, 271469, 164114,
    105608, 200072, 139324, 5174, 142378, 159130, 159145, 263843, 225355, 98052, 219860, 159187,
    159241, 159276, 132365, 87819, 286084, 159311, 281707, 248904, 159340, 315803, 191627, 159423,
    152804, 219938, 155413, 132561, 244868, 167501, 310567, 257445, 314731, 159536, 159556,
    257594, 282632, 148043, 155429, 159574, 232968, 5736, 98580, 159631, 159689, 148145, 148165,
    200535, 137530, 159789, 148240, 65693, 159818, 291963, 42524, 159834, 159852, 197753]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [159878, 159903, 5747, 289238, 142419, 170050, 159930, 159939, 315815, 236706, 36267, 159994,
    24096, 125434, 246594, 308667, 280766, 157091, 258935, 153071, 160044, 322813, 160063, 170156,
    91980, 164488, 122677, 160205, 211432, 160218, 88261, 73521, 128487, 160249, 175022, 220189,
    225944, 139818, 160327, 160342, 180674, 164548, 226109, 160373, 15618, 160390, 301150, 262102,
    125720, 314801, 119355, 160425, 142467, 42883, 88545, 298951, 160464, 94888, 269800, 314525,
    15710, 281474, 84409, 305429, 299108, 43310, 6447, 176763, 238331, 137659, 302885, 315295,
    140236, 274859, 160510, 120940, 167572, 215316, 160537, 66876, 279342, 260557, 15963, 313566,
    155622, 278481, 119382, 218373, 309602, 226317, 160618, 170564, 160643, 155740, 153292, 94068,
    160698, 238482, 275063, 209789, 160774, 118409, 117606, 160809, 286331, 313826, 160876, 16348,
    251995, 314888, 195339, 113576, 67381, 160927, 160944, 160968, 161952, 255773, 161999, 162028,
    118851, 162037, 290075, 106669, 162053, 189659, 18097, 253729, 162192, 251468, 308056, 18420,
    162291, 178133, 162329, 162339, 99280, 298302, 326163, 314136, 213291, 162470, 162495, 118870,
    255825, 38563, 119689, 272113, 78941, 255842, 50689, 24907, 162554, 106958, 234477, 109746,
    18905, 255898, 288894, 162575, 19023, 162655, 127774, 253454, 196123, 79022, 207791, 118003,
    211822, 275663, 162703, 324167, 302939, 300414, 265115, 82408, 118917, 247720, 19427, 162778,
    162799, 150304, 227844, 150327, 25068, 258683, 127914, 45428, 162832, 303474, 162858, 153867,
    157456, 171675, 263092, 162890, 19773, 129084, 275698, 162912, 118073, 162954, 135277, 115722,
    150691, 163103, 79138, 157484]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [32, 47086, 25242, 25435, 8153, 27319, 36323, 192622, 49809, 59001, 70222, 138000, 76660, 32871,
    165453, 69976, 154321, 100222, 82751, 25401, 49938, 70025, 49458, 115913, 49448, 145177,
    27432, 115932, 39212, 118602, 79317, 50738, 51950, 8552, 135791, 120428, 29085, 8526, 8771,
    204555, 513, 74625, 229170, 100239, 95166, 20706, 109839, 25814, 135842, 51433, 165423, 20638,
    20531, 25926, 76094, 31916, 110048, 38732, 277662, 70540, 100599, 109973, 246014, 211911,
    110234, 109855, 165699, 116130, 1895, 38899, 110214, 9966, 116361, 168056, 216244, 222625,
    137784, 163213, 166496, 163266, 52642, 59630, 8959, 76970, 180610, 100301, 151020, 228865,
    110991, 110288, 60099, 120357, 50908, 33232, 1643, 79923, 9741, 198724, 75972, 137123, 11653,
    100628, 21213, 9544, 79210, 39575, 1271, 145409, 240808, 141226, 122330, 74749, 28630, 165781,
    84770, 241239, 77839, 80295, 82662, 179011, 108827, 151890, 32818, 247982, 109581, 10789,
    93483, 110284, 59985, 48557, 121695, 157562, 49531, 203358, 118248, 1621, 60241, 52168, 46244,
    83117, 280383, 156879, 144634, 142886, 110422, 154944, 10574, 22421, 119823, 180934, 173978,
    268081, 274114, 216401, 130445, 163641, 112279, 32068, 83682, 30425, 55122, 55202, 111580,
    111051, 166586, 120764, 287191, 165756, 79473, 111228, 163776, 55660, 12970, 228366, 214242,
    82927, 101686, 52690, 38808, 31929, 110165, 249778, 75179, 138468, 166620, 242098, 165836,
    123625, 119806, 22441, 154101, 197102, 104673, 219575, 86350, 104717, 22513, 72698, 138912,
    104720, 163852, 111467, 118761, 214331, 291655, 112211, 72037, 105063, 82635, 166767, 3769,
    163670, 169392, 212653, 3872, 103300, 55103, 72137, 144126, 23465, 55191, 55232, 93736,
    123222, 83718, 97339, 63864, 83729, 243908, 142916, 278157, 21977, 117346, 208321, 12437,
    152449, 4373, 229470, 111199, 83279, 167252, 94392, 32104, 129621, 232539, 50320, 13669,
    12887, 30637, 122656, 112063, 165893, 105499, 164080, 291531, 216491, 214737, 315425, 329419,
    329682, 166902, 166960, 228481, 301999, 132991, 170196, 229691, 164535, 142457, 167561, 37944,
    122225, 140079, 122780, 209537, 191114, 113318, 289981, 317199, 307014, 209646, 24408, 24469,
    16028, 38046, 261133, 143570, 144912, 324013, 202311, 167074, 101265, 103839, 18282, 183985,
    167770, 167779, 18362, 300372, 315154, 106824, 165290, 18617, 118470, 282377, 248503, 18785,
    178226, 313468, 178254, 78978, 31578, 284162, 79086, 115397, 319393, 69396, 118051, 150583,
    156316, 256351]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [8096, 79155, 39161, 123599, 25310, 25334, 28307, 75816, 81918, 228157, 84764, 51801, 76700,
    115848, 168016, 70207, 236033, 51988, 74578, 75917, 20664, 33550, 110367, 51890, 219219,
    145605, 118227, 168348, 243889, 198058, 102561, 79250, 27406, 79695, 168397, 21473, 11017,
    151969, 168100, 168186, 141174, 31886, 102338, 21676, 9228, 151214, 76761, 52876, 52831,
    28611, 80522, 28753, 175243, 86161, 172193, 21864, 131820, 29296, 36800, 84988, 141526,
    290725, 12049, 105073, 144680, 72148, 100974, 308158, 136340, 167447, 226166, 122745, 308808,
    113295, 58176, 69379, 239308]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39161, 123599, 25310, 76700, 75816, 81918, 51801, 70207, 236033, 31761, 168016, 75917, 163158,
    51890, 145605, 28349, 85581, 52876, 168387, 51645, 141174, 28550, 21341, 75043, 118227,
    168348, 80522, 243889, 86161, 32743, 53132, 9144, 52831, 168367, 79695, 194200, 124207,
    175243, 290725, 168186, 136340, 33275, 9690, 25688, 21146, 145462, 39682, 21403, 76761, 28753,
    70575, 165719, 208142, 172193, 21864, 35988, 29296, 84988, 141526, 204781, 54822, 23431,
    12063, 96492, 144678, 55264, 72148, 163945, 185937, 80782, 100974, 155302, 168420, 146598,
    36820, 3072, 46553, 166287, 168544, 15179, 160011, 303688, 56342, 231412, 160492, 56652,
    308808, 294201, 58176, 162067, 221150, 255806]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8096, 79155, 39161, 38697, 207108, 25334, 20222, 228157, 76700, 25773, 75816, 35563, 84764,
    51645, 107458, 115848, 168016, 85100, 304249, 20664, 110367, 47961, 31886, 33550, 219219,
    118227, 116144, 145158, 141174, 102338, 145605, 145566, 175243, 11017, 151969, 168100, 223422,
    74614, 8428, 21660, 9228, 27677, 151214, 104211, 123792, 28753, 79695, 86161, 11033, 100763,
    117055, 29855, 102098, 11473, 100974, 308158, 278307, 231102, 281890, 324391, 226166, 306955,
    122745, 113295, 16038, 88989, 19170, 69379, 284194]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [58932, 207108, 38697, 20222, 39190, 75816, 20581, 25773, 35563, 75917, 115848, 70073, 241821,
    107458, 31761, 70150, 85100, 31886, 39465, 163158, 36486, 47961, 110367, 145605, 33550, 27677,
    75043, 71080, 145566, 168121, 141174, 70404, 33275, 448, 102338, 47337, 21146, 39682, 1673,
    104211, 123792, 33681, 72500, 11017, 22407, 223422, 59121, 52355, 21660, 22156, 9690, 145462,
    9144, 70575, 60207, 60458, 32493, 180265, 157898, 54289, 100763, 10208, 71959, 163546, 269044,
    189262, 3635, 2560, 55264, 185937, 308158, 87124, 146598, 30721, 192980, 281890, 324391,
    226166, 306955, 250517, 113295, 88989, 165183, 168582, 115430, 284194]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [47086, 25242, 27241, 38697, 8166, 25435, 8153, 32663, 59001, 70222, 145177, 165453, 32871,
    154534, 27434, 49938, 213, 76660, 75917, 27283, 272312, 69976, 39212, 70404, 8532, 141174,
    120428, 118555, 145237, 118602, 32743, 82803, 39375, 171828, 49458, 115932, 163184, 241821,
    95166, 8771, 31761, 100239, 154517, 20706, 163158, 28550, 21146, 277662, 75043, 59880, 21341,
    71671, 1895, 36486, 100599, 110255, 9690, 53132, 1172, 116130, 104211, 168121, 27417, 163209,
    166484, 240411, 110296, 145605, 240808, 168340, 253531, 110234, 166520, 33275, 109825, 60099,
    157562, 74823, 203358, 145462, 163305, 76151, 60458, 151036, 145756, 110991, 8526, 59121,
    70540, 21213, 47337, 25688, 151183, 145548, 1643, 9144, 168056, 60207, 241239, 110165, 189847,
    152144, 10764, 49531, 39682, 141226, 217569, 9741, 92434, 52168, 151020, 35191, 124175, 60766,
    119823, 11430, 80020, 232539, 22911, 163776, 52355, 9520, 70765, 39863, 22188, 124576, 75179,
    96287, 84848, 248657, 60783, 208142, 156879, 142886, 61025, 40088, 120099, 173978, 179232,
    163520, 216401, 111344, 11983, 112279, 119057, 185895, 55103, 96492, 123222, 37619, 30551,
    163740, 169132, 146483, 259681, 152617, 254110, 145920, 83322, 100701, 117439, 246176, 146598,
    203677, 112704, 21660, 122330, 242098, 242126, 107617, 172193, 38949, 154944, 154966, 22441,
    23320, 75445, 269044, 22513, 84988, 61610, 208449, 55870, 96993, 163852, 136789, 230280,
    224580, 167217, 112204, 167207, 105063, 163670, 72790, 172551, 119897, 147034, 144118, 147064,
    111580, 219688, 55268, 179307, 163945, 63444, 287191, 117346, 83779, 80782, 12437, 155302,
    40913, 152476, 4373, 163715, 62702, 158703, 103495, 61803, 105427, 163763, 306276, 94715,
    211976, 50320, 119275, 11619, 30637, 55660, 165553, 164019, 56105, 188402, 36820, 143184,
    165889, 164080, 101127, 164150, 216491, 261794, 276094, 329419, 164220, 319498, 152799,
    300264, 164316, 106135, 167511, 14953, 27958, 193898, 159967, 228481, 15179, 268646, 284737,
    160146, 249659, 164533, 309848, 170318, 66257, 209375, 170378, 37944, 186761, 6128, 164563,
    6235, 314837, 160492, 24408, 324647, 24469, 177271, 164671, 164682, 165046, 58149, 165087,
    165094, 313422, 306538, 162221, 300372, 18395, 127414, 103923, 165209, 127483, 165242, 315154,
    173359, 222104, 165290, 35404, 35422, 178254, 168582, 150214, 319676, 309236, 74374, 178636,
    292679, 251718, 247832, 165369, 58740, 150591, 163012, 211084]
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 51801, 166047, 192622, 51645, 70025, 25401, 25310, 32228, 198488, 49448, 165423, 115913,
    20638, 92346, 123599, 28349, 51890, 27319, 100222, 79317, 513, 36323, 204555, 166496, 52876,
    109855, 31916, 165699, 52642, 145497, 80295, 168387, 11653, 51688, 52690, 33232, 21682,
    116361, 52668, 165781, 77839, 38732, 198724, 109581, 51950, 9966, 70911, 166090, 85581, 76970,
    52831, 768, 84770, 38899, 3277, 100628, 158496, 173923, 111228, 12849, 110048, 141237, 70717,
    38800, 150980, 75972, 138468, 165719, 83117, 165836, 146005, 219329, 32818, 22421, 119806,
    232130, 100580, 72698, 141526, 130445, 138912, 23431, 290725, 229373, 72037, 163641, 166767,
    12200, 55122, 55191, 55202, 208562, 83718, 175786, 165756, 136340, 94392, 32106, 129621,
    29397, 12970, 105499, 315425, 302295, 166874, 166902, 141845, 144376, 166953, 250135, 166287,
    168544, 160011, 303688, 66165, 305397, 56342, 176662, 167561, 176677, 236524, 221992, 93188,
    307014, 113381, 16028, 38029, 261133, 18362, 106824, 313454, 248503, 18785, 156316]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [58932, 207108, 25310, 166047, 84765, 51801, 32306, 59268, 32228, 102377, 95849, 49448, 59367,
    96198, 20638, 115913, 198488, 28349, 51890, 513, 153980, 145497, 51688, 9966, 145158, 52642,
    116247, 21303, 244423, 168387, 166166, 35653, 25607, 151123, 22156, 47629, 21682, 1583,
    241879, 165465, 60794, 166150, 155154, 158496, 163458, 269037, 52674, 39575, 70911, 30003,
    1449, 82253, 198724, 145964, 104625, 155212, 109581, 112211, 112662, 12849, 139059, 228366,
    1517, 116321, 47281, 52690, 166090, 212082, 141237, 146005, 219329, 110863, 199226, 45892,
    101719, 11884, 72698, 141526, 26778, 219617, 138912, 237089, 254030, 290725, 135873, 117068,
    163641, 3655, 244001, 105118, 12200, 208562, 136340, 169112, 96677, 208340, 248757, 61831,
    32106, 197623, 13691, 72369, 124852, 278224, 5212, 281678, 141845, 144376, 220064, 322871,
    160011, 250256, 157104, 56200, 303688, 305397, 56342, 231408, 313507, 113381, 223537, 140444,
    244971, 282024, 173099, 88817, 149017, 275096, 197852, 262768, 122944, 278904, 310520, 106824,
    294944, 149996, 46853, 295998, 150383, 251780, 315202, 156316]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32, 27254, 58932, 79155, 207108, 39190, 192622, 25773, 27319, 70025, 36323, 25401, 20222,
    75892, 165423, 229170, 74625, 20581, 39465, 204555, 32228, 85100, 20638, 31878, 109855,
    100222, 70150, 27677, 165699, 110214, 100628, 115913, 79317, 9966, 71080, 1673, 116361,
    116247, 54289, 269037, 32785, 145566, 109973, 1621, 165781, 9553, 84770, 38899, 46244, 83117,
    3379, 223422, 111228, 94392, 228366, 33546, 110284, 1517, 31916, 33232, 145409, 95272, 60241,
    198724, 249778, 180265, 21827, 143792, 100763, 22407, 22421, 71959, 30245, 11884, 95237,
    72698, 23360, 11984, 163641, 2560, 166767, 55202, 83718, 142916, 105319, 29397, 81181, 12974,
    214242, 291531, 291031, 66165, 281890, 324391, 226166, 306955, 113318, 307014, 43986, 106824,
    18785]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32, 27254, 58932, 79155, 207108, 39190, 25773, 84765, 36323, 85100, 165423, 32228, 32306, 298,
    27458, 39465, 223021, 70551, 70150, 204555, 51688, 102570, 31878, 116247, 145497, 28349,
    269037, 52412, 1583, 26086, 54289, 82297, 145158, 35653, 985, 145566, 104482, 9553, 38899,
    155212, 3379, 11884, 62133, 117068, 152398, 37107, 35583, 1517, 27406, 1251, 31916, 47629,
    1449, 52523, 38887, 116361, 1621, 768, 85410, 9750, 165465, 131191, 21827, 219329, 152031,
    146199, 100763, 71959, 96173, 30245, 230894, 95357, 23360, 172502, 254030, 290725, 163458,
    169603, 2560, 3655, 166767, 83718, 61831, 111228, 23676, 81181, 147423, 12974, 261750, 291531,
    200133, 220068, 5636, 160011, 148431, 121555, 113381, 197852, 248503, 46853]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 47086, 25242, 8096, 27254, 79155, 58932, 207108, 38697, 25773, 39190, 27319, 25462, 115848,
    192622, 25435, 51645, 36323, 85100, 154534, 20222, 8153, 35563, 49458, 70025, 76660, 69976,
    39465, 100239, 49938, 102338, 33269, 204555, 135791, 74625, 198542, 25401, 31878, 107458,
    59121, 109855, 47961, 141174, 75892, 115913, 50738, 448, 120428, 145566, 145158, 39212,
    118602, 33550, 27432, 20638, 70150, 207917, 20642, 27677, 240808, 1673, 116361, 246014,
    110214, 180814, 228865, 70540, 76094, 110296, 110367, 9544, 145605, 145409, 36486, 38899,
    27748, 154966, 20371, 20531, 109964, 1271, 1434, 109973, 1621, 241239, 196333, 137123, 100628,
    222734, 22441, 223422, 21660, 22156, 47337, 31916, 123792, 71010, 110165, 163213, 100301,
    33681, 47637, 35191, 150980, 75972, 205918, 248679, 21827, 54289, 22407, 22421, 23205, 30245,
    22513, 189262, 112279, 93483, 83682, 2668, 229421, 37619, 144692, 79477, 111228, 12970,
    214242, 115932, 109825, 110284, 59985, 48557, 1517, 50908, 33232, 52523, 118248, 95272,
    104211, 216244, 77839, 60458, 249778, 249279, 156916, 110422, 11811, 100763, 71959, 11884,
    214306, 11984, 104720, 291655, 105063, 97137, 3635, 2560, 91624, 169392, 179106, 3872, 111580,
    83729, 111084, 142916, 117341, 4303, 117346, 152449, 11578, 147385, 50320, 112704, 165557,
    164019, 112063, 168218, 207480, 209011, 228481, 278307, 291031, 303915, 192980, 281890,
    324391, 226166, 306955, 122225, 181295, 325367, 250517, 113295, 113318, 317199, 298791,
    202311, 167737, 174637, 18617, 45034, 50718, 127705, 321720, 309789, 284162, 115430, 284194,
    120257]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25265, 39161, 59001, 25334, 20169, 76700, 95166, 228157, 82751, 49809, 74614, 60099, 304249,
    11017, 145177, 51950, 26047, 9228, 93345, 38732, 52168, 151020, 11033, 34054, 181741, 104673,
    216401, 116517, 144126, 111103, 4373, 83279, 94392, 125002, 280727, 194878, 289981, 78978,
    118049]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [27241, 59001, 25334, 70073, 70404, 82751, 32228, 74614, 213, 79668, 93345, 145177, 32871,
    21213, 75043, 9741, 76151, 198724, 166492, 77545, 169049, 240411, 77117, 60099, 116247, 60207,
    38732, 151020, 131191, 157898, 10574, 216401, 23360, 144118, 132991, 300372, 165209, 106824,
    168582, 118051]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [8130, 25265, 27241, 25334, 70073, 20169, 82751, 35583, 228157, 74614, 104420, 20959, 20480,
    304249, 9228, 93345, 131191, 77545, 145175, 77117, 36392, 51950, 26047, 77813, 38732, 21096,
    11017, 120495, 34054, 154944, 10182, 104673, 216401, 23418, 147034, 111103, 26885, 125002,
    280727, 253617, 118049]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [8130, 27241, 82751, 70073, 32228, 35583, 104420, 213, 79668, 304249, 198696, 22954, 1643, 9328,
    77545, 49925, 77117, 36392, 26047, 26086, 116247, 168121, 21096, 131191, 22316, 34054, 154944,
    10182, 35316, 169049, 23418, 147034, 145017, 111103, 81181, 280727, 132991, 303683, 321790,
    253617, 168582]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 47086, 27241, 38697, 79155, 207108, 27254, 58932, 25462, 8166, 27319, 115848, 39188, 25773,
    25435, 20222, 8153, 36323, 85100, 154534, 32228, 165423, 109804, 27432, 75892, 145177, 145158,
    49938, 31878, 102570, 204555, 135791, 213, 198542, 241821, 49458, 115932, 35583, 47961,
    175178, 104420, 118602, 39465, 110296, 25495, 70150, 145566, 116361, 269037, 27677, 116247,
    448, 82756, 47337, 75043, 26086, 38899, 110367, 151050, 1271, 71080, 9131, 1673, 36486,
    104211, 166522, 77117, 20642, 21213, 9544, 145605, 74823, 20835, 1621, 35191, 33546, 1434,
    1643, 1583, 144995, 123792, 168121, 60207, 60458, 143775, 145756, 100763, 154966, 30245,
    189262, 37107, 109825, 59121, 9520, 21660, 109964, 31916, 1523, 47428, 39863, 21146, 1188,
    9144, 95272, 768, 9553, 9741, 241239, 33681, 118307, 150980, 75972, 249778, 205918, 144079,
    1750, 197053, 222734, 248679, 131191, 21827, 54289, 2140, 313912, 110422, 155251, 231482,
    22405, 10574, 11884, 135428, 2668, 13339, 37619, 144692, 11578, 111228, 87369, 13696, 12974,
    214242, 70540, 52355, 85328, 1517, 50908, 27406, 22156, 52523, 917, 196333, 124576, 83117,
    41180, 142886, 86206, 241898, 11811, 146199, 249620, 154944, 22441, 71959, 35322, 169049,
    101719, 111344, 22513, 55842, 208449, 23360, 11984, 62133, 36153, 137323, 2560, 166767,
    147034, 111580, 232451, 185816, 142916, 13440, 287191, 147385, 81181, 165557, 164019, 237973,
    318140, 152799, 296980, 290162, 164316, 316400, 164442, 182599, 278307, 303915, 309848,
    170378, 281890, 324391, 226166, 306955, 122225, 312573, 42935, 314837, 325367, 250517, 113295,
    165587, 155769, 197318, 285307, 321790, 306538, 174637, 18395, 305867, 18649, 270727, 291266,
    150076, 134973, 153753, 190409, 168582]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25242, 192622, 70025, 70404, 69976, 25401, 39212, 32871, 79668, 165453, 20638, 120428, 74625,
    229170, 165699, 115913, 33275, 100239, 76660, 272312, 107458, 118555, 59889, 27748, 240411,
    60099, 165781, 23320, 229421, 223422, 32743, 110284, 151101, 39682, 240808, 109973, 76151,
    110165, 166492, 151020, 143792, 22421, 288789, 163546, 216401, 112211, 97137, 112279, 163670,
    72790, 83682, 144118, 111084, 225031, 112704, 283198, 291531, 216491, 284638, 300264, 228481,
    291031, 113318, 43986, 165062, 183985, 165183, 300372, 273476]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [32663, 203191, 70404, 48371, 32306, 69976, 39212, 35653, 70551, 165453, 75917, 118555, 27458,
    223021, 272312, 240411, 598, 9708, 76660, 262, 100239, 79617, 21341, 22954, 110309, 38887,
    85410, 48588, 9750, 163209, 151020, 137200, 96337, 53398, 32743, 104154, 60099, 110059,
    212082, 1172, 39682, 207309, 240808, 166484, 21096, 3146, 102851, 145732, 131300, 54331,
    83534, 131451, 96173, 55870, 32041, 167217, 228965, 117068, 124692, 95657, 144118, 96532,
    83218, 225031, 152398, 83969, 165889, 319355, 283198, 164148, 5584, 261959, 119335, 267159,
    257140, 293457, 197852, 300372, 46853]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [8130, 203127, 27339, 51645, 192622, 69976, 25401, 39212, 20371, 79668, 74625, 20470, 8742,
    100239, 115913, 27458, 8323, 120428, 107458, 59889, 27748, 198696, 240808, 48588, 110165,
    163213, 119147, 223422, 36392, 26047, 151101, 22954, 1349, 110309, 85383, 9708, 21096, 249279,
    156916, 34054, 22421, 288789, 96173, 11292, 97137, 163670, 83682, 47488, 111084, 228367,
    283198, 228481, 261959, 113318, 253617]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [204286, 8130, 203127, 27339, 72, 32663, 70404, 165453, 20371, 20470, 48371, 223021, 27458,
    168810, 9708, 115913, 92349, 240411, 107458, 3119, 9750, 145303, 33619, 163209, 197, 36392,
    479, 598, 151101, 22954, 212082, 110308, 104551, 83534, 131451, 96173, 11292, 240246, 119147,
    172500, 228965, 47488, 225031, 205126, 283198, 5584, 197852]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [207108, 38697, 94136, 27241, 8166, 115795, 84765, 95, 32663, 165453, 8352, 145158, 39212,
    27434, 145177, 130971, 27458, 272312, 47961, 20460, 262, 70404, 35653, 48492, 104154, 198519,
    102379, 8526, 240411, 175178, 157504, 180605, 168664, 143468, 245620, 223021, 51433, 145189,
    122013, 163139, 240914, 70551, 39375, 145212, 25853, 93019, 190544, 269037, 20783, 8644,
    173649, 59312, 145275, 156827, 116247, 154830, 47210, 145523, 75043, 52626, 52509, 203250,
    22156, 116064, 123139, 47629, 145414, 145462, 207309, 1583, 9144, 145664, 116319, 1251, 9623,
    145434, 79945, 21213, 21341, 110367, 35262, 48056, 25688, 145548, 39863, 1542, 1190, 145350,
    163257, 131051, 104160, 166520, 145605, 47337, 145450, 110389, 217569, 163227, 203287, 1237,
    122034, 92823, 189847, 9275, 52880, 21146, 3111, 145625, 156427, 1091, 80463, 118307, 59786,
    110296, 52355, 1643, 38887, 31933, 157621, 145569, 145497, 243869, 196333, 277501, 163209,
    145286, 92811, 212082, 185667, 9750, 241333, 74823, 79360, 49977, 145964, 141331, 10808,
    145727, 96337, 145756, 137073, 144985, 61949, 291320, 116419, 229111, 214088, 145852, 172010,
    10827, 199149, 146713, 61223, 60875, 80587, 147430, 242098, 180398, 138528, 246053, 116870,
    1828, 154702, 10478, 77515, 224312, 39936, 107549, 110863, 146230, 146963, 146252, 146256,
    40385, 21702, 1731, 157742, 228379, 22268, 146005, 146022, 54287, 231822, 219329, 54289,
    146074, 146809, 146822, 157907, 3446, 110756, 122358, 122371, 249620, 62023, 151588, 147525,
    214301, 23273, 147542, 111401, 118749, 165775, 23418, 172502, 142558, 135873, 163458, 112257,
    212625, 117164, 232351, 12910, 94743, 72369, 182248, 36820, 123488, 49593, 1913, 54259,
    116820, 77201, 21827, 21872, 146086, 208045, 2299, 146883, 147509, 47475, 71959, 35322,
    146944, 219600, 123124, 119177, 61602, 81976, 32020, 219617, 23360, 213568, 199537, 34129,
    213142, 224580, 237089, 2487, 169603, 41290, 172517, 158052, 3655, 277351, 32062, 163888,
    87246, 107821, 95657, 182072, 223447, 172551, 48142, 2724, 47508, 131678, 49019, 62503,
    225031, 72190, 182210, 129733, 146493, 147276, 143507, 245641, 145877, 158728, 151761, 145920,
    147366, 13622, 147385, 83885, 146587, 146620, 119275, 103062, 3062, 146649, 146689, 63004,
    83969, 116767, 85636, 110553, 147465, 146768, 25893, 147477, 172344, 119045, 34086, 208449,
    95357, 158232, 13781, 135428, 228965, 117068, 3609, 72724, 3674, 232394, 185895, 91624,
    105118, 158308, 92618, 147032, 116645, 26793, 123205, 48936, 147062, 147072, 105184, 55268,
    146336, 208562, 23543, 131508, 50235, 237755, 224839, 63361, 268759, 2825, 50084, 147129,
    117306, 103446, 72885, 146403, 152398, 117313, 23590, 109006, 205107, 100969, 144570, 144692,
    83256, 172585, 281614, 147657, 135486, 111852, 49048, 147241, 145866, 72258, 174945, 168871,
    154763, 147305, 12756, 147701, 13635, 13662, 96902, 241640, 147395, 138852, 147423, 4611,
    152728, 118979, 21590, 96173, 290520, 122556, 100849, 30452, 82313, 4937, 219688, 72148,
    147584, 141621, 146389, 185937, 279297, 169114, 169132, 249850, 155329, 111935, 76344, 145898,
    145909, 23662, 22843, 77345, 81181, 291880, 14078, 271095, 268772, 32125, 300460, 283374,
    272401, 129633, 318451, 261750, 139272, 221815, 269396, 312446, 315966, 200072, 164148,
    278224, 174966, 314654, 179352, 14330, 214739, 5212, 105800, 281678, 200133, 223948, 225355,
    219860, 205235, 14387, 147727, 159346, 306797, 159369, 164252, 132514, 314692, 147850, 273521,
    298700, 300612]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [232785, 272497, 310567, 147861, 147877, 314731, 179445, 5504, 176271, 139454, 280636, 194593,
    147951, 147978, 147990, 23831, 220068, 181195, 5670, 196497, 148109, 315462, 322476, 148122,
    106212, 5736, 148131, 309476, 225725, 42388, 225740, 253871, 148188, 148195, 159789, 148240,
    164387, 24036, 148262, 287656, 148298, 24053, 148316, 244628, 285376, 233149, 176466, 197753,
    148352, 200703, 164442, 170050, 84271, 160023, 148431, 274648, 191943, 73476, 170156, 91980,
    160146, 170197, 300658, 328615, 244125, 117468, 322096, 279579, 325839, 164533, 175001, 15484,
    298446, 170302, 214044, 229752, 310260, 170378, 181249, 209394, 226065, 284907, 226109, 37959,
    139928, 119323, 119335, 261183, 314078, 164563, 306902, 306918, 220297, 266106, 236524,
    133311, 278379, 307540, 119374, 43064, 93188, 160492, 278449, 148512, 288658, 289981, 117569,
    148570, 233558, 51318, 148608, 148634, 148645, 148682, 15963, 148716, 37994, 148837, 327109,
    266125, 201451, 311122, 209789, 231115, 226423, 179738, 113523, 7094, 16407, 265816, 314888,
    266356, 160907, 265851, 226571, 149167, 228605, 218389, 262348, 140609, 123264, 314898,
    250983, 269997, 140643, 270022, 133975, 161159, 187384, 133986, 173178, 174447, 180336,
    170804, 166005, 170831, 329385, 123327, 209918, 255076, 164822, 191127, 164835, 318303,
    164857, 300906, 277608, 325382, 161258, 244677, 166021, 181336, 170976, 226729, 314964,
    314990, 278636, 252314, 277421, 161310, 118845, 235476, 229032, 129242, 140731, 317664,
    161424, 215503, 130196, 161475, 16890, 209994, 161530, 95100, 117759, 308316, 238835, 187488,
    277119, 89480, 283885, 286190, 57549, 149200, 215537, 149285, 89675, 187569, 149304, 315042,
    284772, 304276, 230606, 149334, 314603, 68075, 149375, 149411, 201822, 68167, 264690, 149488,
    84621, 201929, 177705, 285055, 195795, 243306, 227021, 260713, 149603, 134536, 149631, 68286,
    17466, 149635, 261044, 198381, 149665, 149689, 149715, 44590, 149738, 17560, 227105, 136625,
    149763, 149782, 149802, 177844, 143717, 315134, 7872, 267588, 149855, 174599, 149866, 129267,
    149903, 303342, 44792, 134765, 149909, 165011, 121253, 301735, 8021, 17934, 165046, 289654,
    58151, 197852, 161999, 162028, 324070, 307343, 119658, 253356, 297369, 221150, 178031, 313408,
    304133, 262768, 202405, 122944, 171382, 38454, 179991, 18395, 104384, 178127, 165209, 205757,
    262834, 259200, 210567, 99280, 315175, 231139, 296443, 222106, 18593, 262950, 127613, 134890,
    99379, 264987, 205838, 35422, 149977, 35435, 149996, 24883, 46853, 24911, 150058, 227576,
    150179, 150214, 150245, 150265, 150304, 156626, 227844, 253364, 273359, 150383, 178642,
    156199, 292679, 150412, 185335, 315202, 150527, 150538, 123579, 25178, 150591, 150607, 51417,
    234785, 150630, 19893, 153938, 108528, 163103, 319711, 211896]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37c0 : List Nat :=
  [27254, 74545, 79155, 32228, 277662, 203182, 32306, 51688, 198465, 51717, 183662, 207902,
    118939, 59027, 213922, 8499, 32258, 186, 213, 59001, 115884, 75917, 118524, 25529, 109823,
    141187, 102554, 32743, 192635, 198488, 109825, 51890, 118602, 109882, 115869, 28349, 142170,
    223591, 47271, 154553, 241821, 110308, 45741, 71671, 85581, 154534, 77117, 59538, 288391,
    52604, 96196, 53132, 154803, 9690, 39682, 91496, 163184, 21660, 155087, 9842, 171828, 60099,
    154780, 118211, 93051, 120078, 60294, 151036, 1517, 29436, 39892, 118174, 141226, 104211,
    253531, 110105, 26420, 21573, 192763, 102362, 9377, 59800, 296839, 224201, 230817, 8532, 9520,
    203358, 151187, 21273, 168340, 138166, 59880, 107526, 207121, 144422, 60458, 75111, 76920,
    166484, 35191, 95197, 85328, 100733, 70765, 116238, 9741, 145323, 154668, 141285, 228276,
    154879, 137200, 154924, 53520, 75346, 174894, 77527, 245970, 151123, 47321, 184088, 3089,
    31725, 145082, 84884, 9580, 151109, 173701, 35675, 91249, 155164, 208059, 27796, 2277, 241918,
    10443, 47661, 2341, 2391, 110805, 154704, 10516, 152144, 22567, 219642, 112204, 91656, 49127,
    52674, 154643, 48603, 102629, 83400, 124175, 96287, 154837, 208119, 155127, 151248, 104625,
    141355, 193470, 77985, 240980, 219352, 189905, 27820, 169294, 198837, 109581, 219553, 163510,
    228904, 245453, 214238, 184962, 169355, 137323, 29839, 37017, 124692, 55973, 199325, 2865,
    152617, 14051, 249714, 52412, 1381, 27649, 145377, 116321, 118261, 142535, 154863, 41180,
    198910, 109437, 208142, 191217, 154886, 85774, 155168, 155193, 110889, 313912, 155212, 2199,
    175428, 157798, 94531, 144500, 129163, 154944, 154966, 111279, 157868, 55777, 100397, 221730,
    36890, 22547, 116991, 199515, 132055, 36153, 276733, 237105, 157983, 48868, 86498, 30349,
    91643, 232148, 188493, 155017, 141597, 48670, 158606, 80979, 103399, 13403, 83218, 122174,
    2848, 184098, 97445, 81115, 155302, 168420, 152476, 105312, 111783, 185409, 120582, 112453,
    169452, 259681, 37713, 96754, 248757, 154205, 13607, 155365, 55520, 155391, 116797, 100599,
    122297, 1746, 142886, 61025, 174922, 218551, 152172, 230904, 116192, 219591, 111362, 218229,
    112134, 172409, 219470, 103173, 32041, 290725, 11430, 53855, 244001, 158079, 158297, 165861,
    101783, 103251, 237646, 41377, 144118, 23465, 86981, 62304, 194081, 152325, 37606, 105283,
    5034, 240582, 107723, 163715, 112430, 128474, 155052, 72272, 103495, 83322, 294134, 55513,
    152639, 130891, 152683, 105460, 203677, 56105, 83374, 142325, 158899, 32134, 164080, 87510,
    236215, 219179, 105724, 276094, 309303, 244859, 293137, 152799, 64864, 132575, 321541, 125303,
    155429, 159574, 148145, 148165, 14953, 242554, 242573, 291963, 155564, 154441, 108320, 315815,
    272611, 191899, 153077, 284737, 283676, 56200, 73521, 309848, 315825, 225944, 209381, 265665,
    15565, 121555, 302043, 274725, 314525, 155637, 144158, 294652, 197314, 279243, 255017, 262397,
    174476, 161273, 119938, 226747, 189521, 307752, 161418, 161443, 228659, 315524, 307968,
    117807, 155880, 229992, 134452, 263540, 262579, 247306, 155920, 221098, 264823, 306487,
    134547, 166391, 227089, 256334, 153548, 195858, 24769, 328117, 17632, 171078, 315618, 315115,
    260941, 202161, 315147, 161914, 327444, 171162, 156064, 144969, 316707, 38340, 295200, 188834,
    273969, 252243, 165087, 290075, 106678, 171328, 217870, 306538, 68894, 18407, 229060, 239001,
    173359, 314136, 175121, 212905, 257556, 202651, 117958, 255842, 153737, 255892, 150294,
    150327, 156217, 156250, 165371]
private theorem eq37c0 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0)
  c37c0 = m37c0 := by decide +kernel
private noncomputable def c37c450 : List Nat := [74475,289825,156303,150613,228955,19906]
private theorem eq37c450 : m37c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1,
  0) c37c450 = m37 := by decide +kernel
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0)
  (c37c0 ++ c37c450) = m37 := (fastChain eq37c0 eq37c450)
private noncomputable def c38 : List Nat :=
  [81885, 8125, 51613, 203191, 76660, 28405, 32871, 20870, 28659, 59276, 50787, 8701, 190699,
    95164, 82228, 20607, 70292, 59342, 36443, 35519, 228189, 120428, 25607, 8771, 174, 69976,
    153980, 168672, 59367, 74802, 36560, 110000, 110195, 76125, 59608, 156703, 32322, 116001,
    71185, 109999, 240808, 230396, 163305, 50826, 32404, 110148, 60207, 154745, 54634, 94437,
    33275, 70540, 108571, 9203, 151050, 1398, 27677, 52713, 8931, 141237, 36486, 110234, 94185,
    52196, 151020, 157683, 72416, 204445, 84848, 296487, 181918, 95292, 53324, 156917, 22441,
    285914, 173978, 184461, 213367, 163670, 123187, 72790, 123222, 4373, 30551, 263480, 163778,
    152750, 157562, 198637, 102661, 116348, 1172, 212523, 166597, 206498, 311448, 75179, 107571,
    218973, 156937, 181738, 45892, 101719, 23320, 111381, 83568, 141526, 11983, 138622, 254030,
    12138, 41710, 76296, 53989, 131908, 111651, 123650, 152433, 144544, 158703, 156711, 97492,
    156470, 104895, 105381, 105427, 211976, 101018, 22927, 139059, 2950, 37765, 37828, 22932,
    97957, 269495, 329419, 147787, 317062, 84122, 307740, 257451, 141845, 144378, 5584, 157062,
    155515, 157091, 157104, 197544, 303688, 180674, 164548, 186761, 120876, 170476, 56492, 316225,
    56831, 326224, 300372, 18420, 103923, 268988, 162434, 18700, 178254, 162778, 162799, 288337,
    309236, 156316]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [36311, 69884, 51536, 47946, 8125, 94359, 48371, 102570, 100213, 33275, 25563, 8423, 25607,
    153980, 59376, 70620, 85273, 190699, 82228, 35519, 36443, 95164, 76836, 94437, 59367, 60275,
    123599, 70223, 51829, 150837, 110221, 27544, 150796, 74718, 168720, 128241, 207699, 168672,
    39295, 157562, 110059, 52848, 141237, 277681, 131090, 35960, 151061, 20870, 51841, 59608,
    168128, 102618, 75295, 92570, 243939, 212564, 34055, 191236, 166189, 94581, 141526, 199847,
    102950, 163778, 85505, 28721, 1172, 26084, 151075, 212523, 1605, 95292, 131191, 281598,
    122074, 53398, 136110, 151510, 157817, 22441, 54638, 173978, 23320, 83561, 84988, 172431,
    172453, 172086, 182133, 96456, 53832, 204856, 123187, 261538, 169082, 169647, 97510, 156470,
    272369, 111872, 207465, 152602, 105427, 97683, 94387, 139059, 63988, 4704, 303688, 56392,
    274678, 56492, 259802, 43083, 56831, 326224, 126472, 271369, 167009, 95018, 153482, 156618,
    229165, 277293, 171235, 18420, 247480, 34891, 231161, 68923, 268988, 162434, 288337]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [81885, 32, 47086, 58932, 8125, 85100, 109, 39190, 36323, 8153, 35519, 76660, 39465, 102570,
    70292, 95164, 33275, 8701, 48371, 20870, 447, 171799, 298, 228189, 8423, 196973, 74802, 174,
    69976, 36560, 241247, 70150, 59121, 27677, 1523, 94607, 85410, 152031, 248293, 28405, 79218,
    32322, 70540, 101686, 31916, 110059, 1449, 35889, 26086, 36486, 917, 32404, 102618, 75295,
    83534, 22441, 184461, 30551, 61831, 70223, 116001, 9203, 151050, 109964, 1398, 27406, 1318,
    20835, 768, 104482, 48588, 110148, 110195, 52196, 151020, 157683, 107571, 145732, 206621,
    96364, 131300, 281598, 54331, 53398, 82297, 131471, 101719, 173978, 23320, 11884, 2560, 41710,
    111580, 40670, 111651, 152433, 152449, 37107, 111228, 211976, 22927, 143184, 97957, 291525,
    249971, 159145, 257445, 5584, 316097, 139901, 115066, 301496, 18097, 300372, 18420, 247480]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32, 47946, 49901, 51613, 64, 85100, 105, 39190, 92349, 102570, 36323, 8423, 174, 123599, 51887,
    298, 277, 48371, 28659, 39465, 82228, 59121, 59342, 8697, 245072, 100213, 39380, 110195,
    25495, 94437, 95829, 115972, 84905, 196973, 102910, 917, 228189, 20959, 168672, 36560, 1155,
    39795, 241247, 8283, 79218, 142828, 101686, 33233, 94607, 48471, 82449, 26084, 230396, 39834,
    110025, 22441, 248293, 54638, 87224, 214493, 52797, 1523, 1449, 1599, 166597, 110148, 60207,
    79654, 102618, 157683, 72416, 10865, 77901, 130407, 213668, 184461, 94581, 104721, 111479,
    185880, 179102, 86907, 199847, 102950, 37492, 241957, 97340, 70223, 151050, 168839, 109964,
    1398, 27677, 47290, 85505, 31916, 110059, 1292, 102661, 116350, 213645, 35889, 20835, 218184,
    9115, 36486, 104482, 50826, 9413, 36659, 145732, 4794, 206621, 131300, 131191, 281598, 122074,
    116385, 53398, 26194, 53012, 54491, 146138, 243939, 3519, 96131, 101719, 152191, 11884, 13093,
    183709, 142287, 172086, 169585, 212619, 204856, 34298, 63809, 192857, 103340, 30504, 51360,
    189953, 146367, 152268, 279463, 79291, 4234, 12473, 152449, 37107, 61831, 63671, 37791, 41796,
    257192, 152750, 97957, 249971, 219882, 152889, 144378, 5584, 316101, 5900, 34589, 157091,
    194797, 220189, 180674, 274678, 133370, 56492, 259802, 43083, 95018, 89233, 195521, 140770,
    188732, 210043, 275318, 165631, 134439, 18097, 300372, 247480, 268988, 293794, 18700, 100109]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42c0 : List Nat :=
  [47946, 51590, 76641, 123599, 92357, 38708, 8283, 32306, 198465, 277662, 350, 197998, 51717,
    298, 207902, 198002, 364, 59027, 28327, 186, 213, 277, 118524, 8423, 115884, 25495, 150796,
    94437, 109803, 198488, 100213, 102554, 75917, 102570, 70114, 32741, 448, 51688, 79218, 51890,
    59175, 70223, 20959, 59276, 49936, 74718, 25906, 48366, 145255, 25563, 168672, 8903, 223591,
    39295, 20731, 240071, 150853, 150931, 102910, 120078, 28349, 36443, 183637, 95710, 218111,
    150885, 174828, 47267, 110308, 95829, 207699, 8719, 93360, 53122, 150975, 35960, 59342,
    108755, 175150, 59538, 21660, 168757, 28659, 94607, 39892, 82253, 1605, 144422, 168789,
    110221, 283446, 141285, 39834, 224201, 8762, 151050, 163313, 70765, 96196, 141237, 85581,
    59800, 75101, 135327, 60275, 51829, 154001, 192763, 21357, 1381, 71671, 21690, 1895, 230396,
    52296, 60458, 75111, 21192, 52412, 47290, 49560, 85505, 52848, 203358, 91496, 35233, 60207,
    9973, 35675, 128241, 8532, 168839, 52583, 166090, 33233, 116350, 1056, 151187, 26084, 166597,
    9377, 50826, 118261, 151109, 102618, 38794, 95197, 166189, 95263, 47321, 116321, 9690, 76107,
    110059, 171949, 218184, 77027, 145323, 277681, 52172, 151061, 36659, 61153, 151238, 155127,
    104625, 146138, 96127, 152144, 191236, 152191, 110984, 219642, 60472, 30003, 102661, 52604,
    48471, 1174, 116789, 35889, 52763, 123110, 151075, 212523, 1599, 154803, 168034, 59880,
    145303, 143773, 131371, 72416, 142869, 288996, 218740, 53398, 50074, 91543, 85833, 138268,
    53483, 54491, 151510, 198837, 163510, 191201, 152172, 22567, 104721, 172453, 158519, 86907,
    199847, 48868, 261538, 41362, 91656, 46141, 55973, 214493, 146367, 48168, 3039, 71201, 116238,
    9961, 145566, 151343, 151353, 109437, 3251, 3287, 131300, 191217, 124069, 151957, 83498,
    213482, 92570, 130407, 26510, 168954, 166166, 265510, 60612, 94526, 27802, 2277, 2341, 94535,
    136110, 110738, 144500, 243939, 169294, 33720, 157868, 221730, 23227, 152208, 10764, 94581,
    172409, 26778, 163573, 97046, 194452, 169338, 219045, 172086, 182133, 112196, 111479, 245453,
    184962, 37443, 232148, 124692, 41733, 169094, 188493, 93679, 41379, 102950, 48670, 107851,
    97340, 51360, 103412, 152294, 40806, 40827, 179141, 116669, 96647, 199325, 2856, 81115,
    152476, 169452, 207465, 174741, 158812, 248757, 154205, 96826, 155365, 14051, 152736, 52674,
    151123, 102362, 47415, 1686, 9413, 1750, 151413, 208142, 10865, 118590, 2048, 131191, 151945,
    281598, 155168, 131230, 138317, 172275, 175428, 71339, 40171, 76256, 212564, 169306, 54638,
    112111, 222422, 111362, 11336, 218229, 172431, 29688, 100805, 218113, 107788, 212619, 217325,
    214434, 53855, 244001, 204856, 86498, 165861, 131847, 30382, 119228, 192857, 144118, 263467,
    86981, 122630, 103340, 103352, 54023, 117231, 151600, 189953, 83218, 142924, 12420, 152351,
    50874, 147142, 4234, 13483, 122174, 119935, 12473, 46411, 107723, 199351, 63480, 136363,
    97510, 33949, 41493, 156807, 72272, 104895, 111910, 41021, 112537, 151302, 206681, 37107,
    76068, 116724, 94387, 12849, 96894, 152683, 63988, 41796, 4624, 257192, 54194, 203677, 112711,
    155391, 56105, 97759, 261710, 32134, 103589, 218636, 97957, 269162, 271754, 327694, 91836,
    41971, 309303, 103632, 310171, 14513, 14542, 152758, 147771, 159394, 152768, 152799, 272487,
    152854, 310794, 152870, 108154, 248647, 84148, 241055, 159537, 47833, 144378, 5584, 14895,
    152922, 315271, 329344, 186529, 242573]
private theorem eq42c0 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0)
  c42c0 = m42c0 := by decide +kernel
private noncomputable def c42c450 : List Nat :=
  [176452, 291992, 153020, 15105, 5900, 34589, 310225, 160124, 5958, 174234, 184910, 291030,
    218332, 174990, 56200, 254613, 315839, 194797, 179587, 265665, 42773, 319113, 274678, 298749,
    133370, 327736, 209480, 56482, 259802, 43083, 318214, 43519, 277515, 300843, 193403, 121031,
    43837, 323882, 233715, 155791, 286830, 273435, 211507, 126472, 260451, 321268, 271369, 167023,
    183861, 57008, 170886, 94977, 276984, 113950, 95018, 161273, 130834, 7203, 57100, 249362,
    114038, 300329, 95064, 161419, 195521, 140770, 327907, 228659, 323242, 275318, 57577, 326613,
    153424, 290451, 291592, 284024, 34811, 187680, 161656, 153482, 173225, 221098, 320157, 227089,
    153548, 229165, 227129, 24769, 140997, 228735, 153626, 173290, 328892, 217870, 18120, 184137,
    329136, 171369, 68894, 287400, 247480, 68923, 212905, 162434, 120201, 202651, 115258, 69140,
    153737, 221326, 45116, 324040, 153792, 153820, 101557, 108503, 289825, 178846, 100109, 156361]
private theorem eq42c450 : m42c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1,
  0) c42c450 = m42 := by decide +kernel
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0)
  (c42c0 ++ c42c450) = m42 := (fastChain eq42c0 eq42c450)
private noncomputable def c43 : List Nat :=
  [36311, 51536, 69884, 20181, 94359, 74545, 32228, 92349, 35519, 75806, 189165, 59001, 70162,
    25607, 153980, 120428, 85273, 32871, 70620, 82750, 241821, 59376, 82621, 9580, 154534, 82228,
    8499, 109882, 293037, 35191, 192635, 91168, 39682, 168128, 100425, 85349, 96063, 46212,
    168720, 21573, 154079, 52138, 171828, 60099, 1517, 145377, 205880, 93051, 222680, 28721,
    93399, 52425, 59608, 118174, 168340, 296839, 154886, 50048, 208059, 122395, 53520, 174894,
    157798, 219352, 189905, 77527, 61505, 34055, 172335, 163778, 39664, 85328, 100733, 76836,
    20835, 95292, 154092, 38949, 29510, 122074, 261078, 77227, 207849, 157929, 11192, 173961,
    204183, 36890, 219591, 172044, 55882, 199515, 36153, 169312, 180999, 230844, 53832, 87224,
    158297, 123187, 112453, 155052, 111872, 139059, 172647, 56137, 222763, 303688, 305388, 88276,
    209381, 325339, 135676, 161443, 17506, 134547, 166391, 255551, 195858, 252243, 99105, 297657,
    173328, 173359, 90882, 288337, 19906, 45570]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [36311, 51536, 69884, 28481, 20181, 94359, 47089, 59082, 74545, 35519, 75806, 189165, 70162,
    153980, 8203, 154035, 85273, 245072, 120428, 82750, 32871, 20397, 70620, 129095, 51616, 20336,
    85119, 92349, 293037, 71682, 33675, 192635, 171828, 59441, 116155, 33262, 27749, 154534,
    75026, 91168, 93399, 71092, 100425, 96063, 46212, 52546, 168128, 154079, 52138, 157562, 27552,
    1276, 222680, 52425, 27728, 27770, 217255, 189905, 61505, 172335, 54691, 87224, 71164, 108045,
    163778, 21675, 29438, 145377, 76836, 71069, 205880, 102724, 28721, 20835, 91345, 95292,
    154092, 154886, 122074, 50048, 151445, 261078, 122395, 11192, 173961, 204183, 71494, 107766,
    296892, 199515, 132055, 36152, 169312, 29746, 230844, 40615, 53832, 158297, 93774, 54177,
    172655, 56137, 88276, 309987, 43987, 325339, 262559, 255551, 296386, 99105, 173328, 90882,
    288337, 251725, 312116]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49901, 74545, 20106, 79155, 51613, 64, 85100, 32228, 118939, 92349, 213922, 174, 115869, 59001,
    25529, 48371, 115972, 245072, 109882, 109825, 39465, 85273, 8499, 425, 154336, 142170, 142180,
    203182, 196973, 241821, 101686, 20300, 192635, 20662, 85328, 27673, 1292, 82449, 48603,
    110105, 142664, 151460, 39380, 171828, 36562, 247953, 29436, 39795, 9741, 110195, 84905,
    33675, 154780, 100729, 1517, 116772, 1276, 31916, 1523, 85524, 1155, 96063, 87224, 77117,
    145374, 27552, 31725, 71092, 198810, 20835, 168340, 217131, 296839, 107479, 154863, 4794,
    154886, 85774, 261074, 2323, 145836, 172335, 142287, 169585, 189246, 2865, 41780, 108045,
    118211, 145377, 52713, 20987, 21273, 118174, 157612, 84884, 9580, 35191, 60555, 85696, 124248,
    83485, 193470, 116385, 61012, 2191, 2207, 77227, 53012, 173851, 129163, 219352, 154966, 96131,
    55777, 100397, 23244, 199515, 36153, 276733, 185880, 53832, 158079, 278044, 237646, 13250,
    34298, 105123, 158606, 236952, 30504, 37606, 79291, 240582, 124946, 283234, 12661, 102173,
    61831, 55513, 56045, 63671, 49127, 142325, 225179, 249971, 293137, 148145, 42543, 287701,
    272611, 284737, 225944, 236892, 310072, 307752, 161443, 149236, 220936, 134547, 166391,
    195858, 273969, 99324, 293794, 175121, 90657, 45356, 251725, 150613]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69884, 51536, 49439, 49901, 20181, 94359, 64, 28481, 47089, 92349, 35519, 48324, 20106, 120428,
    32228, 51616, 82750, 48371, 115972, 245072, 85273, 293037, 203182, 32871, 85314, 116772,
    213922, 8499, 228189, 171798, 154035, 240464, 93399, 9580, 33675, 85100, 91168, 39380, 676,
    52399, 71682, 82449, 39795, 96063, 217131, 20662, 108889, 1276, 1292, 71092, 1155, 100425,
    46212, 157612, 216272, 172335, 169585, 111500, 278044, 154780, 39585, 247953, 29438, 1398,
    27552, 205880, 222680, 31918, 20987, 223837, 20835, 52425, 21275, 27728, 21573, 91387, 296487,
    4794, 50048, 61012, 261078, 151460, 129144, 11192, 154966, 229326, 296892, 36152, 185880,
    87224, 2554, 158079, 237646, 33850, 13250, 132109, 253559, 158703, 112466, 102173, 108045,
    56045, 249971, 166816, 216537, 42543, 254590, 222763, 228509, 225944, 209381, 309987, 226223,
    269773, 270013, 315340, 182909, 183106, 99324, 293794, 45356, 288351, 251725, 268475, 115678]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204286, 32, 27254, 47086, 79155, 64, 32228, 28327, 85100, 51579, 39188, 174, 36323, 118939,
    8499, 213922, 8250, 105, 207902, 92349, 213, 183662, 224033, 20959, 35591, 8283, 102570,
    198542, 109825, 109882, 447, 298, 109823, 141187, 118602, 51887, 45741, 70223, 425, 277,
    204555, 154534, 20642, 288317, 39380, 241821, 48371, 59121, 39465, 196973, 142170, 189196,
    82756, 142828, 32258, 8701, 1523, 154363, 36486, 110105, 74802, 60207, 25495, 228189, 77117,
    700, 1517, 9544, 118174, 110195, 76920, 85566, 110025, 52187, 115869, 21660, 101686, 31916,
    1449, 52523, 1673, 253531, 48603, 243886, 230817, 102618, 52797, 36560, 110308, 141226,
    145566, 104211, 228276, 245970, 85328, 184088, 1381, 27677, 110059, 39892, 47428, 21273, 1599,
    39795, 9741, 32404, 211911, 9580, 965, 79654, 33681, 77901, 108882, 109964, 155087, 50908,
    1434, 31725, 985, 9131, 82449, 26086, 138166, 768, 110148, 154643, 145303, 83534, 110422,
    85833, 40535, 4854, 110805, 10516, 184461, 228904, 104721, 142287, 245452, 169355, 122598,
    2560, 37492, 236612, 154780, 992, 33280, 1055, 168839, 9520, 118211, 198637, 52713, 1056,
    1481, 20835, 154803, 104482, 84884, 157683, 151881, 10865, 222734, 204455, 131300, 191217,
    154886, 281598, 193470, 130407, 2191, 216890, 137831, 240980, 2277, 235728, 47661, 213668,
    129163, 219352, 229534, 100763, 190599, 48821, 22441, 131597, 131451, 55777, 101719, 23251,
    11884, 111344, 62082, 276733, 254030, 185880, 179102, 137323, 3733, 91643, 199651, 91656,
    63233, 3872, 118357, 158592, 80979, 199133, 184098, 81115, 185409, 151050, 1110, 100729, 3091,
    116238, 1292, 1318, 1686, 94475, 91387, 3203, 145732, 60555, 91249, 208142, 2070, 131191,
    142886, 222216, 2140, 154905, 110889, 53398, 313912, 3379, 261064, 2207, 61383, 26194, 175428,
    53012, 174922, 3505, 53047, 182104, 169286, 85665, 146199, 22405, 154966, 27834, 100397,
    121488, 232381, 13093, 116991, 36153, 157983, 212619, 111481, 62207, 2611, 158079, 204836,
    204856, 158297, 34298, 29855, 2668, 155017, 204695, 111580, 3971, 55283, 96532, 40722, 119235,
    279463, 152325, 124488, 37606, 78198, 50874, 4234, 163969, 287191, 5034, 237682, 2865, 97445,
    12473, 139181, 32134, 291525, 249975, 142378, 98052, 219882, 282870, 282882, 64958, 125303,
    5584, 148043, 164316, 316101, 218332, 73521, 66436, 306955, 164620, 133362, 325367, 291072,
    250558, 283299, 310072, 318481, 329134, 80326, 57133, 226747, 7251, 161418, 296585, 161443,
    279180, 315524, 188732, 161571, 286890, 44240, 119502, 126897, 155880, 7717, 302484, 288286,
    301496, 18097, 183121, 306538, 268422, 68894, 229060, 305835, 241807, 99324, 127490, 293794,
    18700, 190686, 270727, 50689, 168582]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [20222, 25462, 74545, 8153, 25773, 58932, 118524, 32306, 192635, 20870, 138136, 115884, 32322,
    75917, 198465, 31878, 70292, 8986, 219278, 224201, 52196, 116001, 31776, 59538, 123760,
    165433, 50028, 116348, 94607, 39682, 9553, 166484, 163184, 171799, 47321, 9674, 27649, 29436,
    52618, 120078, 9852, 155212, 105224, 28405, 118555, 35583, 60099, 9203, 52412, 27406, 35889,
    1621, 35675, 143775, 107571, 4826, 248679, 86206, 237053, 208059, 36857, 231482, 30245,
    116192, 219470, 22567, 41710, 124692, 97239, 218491, 144118, 40670, 208210, 111674, 242247,
    274231, 51028, 104836, 155302, 30551, 142325, 165889, 321494, 248915, 159536, 303915, 267159,
    248980, 274725, 94888, 292804, 187117, 317724, 117781, 303222, 300372, 175121, 213300, 207604]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20106, 32306, 20194, 118524, 102554, 45720, 8423, 115972, 223591, 92357, 51717, 198465, 192635,
    168672, 218111, 115884, 75917, 95829, 96196, 53122, 21192, 197998, 28349, 59538, 116772,
    94607, 1349, 35889, 120078, 33619, 52216, 166484, 247953, 27649, 29436, 102910, 47290, 9690,
    71671, 52604, 116348, 48471, 1174, 151187, 145082, 224201, 33675, 154837, 53357, 199529,
    199847, 87224, 175525, 192763, 21357, 39585, 47321, 52412, 27406, 102362, 85505, 9413, 122297,
    142664, 35675, 143773, 155127, 26191, 265510, 151460, 54491, 40171, 1866, 22567, 184605,
    48868, 112279, 232148, 124692, 188493, 144118, 214493, 146367, 87300, 204901, 142325, 165889,
    139125, 225179, 244623, 42773, 248980, 148725, 251125, 119404, 195521, 317695, 149236, 101320,
    175121, 90657, 213300]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [20222, 25462, 115848, 20194, 8153, 25773, 150, 20870, 58932, 192635, 45720, 109804, 49448, 197,
    479, 22954, 75892, 115884, 115932, 20279, 31776, 138136, 36526, 104420, 8986, 144417, 49936,
    165433, 50028, 116348, 94607, 9852, 166484, 123903, 31878, 116001, 448, 116016, 48403, 9674,
    27649, 47290, 1349, 38899, 33619, 52216, 158287, 119897, 163184, 123760, 35583, 29436, 27406,
    165491, 223837, 39615, 151075, 95272, 116361, 9553, 142664, 143775, 104551, 4794, 3235, 4826,
    248679, 26191, 151460, 40106, 36857, 23117, 231482, 103123, 182142, 184605, 41710, 11462,
    40670, 214493, 232451, 208210, 242247, 104836, 142325, 248915, 24150, 303915, 286229, 226166,
    187117, 293021, 324789, 144273, 16753, 188697, 149238]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20106, 20218, 25462, 25773, 150, 58932, 20194, 32306, 45720, 320, 102554, 483, 115972, 479,
    115932, 138136, 223591, 20279, 95829, 189803, 59538, 8592, 8986, 9360, 198465, 75917, 28349,
    165433, 50028, 94607, 1349, 35889, 27339, 197998, 448, 35583, 116221, 247953, 21676, 102362,
    47290, 1174, 100424, 223837, 1081, 33675, 52216, 49936, 192763, 21357, 27406, 102910, 85505,
    9413, 9427, 142664, 33619, 52562, 143773, 4794, 248679, 26191, 61266, 151460, 61431, 40106,
    266621, 173843, 40171, 37293, 22567, 13166, 30333, 120555, 184605, 87224, 48868, 97239, 11462,
    3898, 40670, 214493, 136260, 72843, 139125, 225179, 248915, 246690, 42773, 207568, 293021,
    251125, 229938, 188697, 122867, 272983, 321976, 115066]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204286, 32, 20106, 64, 20194, 32228, 137, 28327, 32692, 32306, 85100, 51579, 8223, 174, 118939,
    8499, 213922, 59021, 105, 39188, 350, 25529, 8283, 92349, 8423, 20300, 45720, 213, 198465,
    207902, 102554, 20959, 102570, 109839, 197998, 75917, 49936, 298, 448, 245072, 115972, 223591,
    20662, 168672, 277, 79218, 425, 183637, 142180, 189196, 92357, 59538, 218111, 240464, 8592,
    39380, 241821, 77117, 25495, 48371, 108778, 39465, 196973, 120078, 70223, 1449, 228189,
    154363, 110195, 60207, 48603, 135327, 965, 142664, 33619, 21192, 28349, 95829, 76107, 94607,
    84905, 21357, 1517, 1381, 1174, 110308, 82449, 28752, 52296, 145598, 224201, 102616, 33675,
    36562, 33280, 247953, 102910, 1276, 1523, 96196, 1155, 1056, 39541, 1481, 35889, 26084, 39795,
    1605, 157612, 145303, 9580, 33681, 52216, 992, 95263, 39585, 21660, 116772, 47415, 31916,
    110059, 33233, 71682, 116789, 1349, 20835, 21273, 218184, 104482, 9413, 143773, 60612, 216890,
    71345, 22567, 104721, 219642, 87224, 48876, 169094, 152351, 119935, 2865, 151050, 9520,
    102362, 9067, 1292, 52604, 85524, 47428, 48471, 203358, 20987, 198810, 52763, 211209, 151075,
    1686, 1599, 4794, 222200, 2045, 131300, 124248, 131191, 191217, 279498, 131204, 116385,
    130407, 131230, 265510, 286551, 2166, 85833, 63070, 266621, 173851, 151510, 129163, 40171,
    157819, 182104, 1866, 190599, 219553, 248293, 268331, 172335, 152208, 23251, 299148, 36153,
    142287, 169585, 277946, 86907, 199847, 48927, 3692, 165861, 278044, 124692, 97239, 3827,
    237646, 72772, 33850, 41379, 193338, 3898, 54023, 51360, 146367, 48170, 37606, 50874, 184098,
    71201, 168839, 116321, 27673, 47290, 85505, 52713, 94475, 84884, 248340, 155127, 145732,
    60555, 198973, 151926, 2070, 281598, 85774, 53357, 26510, 61012, 40470, 53398, 313912, 2191,
    41221, 288987, 2250, 240980, 2277, 172275, 2323, 2341, 94535, 54491, 3535, 229534, 185127,
    151567, 212564, 22405, 154966, 48823, 136765, 151573, 191236, 191201, 10764, 11884, 112111,
    218229, 172409, 55850, 29688, 100805, 97046, 219045, 116998, 276733, 189246, 212619, 266656,
    185880, 214434, 184605, 111500, 34185, 112279, 48897, 208512, 54916, 158079, 204856, 158296,
    240829, 13250, 119228, 34298, 91656, 105123, 63809, 230510, 263459, 86981, 63832, 103340,
    241957, 175332, 80916, 3971, 55283, 80954, 214493, 194081, 30504, 189953, 96532, 40722, 87300,
    175525, 4196, 142924, 199112, 147142, 4234, 63383, 229614, 237547, 111684, 117341, 12473,
    240582, 261710, 164142, 225179, 249971, 263843, 143890, 327196, 64958, 5475, 5584, 218332,
    225944, 42773, 66436, 295631, 274678, 236888, 66498, 42883, 226223, 298749, 133370, 193629,
    209484, 325795, 298209, 207568, 133636, 270013, 16534, 307689, 251125, 130834, 195521, 327907,
    279180, 313600, 182909, 57418, 317695, 89620, 282169, 44240, 220822, 222831, 230004, 329275,
    197403, 220936, 17973, 18097, 103880, 68894, 247480, 31475, 229056, 241807, 99324, 293794,
    162434, 299572, 69140, 134945]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [79155, 47089, 51590, 27254, 36323, 150, 59027, 51616, 183662, 118524, 51717, 51887, 95710,
    51613, 109882, 59121, 142170, 101686, 115884, 8697, 29436, 115869, 20642, 288317, 192763,
    53122, 296839, 39834, 110105, 100213, 1055, 9690, 116350, 9131, 141226, 116168, 154380,
    154837, 288996, 154886, 261074, 110805, 54638, 62082, 41362, 91643, 78198, 81115, 52412,
    39892, 52523, 1673, 91496, 96063, 230396, 768, 82990, 110025, 151343, 157683, 155103, 216272,
    91249, 204455, 77227, 110738, 213668, 55777, 100397, 199529, 13166, 182133, 111481, 169355,
    62207, 232148, 37568, 204901, 97445, 236612, 152449, 142325, 41971, 309303, 244623, 310171,
    282882, 6093, 319113, 323844, 148725, 318481, 286865, 57133, 95064, 286890, 273969, 101320,
    18700]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35111, 203127, 47089, 150, 59027, 51616, 38708, 154035, 51590, 320, 48324, 95710, 211182,
    49508, 109803, 48366, 150853, 230849, 118524, 192661, 82750, 115900, 171798, 21690, 283446,
    189803, 29438, 217131, 235874, 38794, 100213, 192763, 163313, 9690, 93360, 39892, 52848,
    53122, 91496, 82990, 216272, 288996, 52412, 145374, 27552, 39566, 223837, 107490, 96063,
    230396, 168034, 35675, 116168, 95931, 151343, 249779, 151353, 2005, 10860, 136225, 194409,
    261078, 122395, 27802, 222711, 48771, 48632, 129855, 54638, 163573, 85005, 13166, 182133,
    97158, 105078, 261538, 41362, 232148, 121748, 37568, 40827, 204901, 2890, 40918, 41971,
    310171, 152758, 84148, 290370, 222763, 251980, 310289, 327736, 148725, 95018, 95064, 286890,
    173290, 227371, 297657, 101320, 298450]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [79155, 27254, 36323, 150, 8250, 154534, 320, 183662, 198542, 20514, 51887, 49508, 51613,
    230849, 20279, 217469, 35583, 192661, 483, 189803, 8697, 204555, 101686, 32258, 115869,
    118602, 20642, 59121, 156687, 288317, 110105, 230817, 1055, 1434, 39892, 100424, 9131, 141226,
    1081, 216272, 30039, 86182, 62082, 62207, 72843, 2890, 81115, 447, 1110, 85328, 50908, 116350,
    35945, 223837, 52523, 118174, 1673, 96063, 768, 21036, 157683, 151881, 91249, 222734, 248679,
    194409, 53336, 77227, 137831, 213668, 110805, 100397, 199529, 13166, 111481, 169355, 91643,
    3914, 2774, 136260, 237682, 97445, 236612, 142356, 32134, 244623, 64685, 282870, 282882,
    251980, 192024, 236318, 293021, 188934, 329134, 286865, 80326, 7567, 307987, 286890, 119502,
    305761, 301496, 18700, 202661, 221261]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [79155, 35111, 203127, 47089, 27254, 36323, 150, 51616, 154035, 51590, 154534, 320, 48324,
    95710, 49508, 109803, 35213, 230849, 51887, 192661, 217469, 115900, 101686, 283446, 115869,
    189803, 288317, 235874, 447, 8697, 171798, 1055, 116168, 216272, 30039, 54638, 62082, 52412,
    60370, 145374, 1434, 116350, 39566, 35945, 223837, 107490, 52523, 96063, 230396, 768, 82990,
    21036, 95931, 154380, 151343, 157683, 91249, 204469, 194409, 261074, 122395, 2304, 129855,
    213668, 11811, 199529, 13166, 182133, 111481, 124663, 97158, 105078, 62207, 261538, 91643,
    11462, 3914, 87023, 2774, 37568, 136260, 2890, 97445, 236612, 152449, 199947, 41971, 244623,
    310171, 282882, 84148, 147919, 251980, 192024, 312285, 293021, 286865, 95064, 7567, 286890,
    161952, 297657, 298450]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,3,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,1,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,3,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-1,-2) (1,1,0) R11.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 29 dirs17 dirs29 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo3.R11.NegZ
