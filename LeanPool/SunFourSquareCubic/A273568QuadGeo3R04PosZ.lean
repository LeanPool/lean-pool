/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R04.PosZ
/-- Packed bitset 0 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask0 : Nat := sunMask% [
  "f777fff555577f7ff75d5f57f5555dg12/dddfddddfddddf7555ffffffdfdddd555d5fffffff55555f5f55",
  "5555555fffffff77ff7776ffc74ffff446ff466eff4f46ff64ffffffdfffdddffffdcfff74ffff7feeffcd",
  "56ff44ffffffceffcf5fff554eff4fffffff66766774464f5f5ff5445f47ffffff4445f5fffffffecfcfcc",
  "dfcdcf64456f6fffcfcccd54fc45ffffff44544f5f5555666f6fffffff667ff676666f6e6ff6eefffe6666",
  "6e666666ffffffeeefeeeeeeefef66666f6f6eeefeef7666e6ffffff76766f7f777766766g13/745466fc7",
  "ff4f45f666ff46c445474ffffffdddffdcfddecef76646f7f6ecefeef565464ffffff4c546fffffff64546",
  "fffffffe677f6feccced75ff5c65f46e66f4cc64464g12/cecccdef6444efefeececcccd64444ffffffc6f",
  "4cfdf55d5c644ffffffffe67666754646644ff4445f46f4c65eg12/cccfccccfecccf66446f6f6ecedeg14",
  "/54574fff57554f464ffffffff7ff7f7ff55fddfffd55ff5f75fd5d75f57fffffffddffddffffffdffddd7",
  "g11/ddfddfffffff55f55f5ff5dd55f5fffffffff77ff6f44756c44ff4f45f56e6455cc46d75ffffffccff",
  "dcdccdffcf6554ff6f7fcfcfdcf445dg13/df55d5g12/6e76667c44474f6ff44c5f4e6e666e4ec466fffff",
  "fcccfcceeeeeecf64446fffeececccc5cc4d4ffffff4c544f7f55d56c4f4fffffff6ff66g13/4fdf4f7ff4",
  "4fcfceefffffffffdfcfffcccfcff44fffffffffcccf5fc54fffffff4ff44f5fdf5g13/efffeffedfcfcfd",
  "ffdcedfcfeedccdcedfedffffffcedfddcfddcdcfffcdefffeffedffddfddddg12/dfffddcefccfffffff6",
  "ff6feffffffff4fff4f5f666f6f6ecfccecffffffcfcfeccfcceccfff6cffef6ecfccee5f4f64ffffffff7",
  "57f5f55754f466g15/eeeeefeffeefffeeefeeefefefeeffffffefffefefeefeefeeeeefffeeeffefeffef",
  "eeffffffeffeefffffffefeeg116/777f77f55d57dddffd555f57ffffff755ff5ffffffddffddffffffdf7",
  "d55ffffffdfddddg12/555d5f5ffd5555dd5fffffff677676f55557454ff6445f5f75555f6f6677ffffffc",
  "ccfdeccfcfecf64576fff7ececcde5cff76ffffff4fd55ffffffff4445fffffff66f66f74f46f44ffff64f",
  "f4f64f44f75f5ffffffffddffdfcffccfcff46f7fff7fcefccfdcfccfffffff44f54f7ff77f44f44g14/quadGeo3R04PosZ_c6",
  "ff6555ff7ccdffeeceefe444ef7ffffffefeffeeeeffecfeff66f6ffeg18/455fff7f7ff7446g15/775cef",
  "454fff445fcf7f4ccf4c4ceg11/efcfcfdfdf7ccf6f6fefceccff544cdfffffff545ccf5f5ddf44dfcffff",
  "fff7e7776fc44465c4fff5c5f567c444c5c4464ffffffdccfefdcccfcdf6fc5g12/5e4444ffffff5d546ff",
  "fffff5f444g115/7676ff74f44f44fff5445f4764444d444fe5ffffffcccfcdffffffdf64f5ef6f6fcfccc",
  "d54f44ffffffff4d44f5fdf5544444ffffffffefeee744447f44ff4f45f4674444c5c6664ffffffdccfecd",
  "edcccff74447f6f6ffeccccd4444cffffff76766f5f555554444g21/effeeeffeeffffffeeeeeeffffffef",
  "efefeeeefeefeeeeffffffeeeeeeffefeeffffffeefeefffffffeeeeefffffff777f77fffffff46ff4645f",
  "46f4444c444464ffffffdddffdccccccef64446f6f7edfdddd554444ffffff66fe6f5fff5544444g14/4cf",
  "f6e44ff4ee5ff6ffffffefcffcfffffffccffeeccffcef6ff6ef6ffeefcffcf44ff4ffffffe47fffff7ff7",
  "g12/667f6e755fdf446ffcf45f4ff44f4c666f6effffffcfcfcdcccfecef6f6f6f6f6efecfcc555f5dffff",
  "ff445fffffffff464f4g115/667666744466446fff555f7764446c4c5467ffffffcccfecccececffffff6f",
  "6f6ececcec5f446fffffffccdcff5f557544cc6fffffff"]

/-- Packed bitset 1 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask1 : Nat := sunMask% [
  "7777ff755557777ff7555f5775555dg12/dddfdddddddddf7555ffffffdfdddd55555fffffff55555f5f55",
  "5555555fffffff77ff7776ff474ffff446ff4666ff4f46ff64ffffffdfffdddffffdcfff747fff7fceffcd",
  "56ff44ffffffceffcf5fff5546ff4fffffff66766774464f5f5ff5445f47ffffff4445f5fffffffccfcfcc",
  "dfcdcf64456f6fffcfcccd54f445ffffff44544f5f5555666f6fffffff667ff676666f666ff6eefffe6666",
  "6e666666ffffffeeefeeeeeeefef66666f6f6eeefeef766666ffffff76766f7f777766766g13/745466f45",
  "ff4f45f666ff46c445474ffffffdddffdcfddeccf76646f7f6ecefeef545464ffffff44546fffffff44546",
  "fffffffe677f6feccced75ff5c65f46e64f4cc64464g12/cecccdcf6444efefeececcccd64444ffffffc6f",
  "44fdf5555c644ffffffff667666754646444ff4445f46f4465eg12/cccfccccfecccf66446f6f6ecedeg14",
  "/54574fff57554f464ffffffff7f77f7ff55fddfffd55ff5f75f55d55f57fffffffddffddffffffdffddd7",
  "fff7fffffffddfddfffffff55f55f5ff55d55f5fffffffff77f76f44756c44ff4f45f56e4455cc44575fff",
  "fffccffdcdccdffcf6554ff6f7fcfcfdcf4455g13/df5555g12/6e76667c44474f4ff44c5f466e666e4c44",
  "66ffffffcccfcceeeeeecf64446f7f6ececccc5c4454ffffff4c544f5f55554c4f4fffffff6ff66g13/4fd",
  "f4f7ff44fcfceefffffffffdfcfffcccfcff44fffffffffcccf5fc54fffffff4fd44f5fdf5g13/efffeffe",
  "dfcfcfdffdcedfcfeedccdcedfedffffffcedfddcfddcdcfffcdefffeffedffddfddddg12/dfffddcefccf",
  "ffffff6f76f6ffffffff4fff4f5f666f6f6ecfccecffffffcfcfeccfcceccfff64ff6f6ecfccee5f4f64ff",
  "ffffff557f5f55754f466g15/eeeeefeffeefffeeefeeefefefeeffffffefffefefeefeefeeeeefffeeeff",
  "efeffefeeffffffeffeefffffffefeeg116/777f77755d57dddffd555f57ffffff555ff5ffffffdddfddff",
  "ffffdf7d55ffffffdfddddg12/555d5f5ffd55555d5fffffff677676f55557454ff6445f5f75555f6f6677",
  "ffffffcccfdeccfcfecf64576fff7ececcde54ff76ffffff4f555ffffffff4445fffffff66f66f74f46f44",
  "ffff44ff4f64f44f55f5ffffffffddffdfcffccfcff46f7fff7fcefccfdcfccfffffff44f54f7ff77f44f4",
  "4g14/44ff6555ff7ccdffeeccefe444ef7ffffffefeffeeeeffecf6ff66f6ffeg18/455fff7f7ff7446g15",
  "/755cef454fff445fcf7f4ccf444ceg11/efcfcfdfdf7ccf6f6fefceccff544cdfffffff545ccf5f5ddf44",
  "5fcfffffff7e7776fc44465c4fff5c5f567c444c5c4464ffffffdccfefdcccfcdf6f45g12/5c4444ffffff",
  "5d546fffffff5f444g115/7676ff74f44744fff5445f4764444d444f65ffffffcccfcdffffffdf64f56f6f",
  "6fcfcccd54f44ffffffff4544f5f5f5544444ffffffffefeee744447f44ff4f45f4674444c544664ffffff",
  "dccfecdcdcccdf74447f6f6fdecccc544444ffffff76766f5f555554444g21/effeeeffeeffffffeeeeeef",
  "fffffefefefeeeefeefeeeeffffffeeeeeeffefeeffffffeefeefffffffeeeeefffffff777777fffffff44",
  "ff4445f46f4444c444464ffffffdddffdcccccccf64446f6f7edfdddd554444ffffff66f66f5fff5544444",
  "g14/44ff6e44ff4e45ff6ffffffef4ff4fffffffccffeeccffcef6ff6ef6ffeefcffcf44ff4ffffffe47ff",
  "fff7ff7g12/667f6e755f5f444ffcf45f4ff44f4c666f6effffffcfcfcdcccfecef6f6f6f6f6efecfcc555",
  "f5dffffff445fffffffff444f4g115/667666744466444fff555f7764446c445467ffffffcccfecccccecf",
  "fffff6f6f6ececcec5f446fffffffccdcff5f557544446fffffff"]

/-- Packed bitset 2 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask2 : Nat := sunMask% [
  "g20/dff7ffdffdg29/dg27/7fffff7fdffdg135/4g13/c5f7g14/dfffffeff76fefffcfedg14/6ff5ffffd",
  "dffffefffffffff6ffff7g12/effffe7ffffffff7f7g14/effffff7f6g39/7g31/6fffdfdffddf7g23/67f",
  "ffffdg10/7ffffff7g13/ddg11/7g16/dff7fffffffffdfdg33/dfdg15/dg10/ddg134/dg68/7fffffffdf",
  "ff5g35/5g22/ddfffff5ffffffffdffffffff7g14/dff5g14/eg17/cfdffeffffffffefffffffffeffffef",
  "feffeffedfcffffffcfeffcg15/dffffddfdffdfffffffff6ff7g16/dffffff5g22/cffffff5g10/edg14/",
  "6ff5ff5g17/eg17/cfdfffefddfdffdffdg12/effdfdfffffdeg35/dffdffffffffeg22/66ffffeg17/eff",
  "fffdfffffcg11/efffff7g48/efffffffeg15/efffffffefffffeg17/eg23/eg135/5fdg36/dg11/dg20/5",
  "ffdg34/dfffffddg20/effdfffffdffffffffeg17/effdg146/cffffeeffffefffff7g11/eg12/eg34/7dg",
  "38/dfffffdg14/efeffffffdffffffffcffdffffeg21/dg29/dffffffff5fffff5g17/dg35/5g131/7g16/",
  "dfffffc5g29/5ffffefffffedg28/e5g31/efffffefff7f7g11/efffffefff7f6g39/7g26/effffeg18/eg",
  "83/efdff6ffd5fcffdff5g21/5f56g14/7f7ffffff6fffff7ffff7g30/eg47/eg17/eg107/7g239/"]

/-- Packed bitset 3 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask3 : Nat := sunMask% [
  "g20/dff7ffdg32/dg35/dg152/eg26/7g38/eg14/7g18/7g25/effffffff7g71/7ffffffffdg26/67fffff",
  "dg10/7g20/dg29/dff7g74/dg212/dfff5g58/dg15/dg23/dg35/dfdg29/effefffdfcffffffdg25/ddfdg",
  "15/7g16/dffffff5g22/cffffff5g11/dg20/5g35/dg112/7fffffeg17/efffffdfffffcg17/7g56/eg15/",
  "eg31/eg23/eg135/5fdg36/dg11/dg20/5g37/dfffffdg24/dfffffdg176/dg10/eg17/eg47/7dg38/dfff",
  "ffdg14/efeffffffdffffffffdffdffffeg21/dg29/dffffffff5g23/dg422/eg92/5g29/5ff6g14/7ffff",
  "ffffeg107/eg347/"]

/-- Packed bitset 4 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask4 : Nat := sunMask% [
  "g20/dff7ffdg207/5g16/7g23/7ffffffdg65/7ffffffff7f7g14/effffff7f6g39/7g139/7g11/dg35/dg",
  "243/5g58/dg15/dg23/dg35/dfdg11/eg17/effeffeffeffffffcfeg23/dfffffdg12/7g23/7g22/efffff",
  "f7g10/edg20/5g35/dg16/dg222/eg191/5fdg69/5g37/dfffffdg24/dg14/eg167/dfffffeffffeg17/eg",
  "47/7dg44/dg32/effdg26/dg29/dg32/dg301/efff7f7g17/efff7f6g39/7g143/7g29/7g17/7g14/7g83/",
  "eg365/"]

/-- Packed bitset 5 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask5 : Nat := sunMask% [
  "g23/7ffdffdg29/dg35/dffdg149/e5g16/dffffffff7ffeffffffdg17/5g10/eg14/7g18/7g25/effffff",
  "ff7g71/7ffffffffdg26/67g16/7ffffff7g13/dg12/7g19/7fffffffffdg53/dg10/ddg211/dg39/5g22/",
  "ddfffff5ffffffffdffffffff7g14/dffdg56/effffefffffffffdfcffffffdffffdg15/dffffddfdg15/7",
  "g23/5g22/cffffff5g11/dg20/dg41/efddfdffdg15/effdfdg42/dffdg31/7g29/dfffffdg17/7g72/eg1",
  "91/7g38/dg11/dg20/5g43/dg24/dfffffdg29/dg175/eg47/7dg38/dfffffdg14/efeg15/dffdg26/dg38",
  "/dg23/dg35/5g131/7g22/c5g29/5ffffeffffffdg28/e7g41/7g25/7g39/7g50/eg91/d5g29/5ffeg14/7",
  "g116/eg347/"]

/-- Packed bitset 6 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask6 : Nat := sunMask% [
  "g20/dff7ffdg60/7fffffffdg138/5g40/7g53/7g17/e7ffffffff7g16/effffff7f7g39/7g136/dff7g74",
  "/dg135/dg68/7fffffffdfff5g58/dg15/dg23/dg35/dfdg21/effffeg11/effffffdg25/dffdg39/5g22/",
  "cffffff5g11/dg17/5ffdg35/dfdfffffddfdffdg63/dffdg158/eg191/5fdg36/dg32/5ffdg34/dfffffd",
  "dg23/dfffffdg29/dg146/dffffeeg22/eg47/7dg38/dfffffdg23/dg11/dg26/dg358/efffffefff7g19/",
  "efffff7g39/7g31/eg18/eg85/dff6ffd5fcg27/5g17/7f7g462/"]

/-- Packed bitset 7 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask7 : Nat := sunMask% [
  "g20/df57ffdffdg16/dffffdddg15/dddg15/7fffff7fdfff77g133/5fff5fffffffcffff5g12/dfffdfef",
  "ff77g10/ddffff77g17/dffff7g30/eefe7fefff777ffffffeffffeffefffeff7f6g39/77g138/eeffffdc",
  "ffffcg12/cfefddg12/dffffdg18/dffffddg14/7f7g12/dfdff7ffc7feg23/cefe7f6ffffffcg19/d7fff",
  "ff7f5dfc7g41/7g53/5fffffffddff5g28/df7fffffffdg17/dfdfffffff7fffffffdg23/dg20/7f7g12/d",
  "fdfde6ff7fecff57fffffffcfffdeefeffeefe776ffffffcfeddg15/dd5f7fdff7ffcf5g25/dfff5ffff7g",
  "18/dfffcfdffff77fffffffffeddg16/55f5g35/dfdfdfffdffdeffffdffffffcfffddffffffeg35/dffff",
  "ddffddg145/effffeffffffefffffeffffefffffeg11/eg162/5fdf5g35/7g11/dg19/5fffffffff7g25/d",
  "fdfdg19/cfffdfdffdffefefffffffffefeg17/ddg11/dg30/dg19/dfffdfefffdfeg33/dg11/dg25/dfff",
  "feefffffcg11/effffeeffffeeg40/7dg33/dfffffffcffdg32/effdg18/dfffffffdfffdg25/dfdfdfffc",
  "fffdffdg16/cdffffeg29/dg11/eg245/dfdefff7fcfff7f4g11/cffdddcfff776ffffffffeddcfff77g15",
  "/dffdffd5g31/eg18/eg23/efeffeg54/7fff56fff7fccff5f4g15/dfdfff77g29/7f5ffff7g42/eg19/dg",
  "381/"]

/-- Packed bitset 8 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask8 : Nat := sunMask% [
  "g20/dff7ffdg24/dfdg15/dfdg166/dg12/5g16/dfffff77g10/dg29/7g40/777g14/effffff7f6g39/77g",
  "144/dfffffdg16/dg18/dg24/dg31/dff7ffdg26/cffeff6ffffffcg28/7dfcg108/5g66/7fffffffdg23/",
  "dg37/dfdg11/7fffffffcffffeffeffeffeffeffffffcfefdg17/7f7fdfffffcfdg34/7g22/cfdffff7g10",
  "/eddg17/7f5g275/eg10/efffffeg11/eg164/dfdg47/dg19/dfffffffff7g58/dffffefffffffffefeg61",
  "/dg29/dg47/dg31/eg17/eg52/7dg44/dg32/effdg26/dfffdg27/dfffffdffffffdg17/dg292/dfdfffff",
  "fcfff7f5g11/dffdffcfff776ffffffffeffeffff7g21/d5g138/dffff7g29/7g32/5g449/"]

/-- Packed bitset 9 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask9 : Nat := sunMask% [
  "g23/7ffdffdg41/dg23/dg155/7g41/7g17/dg45/7f7g63/7g139/eefffffdffffdg12/eg17/dffffdg24/",
  "dg16/7g17/7ffdg26/cg12/cg19/dffffffff5ffcg42/7g61/ddff5g74/dg23/dg47/dg11/cg23/cg23/7g",
  "67/cg17/eg21/5g286/eg252/dg59/effffffffdg16/eg17/dg63/dg88/eefffffdg11/eg52/7dg41/dffd",
  "g32/eg29/dg37/cg23/ddg34/dg11/eg252/7fdfff7f7g14/ddfdg14/effdg23/dffddg31/eg44/eg72/dg",
  "56/dg449/"]

/-- Packed bitset 10 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask10 : Nat := sunMask% [
  "g20/dff7ffdffdg57/7fffff7fdg138/5g16/7g23/7g35/dg35/efffffffff7f7g14/effffff7f7g39/7g2",
  "42/dfdff7ffc7g29/7f7ffffffcg20/7fffff7f5dfcg42/7g53/7fffffffdfff5g58/dg15/dg23/dg35/df",
  "dg21/cg13/efffffffffefeg21/7fdfffffdg36/7g22/cffffff7g10/edg17/5ff5g35/dg10/dfffffdg11",
  "/dg51/dg158/eg10/efffffeg11/eg162/5fdg69/5g35/dfdg30/dffffeg11/eg18/dg146/dffffeeg17/e",
  "g52/7dg44/dg32/effdg26/dg355/dffefffffcfff7f7g11/dffdffcfff7f7ffffffffeffeg23/dffd5g31",
  "/eg18/eg88/6fff7fcfff5f7g21/7g32/7ffff7g444/"]

/-- Packed bitset 11 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask11 : Nat := sunMask% [
  "g23/7ffdffdg21/dfdg15/dfdg15/7fffff7fdg138/5g16/7g18/effff7g11/dg23/dg39/7fffff7f7g23/",
  "7g39/7g242/dffff7ffcffeg23/cfffff7ffffffcg19/dffffffff5ffeg42/7g53/7fffffffdfff7g56/df",
  "dg15/dg23/dg35/dfffff6g17/cfffffefffffeg11/eg23/7g35/dg31/cg17/edg17/dff5g35/dfffffffd",
  "ffdfffffdg11/dffffffeg35/dffffdg162/eg10/efffffeg11/eg162/5g71/dg65/dffdffefeg11/eg17/",
  "ddg62/dfffffeg77/dffffeefffffdg11/efffffeffffeeg40/7g45/dg32/effdg56/dfffffffcfffdffdg",
  "16/ddffffeg29/dg11/eg248/efff7fcfff7f7g14/ddfcfff7f6ffffffffedfcg20/dffdfff7g31/eg18/e",
  "g23/efeg72/dg17/dfdg36/dg67/dg381/"]

/-- Packed bitset 12 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask12 : Nat := sunMask% [
  "fff7g14/5fdff7ffd7g26/dffffdg24/7ff7ff7ff7fddfdfffffffff7g17/7ffffeg53/eg12/7fffffeg29",
  "/5ffff7ffffffffe5f7ffffffffefffffdfffdff4f7efefffdfddfffffeffffffffcff4ffdfffffeg34/e7",
  "f7fffff7ff7ffffffefeffeffffffeffff7ff7g14/7g18/eg34/6fff4fffffcfdg11/dg11/4ffffffdffff",
  "ffff6f6ffffff5ff6g11/cg28/5ff7ff7ffffffdfdg15/dfdg21/7g11/dfffff5ffffdfffffffffeg22/ef",
  "fc6g14/efeg15/ef7fffdfdg15/dff7ffff57ffcfcg27/7g14/7g13/dffffffdffffdg24/5ffffffff5fdg",
  "32/7fffef55ffff7g17/ddg10/7fffdfdffffff7g14/dff5g14/effeg14/dfdffeefeefffffeffffffffef",
  "fffeffffffeffcfcffffffdfdffdfffefeffffffcffcffffddfdg12/6ff6g16/dfff7ff4g26/cff4g10/dg",
  "15/effeffdfdg35/dfffefdcffffdffdg11/dffddfdg14/dffdg24/dffdffffffff7g22/77g22/dfffffdf",
  "ffffdffffffdg10/7g53/eg18/eg11/effffeg17/eg18/eg137/5f5g33/dffdf5ffffffdfddfdg18/5ffdg",
  "14/effeg14/df5fffff5dg16/effffffdffcffcffeg23/dffdg146/dffffeeg10/7ffffffeffffeffffffc",
  "fffffeg23/dg10/7cg29/5fffff7ffcfffffcg20/dffcffefffffdffdg17/dff5fffffdg16/7g12/dffff7",
  "fffffffff5f7g15/dffdffff7g24/dff4ffffffffdffcg116/7ff7g14/5f5fffff44ffff7fffffffffefef",
  "ffffffffdff4ffefefffdfddfffff7g11/4ff7fffffcfcdg40/66f7g21/ef7ff6g35/eeg31/effffffffee",
  "ffffffffefefffffffffeffeg26/effeffffffffeffeg28/5ff6ff54fffff4f7g14/ddfdeff4f4efffffdf",
  "ddfdfff6f6ffffff6g70/effffffeffff6eg16/7ffffffeg43/7fffffefffff6g11/efffffffffefffffef",
  "6g35/eg225/"]

/-- Packed bitset 13 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask13 : Nat := sunMask% [
  "g23/7ffdg32/dg24/7ff7ff7ffffddfdfffffffff7g17/7g121/e5g16/dg18/dg80/eg16/7g71/7fffcfff",
  "ffdg25/7g17/7ffffff7ffeg43/7fffffffffdg41/7g11/dfffffdffffdg35/ceg38/dfdg23/dfffdfcg10",
  "2/dfdg38/d5g22/ddg14/dfdffffff7g14/dg125/6ff6g23/4g29/4g10/dg21/dg41/efdcffffdg17/ddfd",
  "g14/dffdg36/7g22/77g28/dfffffdg17/7g72/eg191/7g38/dg11/dg20/5g68/dfffffcg29/dg152/eg71",
  "/dg38/cfffffdg32/dffdg26/dg44/5g17/dg35/4ffffffffdffcg119/7g22/c6g29/6ffffefffffdg29/c",
  "g159/eg56/eg31/7ffd4g22/ddfdfff4f5g15/7f7g114/eg347/"]

/-- Packed bitset 14 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask14 : Nat := sunMask% [
  "g18/5ffff7g60/7ff7ff7ff7fdg12/7g17/7ffffeg66/7g35/5g14/7g23/dffeffffffffdg14/eff5ffdff",
  "fffeg34/e7g10/7ffffffeffffeg11/7g71/6fffffffffdg25/6ffffffdg10/7ffffff7g14/dg139/effc7",
  "g14/eg17/efffffdfdg18/7ffffd7ffcfcg42/7g59/5fdg38/dg23/dg15/dg23/dg17/eg17/dfdfffeg17/",
  "eg41/efffffffdg15/6ff7g16/dffffff5g29/5g10/dg15/efffffdg37/dfffefddffffdffdg63/dg158/e",
  "g53/eg137/5fdg36/dg32/5ffdg32/dfdfffffddg23/dfffffdg29/dg146/dffffeeg10/7g11/eg12/eg34",
  "/7cg29/dffffffffdfffffdg23/dffeffffffffdg26/dg367/e7f7g23/7ffeg35/eg32/eg18/eg85/dff6f",
  "fd5fffffdf7g14/ddfdfff5f7g15/7ffffffff6g83/eg371/"]

/-- Packed bitset 15 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask15 : Nat := sunMask% [
  "g23/7g35/dg24/7fffff7ffffddg11/7g17/7g77/eg29/7g31/dffffff4ffffffffdffdg20/dfffffeg53/",
  "eg16/7g17/7g57/cg56/dg98/7g11/dfffff5ffffdg35/eeg38/dg17/dg11/cfeg102/5fdg32/7fffff55g",
  "22/dg11/7fffdfdg21/dff7g122/6ff6g20/7ff5g29/5g10/dg21/dfdg39/efdeffffdg17/dffdg54/7g22",
  "/77g28/dfffffdffffffdg10/7g126/eg137/7f7g38/5ffffffdfddg38/eg19/7fffff7g30/dg26/dffdg1",
  "52/eg17/eg41/dg11/dg38/dg38/dffdg17/dg25/7g78/dff6ffffffffdffcg134/7f7fffff4cffff7ffff",
  "fffffefeg12/4ffffefffdfddg17/4ffffffffcfcdg148/eeffffffffeg14/eg38/effeg28/7ff7ff54g22",
  "/dffdfff4f5ffffffdfddfdg120/eg347/"]

/-- Packed bitset 16 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask16 : Nat := sunMask% [
  "g18/5ffff7g60/7fffff7ffffdg12/7g125/5g14/7g23/5g11/dg20/dfffffeg35/7g10/7ffffffeg34/7g",
  "53/7fff6fffffcfdg11/dg27/7f7ffffff5ff6g11/dg142/e6g14/efeg21/dg17/dff7fffff7ffcfeg42/7",
  "g13/dg45/5fdg32/7fffff5g23/dg15/dg23/dg125/6ff6g16/dfff7ff5g29/5g10/dg15/effeffdfdg35/",
  "dfffefdcfffffffdg11/dffddfdg204/eg53/eg139/5g47/dg39/effeg14/dfdg30/dfffffdg26/dffdg14",
  "6/dfffffeg10/7g59/7cg29/5fffff7ffcfffffcg35/dg17/dff7fffffdg227/7ff7g14/5f5fffff44g14/",
  "efeg12/5ffffffffdfddfffff7g11/6ffffffffcfcdg158/eg41/effeg40/5ff7ffd4g22/ddfdfff7fffff",
  "fffdfddfdfff7ffffffffeg100/7g354/"]

/-- Packed bitset 17 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask17 : Nat := sunMask% [
  "f7f7fff7g10/5dfff7f5f5fdg12/ddffffddfdfdfff7f7ffffffdffdfd5dfdffffffff77f7ff5ff5fdf7g1",
  "0/7ffff77eg10/7efff6feg28/effff6ffffffeg23/7ffff76g17/76g10/56g10/7ff7fffffffffeffffce",
  "fffffff7g11/dffdefdffffffff66f5ffdfffff67g17/eeg10/efffe6f67fe7ff7f7ffffffeeeffeeeefff",
  "ff77f7g12/7ff7f7ffffff76f7ff7f77f7e777g14/76g11/5fff6eff7fedffdfdffffffdffffdfffdfceff",
  "7f6ffffffceffffdff5f5ffffff4ff5g11/7g116/e6g16/dcfff6f5c7feg12/cfcffeffffffff77f7fffff",
  "fcedg15/dff7fffff7f5ef6g27/55ffff75fdfd7ff5fffffffffdfffdg24/ddfdffffffff55f7fffff5fdg",
  "13/7fff6ff7g10/45fffef5ffcdffff5g12/dddfffef7ffeffffffcfeffcg18/df5ff5g12/6effff7f7fff",
  "ffffff5e5fff6effff7g11/ccg10/ef6g10/eefff5dg10/cdffff7f5g15/7ff7g14/7ffffffff5ffdg19/c",
  "ffffff7g10/cdffdffdffffffff5ff5ffdg35/dfdfffefddfdfffffdffffffffdffdffffffeg20/dg14/df",
  "fffdg143/eeg17/efffffefffffeffffeg11/eg24/eg137/5d5fffffffff7g25/7fffffffffdfdg15/ddfd",
  "ff5ffdff7g11/eg17/dfdg27/cffdffefeg11/efffdg11/cffdg135/eg10/dcfffeedfffedffff7ffffffe",
  "ffffeeefffeeg30/5fffffffff7e7g28/56ffff7ffdff7ffdg32/eefdff5cfdffffffff54fdfffffdff67g",
  "226/76f7ff76g10/565ff76445ff5ffff5ffffffcccffdffffffff67f7ffffffcfcffd7ff5fffffffffcfd",
  "ff5ffff56767fffffffffefffef66g10/65ff6f6fffcfff7f7fffffffedffcfeddfcff7ff7ffffffffcdfc",
  "fefffdg14/57f5ff67g27/efffeg18/efeffffefffeg12/eeeffeg12/eeg41/45ff6f445fc5ff5f7g12/dd",
  "ddfdefe7f6ffffffdfddfdfdf5f5ffffff66ffff7ffff7g19/7eg10/efff6g19/ccffeeccffffffff7ffff",
  "ffefdffefdg11/6fffffffff7g228/67fff677g10/57fff7ffffff5ffff7ffffffcdfffccdg16/dffffdg1",
  "2/cfffff5ffffd67g10/"]

/-- Packed bitset 18 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask18 : Nat := sunMask% [
  "g18/5ffff7fff7fdg12/dg44/7ff5ff5fdg138/5g29/dg20/dg17/dffdfffff6g34/e7ff7fffff7f7fffff",
  "feffffefffffffff7f7g36/eff7g250/c7feg36/cfdg18/7fffff7ffefeg27/dg10/dfff7g13/dg39/7fff",
  "ff5fdg38/dg21/dfdg15/dg23/dg35/dfdfffeg17/cg11/efeg11/eg23/dg42/7g22/dffffff7g10/dg18/",
  "5ffdg35/dfdfffffdffdfffffdg11/dffffffeg184/eg18/eg16/eg11/eg24/eg137/5fdg69/5ffdff7g29",
  "/dfdg27/dffdffeg13/eg18/dg146/dffffeeffffefffff7ffffffeffffeffffffeg40/7eg44/dg32/effd",
  "g382/dffefffffcfff7f7g11/cffdffdfffff7ffffffffdffdg23/dffe7g31/eg18/eg85/dff6ffd7fcfff",
  "5f7g14/ddfdfff7g32/7ffff7g444/"]

/-- Packed bitset 19 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask19 : Nat := sunMask% [
  "g18/5ffff7fff7g14/dfffffdffdfdfff7f7fffffffffdfdg15/7ff5ff5fdg138/5g50/dg17/dffffffff7",
  "g353/dffff7fffffeg27/7f7ffffffcg20/7fffff7f5g45/7g53/7fffff5fdg32/dfffefdfffdg17/dfdff",
  "feg11/cg23/dg35/dfdfff6g17/cg11/eg35/7fdg33/7g31/dg18/dg17/dffdg35/dfdg14/dg11/dffffff",
  "eg35/dffffdg162/eg16/eg11/eg162/5fdg69/5ffdg32/dfdg27/dffdffeg32/dg146/dffffeefffffdg1",
  "1/eg11/eg40/7g45/dg32/effdg23/dg358/dffefffffefff7f7g11/cffddfdfffff7fffffffffdfcg20/d",
  "ffdfff7g31/eg18/eg85/dfffffdfffdffdg16/ddfdg101/effdffffffff7g35/7g246/5ffff7ffffffdff",
  "ff7ffffffdfffffdg17/dffffdg18/7fffff7g11/"]

/-- Packed bitset 20 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask20 : Nat := sunMask% [
  "fff7g14/5ffff7fdf5g15/dfffffdfffdg12/dffdfdg15/7ff7ff5fdg17/77g11/7ffff6feg40/eg23/7g2",
  "4/6g10/5g38/7g11/dg20/dfffffeg142/6eg22/dffffffeg11/cffffffff7f7ffffffcff7g11/7g139/ef",
  "5e7g14/efeg21/cg17/dff7fffff7ffefeg27/5fffff7ffdg15/dfffdg36/dffffffff5fdg13/7g18/dfff",
  "efdg22/ddg15/dg23/dg125/7ff7g23/5g29/7g10/dg18/7ffdg37/dfffeg19/dffdffffffeg184/eg18/e",
  "g11/eg16/eg24/eg139/dg47/dg39/eg17/dfdg30/dffeg13/eg15/dffdg135/eg10/dffffeedg16/effff",
  "effffffeg40/7e7g28/5fffff7ffdg38/effdg17/dffffffff7g343/eg11/dg23/dffdffddfdg14/ddfdg2",
  "3/dg35/eg18/eg41/eg43/dff6f4d5g21/dddfdfff7ffffffffdfddfdfff7ffffffffeg30/7eg35/efffff",
  "dg15/efdffeg253/7fff777g10/5ffff7g18/edfffeg18/dg17/dfffff5ffffdeg11/"]

/-- Packed bitset 21 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask21 : Nat := sunMask% [
  "fff7g14/5ffff7g18/dfffffdffdfffff7ffffffffdffdfd7g14/7ff5ff5fdg17/77eg10/7ffff7feg40/e",
  "g23/7ffff76g17/7eg10/5g24/eg25/dfffeg16/dfffff6g125/77g15/6eg17/dffffdfffdfdeg11/cffff",
  "ffff7f7fffffffff5g146/dffffffdg16/dffffeg18/dg20/7fffff7g32/7g24/dg43/7fffff5fdg13/7ff",
  "f7g14/dg27/dddg15/dg23/dfdff7g138/7g38/7g10/dg18/7ffdg35/dfdg26/dffffffeg35/dg149/eg17",
  "/eg11/eg16/eg164/dg47/dg57/dfdg27/dffdffeg32/dg135/eg10/dffffeedg16/effffeffffffeg40/7",
  "e7g28/7g47/effdff7g23/7g230/7g14/5ffff7g18/cffffdfffffffff7ffffffffefdffdfff7g11/dff5f",
  "fff56ff7fffffffffefffffeg15/efeg17/efffcffddfdg14/ddfdfeg18/dffdg35/eg104/dff6fcdg21/d",
  "dddfdfff7ffffffffdfddfdg59/eg19/efffefddg15/efdffeg23/7g246/5ffff7g18/ddffffdg17/dffff",
  "dg18/5ffffdg12/"]

/-- Packed bitset 22 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask22 : Nat := sunMask% [
  "57fff59bf3ff9bdbf91ffbf1db9bf9f7fff1ffd7f59b9bfdffffffbff3f3ffffff139bf91b93f11bdff1f3",
  "b3f3dfdffd9f93ff57fff5g109/3f9f30afaff9bfff91ff8f08ffaf82afaf2fff9f39af8f8ffffff8ff8f0",
  "fffffffff8f44af8ffaafffaf2f8f13af8f802f8g14/00b2ffffffff90a8f8aaaafa44f4f4ffa6f3b99df9",
  "ffffff9ff9f1ffffff13d9f10c80ff22eff2f080ff9298f08080ff54ccf4effcfc57dfffcccdfff5fdf5ff",
  "ffff64f4f4ffc4f5ccdcfcffffffcfe4f4ffffff46ccf4cfe4f546cff4ffc4f5dfdcfcffffff44ccf420f0",
  "f000d2ff9d99ffb0a9f0ceceff00f0f0ffc4fd8888fcffffff9ff1f1ffffff2288f00890f100cff0f080f1",
  "3290f40090ff44ccfc00f4f0f0dfff888ff819aef1888efa80f4f0ffccf1c88cfaffffff9ff7f1ffffff02",
  "9cf0f88df900cff4ff85f15694f088acff4fccf4ccfcff8096ff988ff831bdfd8f8ef822f6faff94f9888f",
  "f8ffffffafe4fcg12/88adf9fffffff086f9f295f844c4ff55ddfd44fef45dd7ffcccefc54eef4cfdefc45",
  "fef4ffc6f5g14/effcffffff4fcefe4ccfff44cff5fccefd56d6f44cc6ffffffff08f0f08f9aff8f88f818",
  "a8f088faf808f0f0ffc4f18888ffffffff8feff0ffffff6eeeff0888f14edff4f880f11f90f009a8ff5ccc",
  "f410fff2109aff9888ff54ecf7988afa98fafaff8cf3g12/dffcf6fffffff688f23888f355cff6f088f31f",
  "f8f23199ffddddf780f4f8c19fff999df910fcf8888ef820fffcff85f9888cf8ffffff8ff4f8g13/995f94",
  "0fff8f084fb1a95f8c4c4ff45ccfe11fff1f99fffbbbbfb11b9f3999bff9df9f9ff99fff999f9ffffff9ff",
  "1f1ffffff139df1ffffff51dffff591f11391f5ffffff55fdf511f9fbc4f6fffffffff0f8f8c8faf846f5f",
  "cfff0f988f8fcffffff8ffffafffffff6fafa08f1ff80fffaf0f4f912f0f808f0ff64fcfcf1f0f0f0b2fff",
  "888f8fffffff8faf8f0f0f0ff80g16/e1f0fffffffa88f0f880f1f4cff0f080f1f2bff6f0f0fff6eef698f",
  "cff1092ff9888ff54efffd8aaff10f0ffffffff9888ffffffff9fecffffffff56cfff19b1ff10cffff0f0f",
  "f1291ffffffff54ccfffff4f40192fffdccfc51a8f4ffffff2ff2f2ff8ff1g12/8fe4f0ffffff47ccf4098",
  "0f123eff2ff81f11390f02180ff47cff444f4f40592ff8888ff14e8f0ffffff11f1ffff80f18888f8fffff",
  "f8ff0f0ffffff76eef68c80f1f8cff0f4c5f53f90f02f80ff5cccf544fcf6f09fff888afa90a8f2888afac",
  "0f8f2ff88fffaaafaffffff8fe8ffffffff0288f2088cf700cff2f088f31798f222aaff44cff6f0f0ff11f",
  "fff98faf932faf388faf944f4f5fff6f7g12/8ffff1ffffff22fcf10af1f100fff5f0f2f132f0f500f0ff4",
  "4ffff88f8f80a92ffbbbfff18acf0888af808f0f0ff80f1g12/8ff0f0ffffff4eccf40880f1ffffffff80f",
  "11af0f40f80ffccccfc48fff811fffff9fff810fff088fffff0fff0ffffff88fff8ffffff8ffff0ffffff0",
  "2fff10afff501fff0f8fff19afff89cffff45fff5ffffffaff2ffffaafa3faaf2ffffff3ff2f2ffa2f3afa",
  "ffaffffffafe2f2ffffff2faaf2afaafbffeff2ffaafb3fb2f22fa2ffefeefe58f4f0109efffffffff0adf",
  "0d89ef8f2f6f2ff85f1988cfaffffff9ff4f0ffffff3a8ff09c8df910eff0f2a6f31294f0f08dffd4ccff8",
  "8f8f8f89aff8888ff98a8fc888af988f8f8ff88f9g12/8ff8f9ffffffaeaafa8a89f9faeffff888f99a9af",
  "8ffffffcccefc5ff0f40f9fffffaafa1fb9f18f8bff0ff0fffff0f1dfddfdffffffbfe2ffffffff4fccf4f",
  "fffff8fcffcff88f15fd4f40f80ffffcef444f4f488faff8888f832aaf2cccefc20f0f8ffffff9999f9fff",
  "fff8ff0f4ffffff0298f04880f146cff5faa2f39290f0ffffffccccfcg108/0af0f844d7ff99d9f91fa8ff",
  "8f8af888f0f0ffa2f38f88fdffffff8fe0f8ffffff82c8f0f880ff8fcff0f3a2f3f292f02080ff44fcf433",
  "fff31193ff9999fb11b9f199fbf911f5f1ff91f1999dfdffffff9ff9f9ffffff1f99f19991f511dff1f199",
  "f9139ff913f1ff55ddf5"]

/-- Packed bitset 23 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask23 : Nat := sunMask% [
  "57f7f513f3ff9b9bf913bbf19b9bf9f3fff1ffd7f59b9bf9ffffffbff3f3ffffff139bf11b93f113dff1f3",
  "b3f3dfdffd1f93ff57fff5g109/3f9f102faff9bfff91ff8f08ffaf822faf2fff9f19af8f8ffffff8ff8f0",
  "fffffffff8f00af8ffaafffaf2f8f112f8f002f8g14/0092ffffffff10a8f0aaaafa44f4f4ffa2f39999f9",
  "ffffff9ff1f1ffffff1399f10880ff22eff2f080ff1290f00080ff54ccf4cffcfc55d7ffcccdfff5fdf5ff",
  "ffff44f4f4ffc4f5ccdcfcffffffcfe4f4ffffff46ccf44fc4f544cff4ffc4f5dfdcfcffffff44ccf400f0",
  "f00092ff9999ff10a9f0ccceff00f0f0ffc4f58888f8ffffff9ff1f1ffffff0288f00890f100cff0f080f1",
  "1290f00090ff44ccf400f4f0f09fff888ff811acf1888ef800f4f0ff84f1888cf8ffffff9ff5f1ffffff02",
  "9cf0f88df900cff0ff85f11294f0888cff4fccf4ccfcff0096ff988ff811bdf98f8ef822f6faff94f9888f",
  "f8ffffff8fe4f8g12/888df9fffffff084f9f295f844c4ff55ddfd44f6f455d7ffcccefc54eef4cfdefc45",
  "f6f4ffc6f5g14/eff4ffffff4fcef64ccfff44cff5fccefd56d6f444c6ffffffff08f0f08f9aff8f88f818",
  "a8f088faf808f0f0ff80f18888ffffffff8feff0ffffff6eeeff0880f14cdff4f880f11f90f00980ff5ccc",
  "f410fff2109aff9888ff54ecf7988afa98f8faff88f3g12/dffcf6fffffff288f21888f355cff6f088f31f",
  "f8f21199ff55ddf700f4f8019fff999df910fcf8888ef800fff8ff85f9888cf8ffffff8ff4f8g13/995f90",
  "0fff8f084fb1295f844c4ff45ccfe11fff1f99fffbbbbfb11b9f1999bff99f9f9ff91fff999f9ffffff9ff",
  "1f1ffffff1399f1ffffff11dffff191f11391f1ffffff55ddf511f1f944f6fffffffff0f8f888faf844f5f",
  "cfff0f988f8f8ffffff8ffffafffffff2fafa08f1ff00fffaf0f0f912f0f800f0ff44fcfcf1f0f0f092fff",
  "888f8fffffff8faf8f0f0f0ff80g16/e1f0fffffff288f0f880f1f0cff0f080f1f2bff2f0f0fff6eef698f",
  "8ff1092ff9888ff54efff988aff10f0ffffffff9888ffffffff9fe8ffffffff56cfff1991ff10cffff0f0f",
  "f1291ffffffff54ccfffff4f40192fffdccfc11a8f0ffffff2ff2f2ff8ff1g12/8fe0f0ffffff47ccf4098",
  "0f123eff2ff81f11390f00180ff45cff444f4f40192ff8888ff10a8f0ffffff11f1ffff80f18888f8fffff",
  "f8ff0f0ffffff76eef60880f1f0cff0f4c5f51f90f00f80ff54ccf544fcf6f09fff8888fa10a8f2888afa0",
  "0f8f2ff88fffaaafaffffff8fe8ffffffff0288f20888f300cff2f088f31398f222aaff44cff6f0f0ff11f",
  "fff98f8f932faf388faf944f4f5fff4f5g12/8ffff1ffffff02f8f108f1f100fff1f0f0f112f0f100f0ff4",
  "4ffff88f8f80892ffbbbfff18a8f0888af808f0f0ff80f1g12/8ff0f0ffffff4eccf40880f1ffffffff80f",
  "11af0f00f80ff4cccf400fff011fffff9fff810fff088fffff0fff0ffffff88fff8ffffff8ffff0ffffff0",
  "2fff108fff101fff0f0fff19afff898ffff45fff5ffffff2ff2ffffaafa3faaf2ffffff3ff2f2ffa2f3afa",
  "ffaffffffafe2f2ffffff2faaf2afaafbffeff2ffaafb3fb2f22fa2ffefeefe10f4f01096fffffffff0adf",
  "0989ef8f2f6f2ff85f1988cfaffffff9ff4f0ffffff128ff0988df910cff0f2a6f31294f0f085ff54ccff8",
  "8f8f8f89aff8888ff98a8f8888af988f8f8ff88f9g12/8ff8f9ffffffaaaafa8889f9faeffff888f99a98f",
  "8ffffffccccfc1ff0f00f9fffffaafa1fb9f18f8bff0ff0fffff0f1dfddfdffffffbfe2ffffffff4fccf4f",
  "fffff8fcff8ff80f15fd4f40f80ffffccf444f4f488faff8888f832aaf2cccefc00f0f0ffffff9999f9fff",
  "fff8ff0f0ffffff0298f00880f144cff5f2a2f31290f0ffffffccccfcg108/00f0f044d7ff9999f91fa8ff",
  "8f8af800f0f0ffa2f38f88f9ffffff8fe0f0ffffff0288f0f880ff0fcff0f3a2f3f290f00080ff44fcf433",
  "fff31193ff9999f911b9f199fbf911f1f1ff91f19999f9ffffff9ff9f9ffffff1f99f11991f111dff1f191",
  "f1139ff111f1ff55ddf5"]

/-- Packed bitset 24 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask24 : Nat := sunMask% [
  "g23/7ffdg32/7fffffff7fffdfff7fffffffff7fffffffffdfff7g119/df7g12/5ffdffffffff6efff7g18",
  "/effff7g11/d6eg11/6fffffffffd57g227/cfffcg13/eeffeeeffffcffffcffffffccfffeg18/efeffcg1",
  "3/ceffffffffdddg11/4fff5g12/5dfffffddffec4fff4fffffffcfffeg11/7ffffff46g18/cffff7fff5d",
  "feg10/dfdg27/7f7fffffffffdg42/dffff7dffd55d5fffffffff6fff4g13/5efffefffffe5fff4g20/eff",
  "effffffcfeffefeeg10/ccfffd7dff5dg29/dffffeeffffe4ff5ffffffffcg11/effffeffffffefffffeg1",
  "7/5ffff77ffdg13/7g12/dffdfffffffedffffeg32/effeg14/cfff5ffff7g17/dg12/deffffffdfffefff",
  "fdffffffdg11/eg31/dfffdffffddfddg145/e7ff7g13/eg11/eg11/e7ff7g14/7ff7ff7ff7fffffffff5f",
  "5g27/7f7f7g23/7g17/7fffffff7fffff7fff7g13/dfdg14/55fffffdg40/77ffff7ff7g14/d7f7g17/dg1",
  "6/efffffffffeg37/efffeg13/cg11/cdfffffffff4f7g14/75g10/5df7g20/eg11/76ffffeeg11/4ffff7",
  "ff7ff7ff7g26/dceffeefffffccfffeg18/efeg17/eff7fffffff4cfffd7dff7f7g11/cfdg26/ccfdg32/e",
  "fffffeeg11/cfffffffffdddg11/cfdg14/ddfdfffccg59/cg11/eg10/eg22/eefffff6fff6ffffffeefff",
  "effffffeg11/66ffff6g162/7eff7fffffff7f7f7g23/7g14/eg15/7ff7fff7g29/eeffeffffffeffffeg3",
  "0/eeeffeefeg10/eg25/dg17/dg11/dg56/dffffdg31/eefffeccfffecg11/dg28/eeeg10/eeg242/7g13/",
  "dg10/75fff5g30/7ffffdg13/dffff77ffff7g11/"]

/-- Packed bitset 25 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask25 : Nat := sunMask% [
  "g23/7g227/7g312/eg10/eg11/eg65/7g23/efffff6g30/eg28/7g111/7g13/7g29/7g59/7g36/effffeff",
  "f7g32/eg23/7ffff7g41/efffffeg54/7ffff7g257/eg60/7g431/7g40/eeg10/eg59/7g78/eg398/7f7g9",
  "5/eg624/"]

/-- Packed bitset 26 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask26 : Nat := sunMask% [
  "g251/7g414/7g10/efffff6g11/eg18/6g28/7g155/eg185/7g23/efffffeg59/7g257/eg45/7g14/7ff7g",
  "47/7f7g41/7g96/7ffffffff7g17/7g125/7g29/7g32/7g23/7ff7g37/eg11/eg59/7g78/eg173/eg10/6g",
  "30/6g182/7g97/eg216/eg407/"]

/-- Packed bitset 27 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask27 : Nat := sunMask% [
  "g23/7g35/7g174/7g16/7g18/effff7g36/7g353/7g10/efffff7g23/7ffffff6g28/7g45/7g62/7ff7g13",
  "/7g18/eg10/7g23/effffffeg28/7g36/eg17/eg11/eg11/eg23/7fffff7g173/eg194/7g25/eg15/7g14/",
  "7ff7ff7ff7g134/7g200/7g14/7g14/7g20/eg11/7g23/7ff7ff7ff7g31/eeg29/eg40/7g78/eg398/7f7g",
  "23/7g71/eg624/"]

/-- Packed bitset 28 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask28 : Nat := sunMask% [
  "g59/7g161/7g53/7g390/7g10/eg17/eg18/6g28/7g318/7fffff7g16/7g23/eg41/eg23/7g66/eg190/eg",
  "29/eg11/e7ff7g14/7ff7ff7ff7g182/7g113/eg38/7g50/eg11/7fffffeg17/7ff7ff7ff7g31/eg30/eg4",
  "0/7g78/efffffeg197/eg11/6fffff6g233/7ff7g37/eg42/effffeg216/eg256/7g84/7fffff7g11/"]

/-- Packed bitset 29 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask29 : Nat := sunMask% [
  "g59/7g15/7g23/7fffffff7g113/7g17/7g11/7g23/7g29/7g360/7g10/efffff6g11/eg18/6g28/7g354/",
  "7g77/7g65/eg191/7g28/eg11/e7ff7g14/7ff7ff7ff7g11/7g71/7f7g17/7g11/7g66/7fffff7g65/7ff7",
  "f7g23/7ffffff6fffff6ff7g13/7ffffff7ff7fffffff7g23/7g30/eg11/7fffffeg16/77ff7f7g66/eg10",
  "7/eg11/efffffeg40/eg29/eg71/efffffeg29/6g18/eg11/6fffff6g16/7g129/7g29/7g56/7ff7g235/7",
  "g53/6ffffff7fffff6ffff7g29/eg221/7g24/7ffff7g54/7fffff7g11/"]

/-- Packed bitset 30 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask30 : Nat := sunMask% [
  "g221/7g17/7g11/7g53/7g1128/7g40/efff7g14/7ff7g91/7g96/7g215/7g23/7ff7g373/6g30/6g182/7",
  "g356/7g365/"]

/-- Packed bitset 31 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask31 : Nat := sunMask% [
  "g221/7g29/7g1182/7g80/7g71/7f7g17/7g84/7g68/7f7g39/7g125/7f7g233/eg29/eg77/eg29/eg183/",
  "7g29/7g59/7g302/7g256/7g90/7g11/"]

/-- Packed bitset 32 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask32 : Nat := sunMask% [
  "g221/7g17/7g437/eg17/eg18/6g28/7g498/eg232/e7ff7g20/7ff7g182/7g113/eg101/7fffffeg20/7g",
  "188/efffffeg209/7fffff7g16/7g522/effff7g251/7g90/7g11/"]

/-- Packed bitset 33 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask33 : Nat := sunMask% [
  "g75/7g23/7fffffff7g113/7g29/7g1182/7g80/7g71/7f7g17/7g155/7g71/7g72/eg20/7f7g192/eg40/",
  "eg29/eg71/efffffeg29/eg183/7g29/7g59/7g235/7g71/7g251/7g90/7g11/"]

/-- Packed bitset 34 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask34 : Nat := sunMask% [
  "f7g16/5ffff7g18/dg14/7g14/5ff7ff5ffff5fff7ffdffffdfff7ff57fff5g114/6g11/5g24/eg10/eg17",
  "/4eg11/efffffeffff7g125/77g11/5fff7g18/dg11/eff7ffffffff4ffffddffff55ffff5fff7f5dffffc",
  "fffffff4g113/cfffcf6g10/5dfffffdfffeg12/cefffefffffffff7ffffffff46g10/5g10/df6f7f4ffff",
  "ffdffff4fdg16/75ffffffdg16/ddg27/ddfffdfffffff7d7fdf7d7fdffffff55dffdf6fff4g13/7ffffff",
  "dffeffffffffdg27/cfdffecfdffff5dff5fedffddfdff4g13/cg16/5cfffffeg12/dfffdcg23/effff5cd",
  "fff5fdffffedfff7fdfff7fffff5ddg21/5g19/dg29/dfffffffff5fdfffffffffdfffff7fffffdfdffff7",
  "f7fde7g10/dg23/cedffdffffffeff7g16/dffdd7fffdfedfffdff7fdf7f7fff7dg140/eg12/eg11/eg16/",
  "e6ff7g11/7ff7ff7ff7ff7g122/77g10/55fffffdg40/57dfffffffff7ffffff7ffff57dfffffffff57dff",
  "fffffffeg11/ddg18/dg33/cdg12/dg22/4f7ff67g10/54g34/eg11/76ffffccfffffdfffff6f7ff7ff7ff",
  "7ff7ff5cfffff7fff6f7g10/d5fff6fdfffeffffffffdffffffffeffffffeg23/55dff7f7dff777fff677f",
  "fff55dff6f4g16/76fff7g42/66ffff4efff7fffffff6fff5f6fff577ffff5ffffffcffffeeg10/ddfffff",
  "cdg11/dg15/eg11/cedffffedg11/dg15/dddffffeg23/eg16/eefffeffffffeg11/6fffff6ffff777fff7",
  "fefffffefffeffffff7ffff7g18/7ffff6g18/effffeg18/6ffffeeg17/7ff7f67ff7fffffffefcfffcfeg",
  "11/cfffefcdffeg12/dcdffeg20/dffcdcdffdddfffdfffffffedffcffffffdedg22/efffeg42/eefffeee",
  "g11/efffffefffefffffffefffefffffdeg19/dg39/cfdffcffffffdfdfffffffffdfdffcffffffffdffcf",
  "fffffeg12/efffefcdffeg13/ddffdg18/e6dffcccd7f5d7dff5fef7ffffdff6fffffffcdffcg217/7fff7",
  "77g10/55fff7fdg16/ddfffdg18/5ffffdffffff5dfff5fffffd57fffd77ffff55fff5"]

/-- Packed bitset 35 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask35 : Nat := sunMask% [
  "g23/7g63/7fffffffdg138/5g53/7eg11/eg10/7g336/eg16/5dfffffdfffeg12/cefffeg18/ceg23/7fff",
  "5g31/5ffffffdg16/dg41/7f7fff7d7fdg13/6fff6g13/7ffffffdg39/cffffeg18/dffff5g30/5g23/dg4",
  "7/7g35/5g71/dg35/dg28/dffffffeg35/dffffdg191/e7ff7g11/7ff7ff7ff7ff7g134/55fffffdg40/dg",
  "23/d7g125/6f7g14/75g47/efffffeg11/6f7ff7ff7ff7ff7g26/ddfffefdg28/eg30/7fffffffff7f7g76",
  "/effffffeg11/efffffffffdg341/eg17/efffffeg17/eg79/efffeg42/eefffeg62/dg63/dffffdg31/ef",
  "ffeg19/dg27/dfffff7fffffffefffffffff7g233/7g13/dg23/dfffdg23/dg18/77fffd7g11/"]

/-- Packed bitset 36 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask36 : Nat := sunMask% [
  "g83/7fff7g11/7g338/7g16/7g18/dg29/dffffddffffdfff7f5dffffdg125/dg12/5g10/eg12/dffffeg1",
  "8/4g11/5g10/dfffff5g84/dffffdg11/dg23/4g20/dg11/dg27/cffffedfdfffffdfffffffffdffff5g54",
  "/dg29/dfffff5g11/7fffff7g29/5g19/dg39/5fdfffffffffdg22/dg12/dg23/dg11/eg19/dg15/dffffd",
  "g149/eg41/e7ff7g14/7ff7ff7ff7g122/7g11/7g47/5g23/dg23/eg65/cg38/7ff6g11/7g47/7fffffcg1",
  "7/7ff7ff7ff7g26/dg19/dg39/dfdg93/efffffeg22/dg30/dg19/dg135/7fffff7fffff7ffff7g263/eg4",
  "2/effffeeg40/deg130/eg41/dcff7f5dffff5g245/7g72/7ffff5fffffd7ffffd7g11/"]

/-- Packed bitset 37 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask37 : Nat := sunMask% [
  "f7g16/dffff7g18/dg14/7g14/dg14/7ffdffffdg138/dg24/eg28/deg149/7g34/dg11/eff7g19/5fffff",
  "ffff7ffdffffdg138/ddfffffdg16/dg23/cg26/7f5g31/5ffffffdg16/dg28/ddfffdffffffffdg22/6ff",
  "f6g23/eg36/dg23/dffff5g13/eg16/dcfffffeg16/dcg28/ddg52/dg49/dg21/dg35/dg24/efffdffffff",
  "eg35/dff7fdf7f7g170/eg16/eg163/dfffffdg42/dg57/ddg52/ddg12/dg147/ddfffeg23/eg47/7g13/7",
  "g17/6fff7g42/efffffdffff7g17/5f7g249/6g23/eg18/effffeg21/7f7fff7fffffffffefffefeg11/ef",
  "ffefefffeg13/efffeg23/efeg100/effffeg62/dg39/cfdffcg55/efffeg49/dg251/7fff7g12/d7fff7f",
  "dg16/ddfffdg42/dffffdg12/"]

/-- Packed bitset 38 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask38 : Nat := sunMask% [
  "f7g73/7g11/7g15/7fff7g126/dg24/eg28/eg150/7g34/dg11/eg16/dfffff5dffffdfffff5fffffcffff",
  "fff4g130/ddfffffdg16/dg23/cg11/dg10/dfff7f5ffffffdffff7g19/7g24/dg32/dg11/dg19/6fff4g2",
  "3/eg36/cfdffeeffffffddg45/dg23/dg35/dg23/dg23/dg19/dg29/dfffffffffdfdg23/dffff7f7fde7g",
  "10/dg23/dedfffffffffeg22/dg15/7fff7ffffffdg140/eg41/eg15/7g11/7g123/7g11/5fffffdg42/dg",
  "34/7dg75/edg35/7f7fff7g91/7fffffffff7g16/d5fffffdg12/dg39/dddg21/d5dffff5g64/eg22/7fef",
  "ff5f7g249/7g42/eg28/7fff7fffffffffefffffeg11/eg23/eg177/deg19/dg39/cfdffcffffffdfdg23/",
  "dffcffffffeg18/efffeg41/dfffffdfffffdg19/efffcg324/"]

/-- Packed bitset 39 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask39 : Nat := sunMask% [
  "f7fff7fff7ffffffff7g20/7g32/7ff7f77ffff7fff7g11/7ff77fff7g113/7g17/7fffffeg17/eg23/6ff",
  "ffffeeg16/eg124/c7fffffefdg56/4effff5eefffdfffff5fffffcffffff74dff4g109/5fff7g13/dffff",
  "fdg16/eg23/6g11/6ffff7fffffff7fff7efffff7ffff7feg12/dffc77fffdfffffeg13/edfffffffffeg1",
  "7/eefffdg11/df6fffeffffff77dffdf4fff47fffffeffffcfffff4ffdffeffffffffdg27/6ffffe6fdfff",
  "64dg15/eg89/7g17/7fffff7ffffff5g16/75fffffcg12/dg39/75dg22/ddffffefffcefffffffdffdfeg1",
  "8/dffffedffeffffffeg23/eeg11/efffcefffffffdffefffffdg32/dg32/dg23/dg13/dfffff6f7g15/dg",
  "13/7fffeg27/efcfffff5g11/6fffc7ff7fff5g113/cffff76g11/4fffffcg40/7g12/4dg21/74dg10/7ff",
  "ffffdffdfffff7g47/7fffff5f7fff7fffff5f7fff5fffffff7dff7f4f7fc67f7ffefdfff74fffcg14/dff",
  "feefffeg18/7ffff6ecd7f5g11/dfff7f4efffff7cdffff7fffff7ffffefdffff5fffffddg11/dg33/7fff",
  "ff65dg10/7ffff7fffff75dffff4f7g13/dg54/eefff5ecfffdfff7fff6f7f5e7g11/cfffe7ef7ffffffff",
  "7ffff4fcdffeffffffffd7g26/7ffff4g15/7f5fef7f47ff7fffddffcfefffe77g58/7ffff77fffff77fff",
  "7fffff7fffffeffffff7g114/ef7ff7eg11/6g19/7fffeg34/7eg13/7fff7fffff6g118/eg10/effffffff",
  "dg17/dg21/eg29/efffffffdffefff7f4efffffeffffcg36/eg11/effff4eff7f5fffff5fffff7g17/cg21",
  "7/7fff777ffffffdffffdfffdfdg12/dfffffdg33/7ddff5fffffff7ffff77ffff75dff5"]

/-- Packed bitset 40 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask40 : Nat := sunMask% [
  "g75/7fffffff7fff7g11/7fffffff7g330/7g64/eg17/7g192/6g28/7g324/7g29/7g95/eg47/eg232/eg2",
  "4/7ff7g122/7g59/7g155/eg11/7g47/7fffffeg215/eg209/7fffff7g16/7g348/eg59/eg113/eff7g31/",
  "eg221/7g77/7g12/7g10/7"]

/-- Packed bitset 41 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask41 : Nat := sunMask% [
  "fffff7g33/7g35/7g11/7g11/7fffffff7g113/7g17/7fffffeg17/eg23/eg149/e7g64/eeg34/7g653/eg",
  "101/eg204/7ff7g122/7g178/7g17/7g11/7fffffeeg11/7ffffeg23/eg23/eeff7f7g17/7g233/eg101/e",
  "fffffeg213/7ff7g32/7g53/7g128/eg59/eg44/7f6g69/7f7g29/eg221/77g89/7g10/7"]

/-- Packed bitset 42 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask42 : Nat := sunMask% [
  "fffff7g69/7fffffff7fff7g15/7fff7g329/cg65/cfffff5fefffdfffff5fffffcfffffff5fff5g127/df",
  "ffffdg40/eg16/7g11/7g11/7feg27/eg13/edfffffffffeg18/efffdg11/dfefffeffffffffdffdf6fff4",
  "g17/4fffffeg36/effffeefdffff4dg173/dg40/7dg28/efffceg12/eg18/dffffedffeffffffeg24/eg11",
  "/eg12/dffeg115/7g63/eg23/efff7fff7g113/efffff6g11/4fffffcg53/eg23/4dg80/dg11/dfffffdg1",
  "3/7f7fff7g11/7g55/7f7g31/7fffff7g11/7fffffddg11/dg40/5g23/5dffff5f7g75/eg11/efffdf7g11",
  "/efffffeg17/eg299/efffffeg11/eg23/eg35/eg23/eg118/eg19/dg39/eg37/dffefff7fceg64/deffff",
  "dfffffdg23/cg324/"]

/-- Packed bitset 43 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask43 : Nat := sunMask% [
  "fffff7fff7ffffffff7g53/7ff7f7fffffffff7g11/7fffffff7g204/eg124/e7fffffeg94/7g233/cffff",
  "fdfffffeg14/dfffffffffeg22/dg29/dg527/dg21/7g85/d7ff7g122/7g118/dg59/5g17/5g11/7fffffe",
  "efffffefffff7ffffeg23/eg27/7f7g18/eg37/dg45/7g23/7g14/7g13/dg65/dfff7fffffffdg17/efff7",
  "g13/eg15/7g47/7fffff7fffff7g446/eg10/eg26/dg51/eg16/cffffffeffffcg54/eff7fdfffffdg23/e",
  "g324/"]

/-- Packed bitset 44 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask44 : Nat := sunMask% [
  "f7f77755f555fff5555fff5555f5g14/75f55f75f55d55f575ffffffddfdfdf5f555f5f5d55ff55575f575",
  "5ff5d57ff7777676f67676e677f7f77f76e6f67eefffffffeffeeee677f6f777ff6676e6ffffffeg11/777",
  "7f76f76e67777f766f6e6fff6e6f6766f56544fffffff5f744g13/dffddf66554f77575f4654ffffffffcf",
  "dddffefccf4654cf6f766fcedcff4e54ef6fff6fffffff56ffc457fff5dfffcc57ffdfffffffceffcc66ff",
  "4477ff7d4fff64ffffffcffffcf7ff5556ffc5dfffcc66ff7446ffc46fff6ef7f777d4f444d5f55ddff444",
  "c5f4cfffffffeffccceff554f5f5ddcff464ffffffcfffdef4f544c4f4c5cff466c4f464c5f4c4eff66e6f",
  "ef667fc4445ff755fff4444fc4cg13/7fd555ffd55d4fc464ffffffcfcddcfff44ccfcccdffc4464fc4644",
  "fc4c4fff666ffffff54644c57f5555ff4446464ffffffffcceccc66ed44g18/cdeddcf4f4645464e54f644",
  "4446476446fe46fff66feeeeeffffffd5fd5f5ff5d544c4cg13/64c74477f77f4fc4e4g13/4f44444c4fd4",
  "fcc44f4c56464f4c46ff677f7f676d44454d7ff5fdf445ccf44dfffffffdcfcdce44d74f5577g13/dddddd",
  "f4ff5ce6f6f7cfc454c454f6fffffffff6f6g108/6666f6g12/5f44f45df5ffffffffccedfc644df4fffff",
  "f4645f4ffffffcddffcf5f4f4ccccff6f66f6d557f54444f47ff7f7ffffff5d557555f5557f54444454cff",
  "fffffccdcec7555557f5ddd445f64g13/5f5d76676e7ffffff44546fffffff6fff76g110/efeedfccfcdff",
  "dddffcccccfcccfffffffefdcccefedcdffdddfcfceefffffffcfcdfcfffcccefeeefdfddddcffceccfccf",
  "cffffff6666f6544f4f77ff775f44444444cfffffffcceecc64f54475555d444464fffffffdcddcf5f4444",
  "44cc5cfccfc444f74ffffff6ff6666ef6675cd665ffffff5f566d4c56eg13/6e77657d5ffd5c56e5ffffff",
  "cfdffdfcfe754c56e54f56774c56f5fc5ff56ff677eeeeeff544ffd5f55fdf444fc444cfffffffcccccff4",
  "454ff5d55fc4546fffffffdfcdfffcfc4ff6e6efdf444fc6446ffd55dffff66g109/66f676fdf654ffffff",
  "5ff75c67f6g14/64f75475f7fd46f674fffffffdfffcf4f67467f6f74ff6d446f67644f6d46ff676g12/5d",
  "f7555fc444cfc4dfffffffccecccffffff7dd55d6ee666ffffffcdcddcfcf4f44cc5e55fc4446eef665cc4",
  "c47ff7g110/76ff6f54ff5455ff5f7fff4455ffdffffffffcffccf4ff4475ff7d5fff64fffffffdffddf4f",
  "f6c54ffc55fff4454ff6454ffc4ffffee666677544f55ffffff5f55554444dfffffffeeeeff664f55fffff",
  "fccccfdffffffefeffffff4554444f54f44554444754c44df6ff67f666f66f4444455f7555f54444444cff",
  "fffffccccfcecdfec75555d444cf4ffffffddddddf4f5445555d54f4444444474454ccffff7f76f67e6546",
  "4c455f5d5df75f5f664cfffffffcceccce6f5c47575ddccfcedg18/4464ed4f64d64475e64464c46ff6e66",
  "666ff5446e455f5dd5f44c444c4cfffffffccccfcfffffff555fd5444e4ffffffddcddcf4f4d4cceccd4ff",
  "4e4ffffff4444c47ff6eeffffff544f4655ff57dfcfceg12/dddfdf666f6f755f5f444f66ffffffcddfdef",
  "dff57544fc76f6ff6c46f66555fd7ffff6666ef66d4cf4555ff555fcf444fcfcg13/64efc477ff7fc4ef64",
  "g13/4ff4444cff5ffdf55f4cf6444cfe46fff6666f6665cc44f75f5555fe44444d4cfffffffcccccc6fd54",
  "4g18/cdcddcfcfccc4cc4c54fcf4444cc64ccfccc6ff666666666776666d5f57d5f44644444efffffffeee",
  "fee64ff64755f7d444674ffffffcdcdfef4f464444fe5cfecec44446c4444e46ff667"]

/-- Packed bitset 45 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask45 : Nat := sunMask% [
  "77f77755f555fff5555fff5555f5g14/75f55f75f55d55f575ffffffddfdfdf5f555f5f5d55ff55555f575",
  "5ff5d57ff7777676f67676e677f7f77f76e6f676efffffffeffeee6677f67777ff6676e6ffffffeg11/777",
  "7f76f76e67777f766f6e6fff6e6f6766f56544fffffff5f544g13/dffddf66554f77575f4654ffffffffcf",
  "dddffefccf4654cf6f766fcedcff4654ef6fff6fffffff56ff4457fff5dfffcc57ffdfffffffceffcc66ff",
  "4477ff7d4fff64ffffffcffffcf7ff5556ffc5dfffcc46ff7446ffc46fff66f7f777d4f444d5f555dff444",
  "c5f4cfffffffcffccceff554f5f55dcff464ffffffcdffdef4f544c4f4c5cff466c4f464c5f4c4eff6666f",
  "ef665fc4445ff755fff4444fc4cg13/7fd555ffd55d4fc464ffffffcfcddcfff444cfcccdffc4464fc4644",
  "fc4c4fff666ffffff54644455f5555ff4444464ffffffffcceccc646544g18/cdeddcf4f4645464e54f644",
  "4446476446fe46fff66feeeeeffffff55f55f5ff55544c4cg13/64c74477f77f4fc464g13/4f44444c4f54",
  "fc444f4c56444f4c46ff677f7f676d44454d5ff5fdf4454cf44dfffffffdcfcdce44574f5577g13/dddddd",
  "f4ff54e6f6f7cf4454c454f6fffffffff676g108/6666f6g12/5f44f455f5ffffffffcccdfc6445f4fffff",
  "f4445f4ffffffcddffcf5f4f4ccccff6f66f65557f54444f47ff7f7ffffff55557555f5555f54444454cff",
  "fffffccdcec7555557f555d445f64g13/5f5576676e7ffffff44546fffffff6fff76g110/efeedfccfcdff",
  "dddffcccccfcccfffffffcfdcccefedcdffdddfcfceefffffffcfcdfcfffcccefeeefdfddddcffceccfccf",
  "cffffff6666f6544f4f77f7775f44444444cfffffffcccecc64f54475555d444464fffffffdcddcf5f4444",
  "444c5cfccfc444f74ffffff6ff6666e76675c5665ffffff5f56654c56eg13/6c77657d5ffd5c5665ffffff",
  "cfdffdfcf6754c56e54f56774c56f5fc5ff56ff677eeeeeff544ffd5f55fdf444fc444cfffffffcccccff4",
  "454ff5555fc4546fffffffdfcdfff4f44ff666efdf444fc4446ff555dffff66g109/66f676f5f654ffffff",
  "5ff75467f6g14/64f75475f7fd44f674fffffffdfffcf4f67467f6f74ff65444f67644f6d46ff676g12/5d",
  "f7555fc4444fc4dfffffffccecccffffff7dd55d6ee666ffffffcdcddcfcf4f44cc5e55fc4446eef665cc4",
  "c47ff7f7g108/76ff6f54ff5455ff5f5fff4455ffdfffffffdcffcc74ff4475ff7d5fff64ffffffddffddf",
  "4ff6454ffc55fff4454ff6454ffc4ffffee666677544f55ffffff5f55554444dfffffffeeeeff644f55fff",
  "fffccccfdffffffefeffffff4554444f54f44554444754444df6ff677666f66f4444455f7555f54444444c",
  "fffffffccccfcecdfec75555d4444f4ffffffddddddf4f5445555d54f44444444744544cf7ff7f76f67e65",
  "464c455f5d55f75f5f464cfffffffcceccc64f5c47575ddccfcedg18/4464e54f64d64475e64464c46ff6e",
  "66666ff5446e455f5d55f44c44444cfffffffccccfcffffff7555fd5444e4ffffffddcddcf4f4d4cceccd4",
  "ff4e4ffffff4444c47ff6e6ffffff544f4655ff57dfcfceg12/dddfdf666f6f755f5f444f66ffffffcddfd",
  "ef5ff57544fc76f6ff6446f66555fd7ffff6666ef6654cf4555ff555fcf444fcfcg13/64ef4477ff7f44ef",
  "64g13/4ff4444cff5ffdf55f4cf6444cfe46fff6666f66654c44f55f5555fc44444d4cfffffffcccccc6fd",
  "544g18/cdcddcfcfccc44c4c54fcf4444c464ccfccc6ff66666666677666655f5755f44644444efffffffe",
  "eefee64ff64755f7d444674ffffffcdcdfef4f464444fe5cfecec4444644444e46ff667"]

/-- Packed bitset 46 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask46 : Nat := sunMask% [
  "fffff7fffff7g13/dg23/dfffdddg17/dfff5ffffff7ffff57ffff7dg11/7ff6f67ff6g11/6f6f6feg21/7",
  "g46/eefeg16/76ffffffff7f7g23/dfffff5fff5ff5g10/ddfffffdg14/dfffffeg18/eg16/77g16/effff",
  "df7fffd4g11/dffffdfffff7ffffffdfffff7ffff7feffff6g26/6fff7f4g17/dg27/5f7ffffffffdff5g1",
  "1/dfffff7g117/6f6g11/6fef466g38/dffffffcf7fcffffffcff7fcdff7ffcceffffffffeg18/7ff7ff7f",
  "fdg19/df7g23/dg10/7ffffdfff5fdffffff7ff7fffffffef677f6ffffffff77feef77g14/edddfcff5g15",
  "/dfddfdfffffcfffffffff7f6df55f7g11/6g108/6ff6g16/76ff7ff5g14/efddffffffff4ff5ffffffffd",
  "fdffffff5ffffffff7ff7ffdf5fffefcfff7ff7g23/effecdeg15/ddffdffdffdg48/eg136/efffeg26/eg",
  "22/eg18/effeg11/eg21/cfcg21/dfffffcg17/dfdfdfffffffffdfcfffffdg11/effffff7ffff7ffffff7",
  "f7g21/eg11/5cf7ffffffffdfdffffffffdg19/cdfff7ffff7effeg21/57dg15/dfdfff5ffffecfdg15/cf",
  "dg11/dfffffdfffdfdg127/7fffffffff7ffe7g17/dfffff5ffffceg17/4f7f7ffffffdff7f7ffffffdcg3",
  "4/efedg22/dfffeeg10/dfddg14/dffdg242/76fff7ffffff7f77f77666g14/efeg10/eg19/7g11/7fffff",
  "ff7eeefffeg113/effffeg21/dg14/effdfffdffffccfdg26/cffdffffffffccfcffeffffeffffff76f6f6",
  "ffffffff7ff6ffd4g21/5dffd5cf5ffffffffdfddfdf4f5f4ffffff7ffff7ffffffccdcfffff7fefffffff",
  "6fff6g11/eg18/effffff7ffffeeg21/7ffffff6ffff6g17/eeffff6ffeff7ffffff7fffffffeg17/effff",
  "fffffeg34/7ffffffefefffeffff66ff6fe7eeeg11/6f6g20/dffdg18/dfdffdfcfffcg14/dffdffffffff",
  "f7f6fff6f6ff66f6g12/6444g14/edfffeff7g15/dfddfff4fdf4ffffffdffdfcfffffffcccffefffff"]

/-- Packed bitset 47 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask47 : Nat := sunMask% [
  "g108/7g95/eg20/effffffff7g31/5fff5ff5g11/dg20/dfffffeg53/eg11/6g22/7g12/7ffff7ffffffeg",
  "32/cg56/dg140/eg16/eeg38/dg10/dg12/dfffffcfeg102/5g11/7g22/7fffff77g16/ddffff5g17/ddg2",
  "3/7g122/6ff6g16/7fff7ff5g16/dfffffffff4ff5g10/dg21/df5fffffcffffff7g26/efdg17/dffdffdg",
  "219/eg41/eg137/7f7g33/5g11/dfdg38/7eg25/7g18/dffffffffeffdg182/eg29/cg29/dg50/dg22/dg1",
  "7/ddg272/7f7fffff6eg16/eg30/7g20/efefffeg113/eg26/dg14/eg11/cffdg26/cg11/cffcffeg25/7f",
  "f7ffd4g22/dffddff5ffffffffdfddfdg24/cfdcfffff7g56/eg22/7ffffffeg49/eg17/efffffffffeg43",
  "/efffeg116/7f7g44/7g15/dffdg14/dg13/dfffffffff"]

/-- Packed bitset 48 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask48 : Nat := sunMask% [
  "g108/7fffff7g18/eg70/eeg18/76ffffffff7f7g23/dfffff5fff5ff5g10/ddg20/dfffffeg18/eg16/7g",
  "17/effffff7ffff6g22/7g12/7ffff7feffff6g50/dg38/dffdg11/dg141/dg40/dg17/dg11/dg29/7g65/",
  "7ffffffff5ffffffff7ff7g49/dg59/7g108/7ff6g16/7fff7ff5g16/ddffffffff5ff5g10/dg21/df5fff",
  "ffefff7ff7g46/dffdffdffdg216/eg41/eg130/7ffffffff7g47/dg38/7effeg21/5fdg15/dfdfff5ffff",
  "effdg29/dg139/7g12/eg24/7ffffcg41/dcg37/dg41/dg17/dg242/76g10/7f7ffff667g14/eg32/7g11/",
  "7ffffffffeeefffeg113/eg41/effdfffdffffcffdg26/cffdffffffffddfdffeg25/7ff7ffd5g21/5dffd",
  "7ff7ffffffffdfddfdfff7ffffffff7g11/dddcfffff7fffffffff6fff7g42/eg22/7g249/6f7ff66f7g12",
  "/6667g14/edffffff7g15/dfddg17/dfffffffffcceffefffff"]

/-- Packed bitset 49 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask49 : Nat := sunMask% [
  "g111/6fffffeg15/6g71/efeg17/eg10/7g29/5fff5ff5g10/ddfffffdg20/eg36/7g16/effffdf7fffd4g",
  "16/dfffff7ffffffdfffff7ffff7ffffff6g26/efffffcg56/dg221/dfffffddg31/7g27/7g34/7fffffff",
  "f5ffffffff7ff7g23/7g25/dg21/dfdg17/7fff7g13/7g111/6g16/76fffff5g29/5g10/dffffffdg16/df",
  "ffffcffffff7g23/effeeg17/ddfffffdg219/eg41/eg14/eg21/efeg21/dfffffdg19/dfdg11/dg38/7g2",
  "1/eg11/5cf7g19/dg24/7ffff7g25/77g16/dfdfff5ffffecfdg17/dg17/dg143/7g21/dfffff5ffffceg1",
  "9/7f7g11/7g45/dg22/dg18/dg274/77ff7f6eg27/eg19/7g20/eeefffeg113/eg26/dg14/effffffdffff",
  "ccfdg26/cg11/ccfcffeg25/7ffffff7g29/7g47/7g56/eg22/7ffffffeffff7g23/7g20/eg17/efffffff",
  "ffeg34/7g12/effff7fff6fffffeg11/6f7g83/7fff7f7g37/dg31/df7g11/dfffffffddfffffffff"]

/-- Packed bitset 50 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask50 : Nat := sunMask% [
  "g111/7f7fff6g13/efeg71/efeg16/76g10/7g23/dfffff5ffffff5g10/ddfffffdg185/dg267/dg37/dg2",
  "1/7g43/5g11/7fffffffefffffeg11/eg23/cg21/dfffffffcg11/6g17/6g111/6g16/7ffffff5g16/ddg1",
  "1/5g10/dffffff5g16/5fffffcffffff7g27/eg18/dffdffdg188/eg53/eg21/eg63/dg19/dfdg11/dg38/",
  "7g34/cf7g10/dffffffffdg29/7fffeg23/dg15/dfdfffdfffffcfdg17/dg17/dg133/7g37/5fffffeg19/",
  "7f7g11/7fffffffcg37/dg22/dffffeg13/dg261/7g12/7fffff67g27/eg19/7g21/eeg122/eg39/dfffff",
  "ffffcfdg39/dfdfffffffefffffff7f7f7ffffffff7ff7fff7g29/7g47/7g13/6g65/7g11/6g23/eg101/e",
  "fff7g40/dffdg20/dffdfffffdg14/dffdg15/efeffeefeg13/ecdg19/eg21/dfffffdfcg11/cfffffffec",
  "cffffffff"]

/-- Packed bitset 51 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask51 : Nat := sunMask% [
  "f7f7f7g12/5ffff5d5fdg15/dfdff75f5fdf7f7ffffffffddfdfdfdf5f5fdfdfddff5f57ff5f5fffff77ff",
  "7f77ff7f77e76feffffff7ffff6fe7g15/eefffeff77ff6f77ffffffffeg17/eff6f67ff7f76ff6f6fff6f",
  "6ffffff76f7ffffffff5g24/efdff77f7ff7ff7g11/dfffefdffffffffeffeffcffeff6ff7g123/6f6feff",
  "ffffdffff4g21/dfdfff5fdeg11/cffffffdfff4cffcffcff4f6cff4f4fff6f6fff6g128/5ffffff465g15",
  "/eedfcg18/ddedfffef6fefeeeffdff4fcfff4fe776ffffffffefffeg14/5fffff45cdg14/edcfff77ffff",
  "6fe7g15/df4ffffffffcffeffffc5ffffffff6ff6fff7fff6fffffeffffffdffffcg18/ecfffcfdg16/ddf",
  "ffffffffceeg10/cg16/6g108/7ff6g14/5f4fffdff5g26/7ff7ffffffffdfdffffff4ffdfcefffff6ffdf",
  "5fff7f66fffff7g22/dffdcg19/ddfdffddfdeg20/dffeefeffffffffcffeg127/eg17/eeg17/eg11/eg11",
  "/effffefffefeeffeg17/efeg115/efef7fefeg10/5ffdfcg17/effffff7fffff7g11/dg11/defffffef7f",
  "fdg12/ef7ffffffffeeffffffffdfffffccfdg21/dddffeg13/effffcfcfffeeeffdffcffcfccg122/77f7",
  "f7fff7feffffff5ffffcg18/efffff77f7ff67f7fffffffffdfffcfdf7f5effffffff6f46ff6f6f7f6f67f",
  "f6f6g18/dffffddff5g20/7ff7ff7ff7ffffffffedfdfdffffffcefdfddffdf5fffff77ffff77g221/66f6",
  "f776g10/5ffff54445g14/eecffdffffffffefffffffffefeffffff4f5cffdfdcff4fd5ff5f56f67ffeffe",
  "fffefffefeeefeffffffffdffcfcg17/cfffcfdddfdffeg10/dddfdfcfffcfdfffdffffffffccfcfffefff",
  "fffffeff7f6g12/df7ff5g18/eefdfffd75fdeg23/ccecffcff4f74f75f6ffffff6ff6f6fefeff7e66feff",
  "ffffff6ff67ee7g22/77ff7fe7g10/effefef6fffeeefffff6f6ffffff7f66f6fff6fefffffff66ffeffff",
  "ffffeffeg18/eeefff755fffe76fffffffffeffffefdfff7fecffffffff6effff6777ff7fffffeeffffeg1",
  "7/eg30/eg40/eeffffeeffffe77f7f77g11/5fffff55d7g16/dffdg18/dddffdfdfffdfddffdfffff7ffdf",
  "fdffffff7fffffeefffeffeefeg12/cccdg14/ecfffcfdfffdefefffffffffefeffeffffffcccffdfffcfc",
  "dfccfdefeefeeffeff"]

/-- Packed bitset 52 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask52 : Nat := sunMask% [
  "g18/5ffff7fdg17/dfffffdfffdg19/dg16/7g22/77g16/6feg28/eg41/6g10/7g18/5g38/7g11/dfffffd",
  "g14/dfffffeg142/6g23/dfffffdg23/4ffffffcff7g11/7fffff7g135/467g16/effcg18/dg17/dff7fff",
  "ff7fff76g27/7fffff7ffdg15/dg29/dfdg17/5ffffffff7ff7fffffff6fffffeg11/eg18/eefffeg59/6g",
  "108/7ff6g16/7fffdff5g29/7ffffffffdfdffffff5g11/7ffdf5fff7f66g28/dfffeg19/dffdffdffdeg1",
  "84/eg30/eg22/eg21/eg117/efeg16/5g22/eg24/dg88/dddffeg18/cg13/dg146/dg30/7ffffeg40/7f7g",
  "34/dffdg41/dg14/dffdffffffff7fffff7g227/76g10/7ffff77667g14/eeg31/7g11/7fffffff76f67ff",
  "eg113/effffeg36/eg41/eg17/effffeg20/7ff6fef7g22/7ffffff7g17/7g20/7f76fffff7fefffffff7f",
  "ffeg11/eg19/efffff75fffeg22/7g29/eg217/efffeffeffeg12/ceedg14/eefffefffffdg33/dg11/eff",
  "efffff"]

/-- Packed bitset 53 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask53 : Nat := sunMask% [
  "fff7g14/dffff5g27/5fffff7ffffffffdffdfdfff7g11/7fffff5g11/7f7fffffffeg15/7feg28/eg11/e",
  "g28/7eg10/6fffffffeg10/dg24/eg25/dfffefdg11/effdffeg129/7g45/deg11/cffffffdfff4fffffff",
  "ff6g17/6g128/dffffffdeg16/eeffdg18/dffdg17/dfdfff4fff76g34/dg17/dg29/dfdg17/5g11/7fff7",
  "fff6g17/cg18/eefffefdg16/dg40/6g111/6g16/6g36/7ffffffffdfdg18/6ffdf5fffff67g52/dffdffd",
  "dfdeg20/dg14/dffeg146/eg17/eg11/eg11/effffefffffeg21/eg117/efefffeg12/5ffffdg17/eg24/d",
  "g18/eg17/eg10/efffffffffdg30/dddffeg13/effffdfcg11/dg146/dffffeg18/eg44/efffffef6f7feg",
  "26/dffffdg42/effdg17/df5fffff7g228/effeg14/dffff5efcg15/efcffdffffffffefffffffffefefff",
  "fff4f5fffffffff4fddff5f5ef67fffffffffefffffeg15/dfeg17/efffdfffdfdg15/dfdfefffdg15/efd",
  "fffeffffffffeff7feg14/7ff7g63/ef7g15/ef6g20/6ff6feeg23/7fffffeg18/eg11/ef7ffffffff66ff",
  "fff6feffffffffeg11/eg21/eeeffff5g16/effffffdg358/"]

/-- Packed bitset 54 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask54 : Nat := sunMask% [
  "g111/7fffff6g13/efeg17/eg55/eg77/dfffffdg187/dfffffdg23/4g15/ef4g145/dg43/dg17/dfdfffd",
  "g17/eg21/5g17/dfffff7g43/5g11/7fffffff6fffffeg11/cg19/cfffcg29/cg29/6g111/6g16/4g36/7g",
  "10/dffffff5g11/7ffffdfffffeefffff7g22/dffdg20/dffdffdg42/eg127/eg71/eg21/eg136/5g22/eg",
  "24/dg64/cg23/dg25/dg11/dfffffcg127/7fff7g39/7g25/7f7fffffffff7f7g105/dg243/7g18/6g48/7",
  "g11/7fffffff7ffeg122/eg17/dg29/dg33/dfffffdg13/efffefffff6feffffffff7ff6feg24/7g24/7g1",
  "1/7f7fffffffffefffff7feffffffff7g41/5g62/eg101/efff7f7g19/5dg41/dg23/dg20/effeefeg13/e",
  "cg16/efffeg39/dfcffccffffeeffffffff"]

/-- Packed bitset 55 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask55 : Nat := sunMask% [
  "fffff7g17/5fdg17/dfffff5fffff7g15/dfffff5g11/dfffff7g11/7ffffffff76g15/eg17/effffff77f",
  "ffff7g29/efefffffffff6f6fff6f6fffffffeg35/eg25/dfffffdg11/eg181/dg23/4g11/efffff4g145/",
  "deg16/eeg24/dfffff6g11/dfdfff5fff7eg12/eg21/dg17/dfffff7fffffff7g17/4g11/efffffdg11/7f",
  "ffffff6g17/cg53/cg29/6g111/6g16/4g36/7g10/dffffff7g11/6ffffdfffff67fffff7g22/dg23/dfff",
  "ffdffdg39/eg127/eg69/efeg21/efeg117/efffefeg10/5ffffdg17/effffff7g17/dg88/dg25/cg11/cf",
  "fffecg125/7f7g17/dg27/7fffff7g17/7f5fffffffff6fffff6f7f7f6f7fff6f7g327/eg22/eg48/6f7ff",
  "fffffff6fffff7f7ff67fffffeg221/effff66g10/6ff6ffeg24/7g23/6g11/6fefffffffff6f6fff6feff",
  "ffffff6g34/eeffffd7g47/7g14/eg17/eg71/efffffefffffefff7g22/dg41/dg147/"]

/-- Packed bitset 56 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask56 : Nat := sunMask% [
  "g111/6f7fff6eeg10/eef6ffeg14/ef7g33/7f7fffffff7fffffffefefeg14/5c5g35/dfff5f7ffffdg10/",
  "ddfffffddfffdddg15/dg19/edfffffdfffffff7g17/7ff6dffff7dffff6g12/dfffff7f7fffdffffeff6f",
  "f77g25/dfffffffe7g22/dg30/effffdeffffffff5ff6g21/d46g10/6fffffecg21/dffffffdeg16/d4fff",
  "feefffffcfffd46fffdfdg16/ddffffffdfffffffffdg41/dg21/dfdfffdfffdfffffffffefffffffffdff",
  "dffff7fff7ccg16/cfcff7ff7fffffeg16/76g11/cfffc5eg18/efffffcfffffffff6feg23/cg21/dfffff",
  "fdcfffef7fffff6g128/76feg14/66fefff7g19/efffffffff5g10/dffffff5ffffcg17/ccg29/efefeffc",
  "g14/ddfffffdfdg23/dg14/efeeg130/dg12/effffceg16/deg11/eg10/dfffffdfffffeg17/cg10/76g16",
  "/7666ffdedg14/5f54cf55f5dfdf56g16/545fddec5fffffff75f74g32/7f7ffff6g15/e777ffd5ffdfcf7",
  "g10/dffffffffdfcg31/efffffffffdg11/eecdg14/efffffdffdffcfdg17/ddfffeeg11/cfffdfddg120/",
  "7fff7d7fffffffff7g21/5ffdg28/7f7g10/d7g46/dg20/ddfdffeffeg10/dg18/cffeffeg131/dcfdffdf",
  "ffffeeffffdg17/effdfffdg17/dffffecffffcdfffffcfcffecfdffddg14/6g11/77ffffe6g15/eff7fff",
  "fffffeg19/77g11/7fffff7ffeeeg121/eg10/dffffffffefceg14/efdccffffddfcfdeg20/eecedfffffe",
  "fcfdeefcfcdcg15/7g10/7ffffff7g88/eff6g32/efffffdg17/dffffffff7ffcff7fffff6fffffeffdg13",
  "/76ffff67g10/66ffffeg17/eeffff7g23/effffff7ffff77ffff67fffffefffffffff776ffcefffdffddf",
  "ff676ffd7dg16/7fcg20/dffdffffccfcc6c5ffff64f4cf64fcffdcfffffffff6f6fff6f6g57/dfffffdf4",
  "fffffdfffffdfff4fffffcfcffffff"]

/-- Packed bitset 57 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask57 : Nat := sunMask% [
  "g111/6f7fffeg35/7g53/eg17/eg40/5ffffffdg10/ddfffffdg22/dg34/7g17/7fffdfffffdg17/dfffff",
  "7g51/eg69/dg151/dg41/dg21/dfdfffdg13/eg17/7g27/7g25/7g53/7g25/dg21/dfffffffdg11/7g129/",
  "6g23/7g29/5g17/5g22/ccg29/efffeg17/ddfffffdg276/eg23/eg15/dfdfdfdfffffdg19/dfdg50/7g23",
  "/77fffffffffcf7g19/dg55/eeg22/dfffffcg41/dg139/7g21/dg33/7g11/7g67/ddg18/dg274/77ffffe",
  "g28/eg19/7g21/eeg142/efcg27/cfdg33/dfdfffcfcg28/7ffffff7g157/7g35/7g17/7g65/7g21/7f7ff",
  "feg11/6f7ffd7g19/dg20/dffdfffffdg14/cffdg87/df5g11/dg18/"]

/-- Packed bitset 58 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask58 : Nat := sunMask% [
  "g117/efeg11/efeg71/efefeg56/5ffffffdg10/ddfffffdg22/dg138/eg69/5g151/dg41/dg23/dfffdff",
  "fdfffffffffeg23/dg21/7g25/7g17/5g19/efffffeg11/eg45/dfffffffcg11/6g129/6g16/6efefff7g2",
  "9/5g17/5g22/ccg29/efefeg17/ddfffffdg42/eg149/dg41/dfffffdg23/dg11/7g51/dg19/5fdg13/7ff",
  "fdg32/7g23/7g10/cf7g10/dg42/eg21/efdg21/dfffffcfdg17/dg17/cfffdfdg121/7g69/7f7g11/7g68",
  "/dffffeg13/dg262/eg17/e7g47/7g22/eg122/eg47/dfcfdg31/efdfdfefcfcfcg26/7ffffff7g130/dg1",
  "7/dg29/dg14/6g17/6g65/7g11/efffffffff7f7g20/d7g40/dffdfffffdg14/dffdg15/efefffefeg63/d",
  "fcg11/dfffffffffcfcffffff"]

/-- Packed bitset 59 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask59 : Nat := sunMask% [
  "g117/6fefffffffffefefeg17/eg13/7eg29/eefffffffff6e6ffffffff7effff7f7g32/edfdff75f7g15/",
  "ddfffffddg21/7eg120/77g11/dg28/7ffffffdg22/e4ffffefffff6ef4fff4ffffe7g10/7efff67efff7f",
  "dfffefeffffcg17/5ffff7fdfff76g12/dfffc4cfffeffffffcffff46effffeeg23/dg28/dg20/dfdfdg16",
  "/ddfffdg16/eeg11/dfffffffff7cg16/dcffff7f77ffff7eg16/44g14/dc5fffff7g11/efefffefefffff",
  "ffffefcg27/7g15/dfdffffffdcfffefffffffeg129/efeg14/cefcg20/eg30/cfcffeg11/dffdfffefeg2",
  "6/defcfeffcg14/ddfffffdfdfffffeg23/effffffffcdeeg123/efeeffeefffffdfdg10/eg15/efefffdf",
  "ffffffefffffffffdffdfffcfcffeeefffdffdffffffffeefeffffffff77ffff7f7ffffff7ff5ff5f75fdg",
  "17/5ff7777ff7f77ffffffffdfffffff555g13/55f75g15/6g16/5fffff7g16/e7f7fff7ffffff7g10/dff",
  "fffff7g14/e7g17/eeg17/efffeg32/eg16/eefffeeefffefeffffeeg124/6f7fff6g13/dg25/5f7fdfff7",
  "g17/7f5g19/7f7f7g32/dg31/effffffffddg11/efefffeffefeefeeg236/6g17/6g16/7ff7g28/677ffff",
  "ffff6f7fff7e77ff66g12/eeg15/efcfeffcg14/cffefffffddg13/dfdfdg17/cfcfcfcfffeg13/6ffeffe",
  "g11/5g19/6ffefffffddg26/eeefffeffef4ffe6g14/76ffff76fffff7ffff7g29/77g23/6fffffeffffff",
  "eg10/6eg15/6g35/6f6fff5f7fffffeg17/5fffefefff6fffffefffff7g14/eg17/effffeg14/effeg29/e",
  "g14/effeffffffefffffffff7f7ffeffffff5f7fffefff6dfcg17/6g20/dddfffffccfffeeefffcf4ff4cf",
  "67fffeeg115/"]

/-- Packed bitset 60 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask60 : Nat := sunMask% [
  "g117/6feg11/efeg17/eg55/efeg14/7g41/5g17/ddfffffdg157/dg35/dg23/4g11/ef5fff4g137/dg51/",
  "dg19/dfffdg17/eg21/7g17/dfffff7g25/7g17/5g19/efffefeg11/cg53/cfffefffffffeg129/eg16/cg",
  "23/eg30/dffffeg11/dffffffeg28/dffdg20/dfffffdg40/efeg197/dfffffeg17/eg11/7ffff7g11/5ff",
  "5ffdg23/7ffffff7g17/5fdg14/5ff5g32/5g22/e7fffff7ffffff7g10/dg42/eg21/eg54/eeg11/eg127/",
  "7fff7g39/5fffffff7g17/7f7g98/dg11/eg10/eeg239/6g17/eg48/7g22/eg140/dg29/dg37/dg25/7g10",
  "/7g29/7g24/7g40/6g35/6fffff7g29/eg32/eg17/eg77/efffffffff7f7g20/dg41/dg22/5dff7g120/"]

/-- Packed bitset 61 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask61 : Nat := sunMask% [
  "g117/6g15/eg17/eg133/dfffffdg145/7g11/dg35/dg23/4g11/efcfff4g137/dg49/dfdg19/dfffdg39/",
  "7dg16/dg13/7g17/6g15/dfdg17/efeg17/cg27/7g15/dfffffffffcfffefffffffeg129/eg16/dg54/cg1",
  "6/dg35/dg23/dfffffdg40/efeg127/eg65/dfffefefffeg160/7g16/e7fffff7g17/dg22/eg41/eg49/ef",
  "fffeeffffeffffffeg125/7f7fff7g13/dg25/df7fdfff7g17/7f5g23/7g32/dg40/ddg11/efffffeffefe",
  "fffeg236/6g17/6g16/7g31/7f7ffffffffeffffffef7ff6g14/eg17/cfeg17/cfffffffffdg15/dfdg17/",
  "cfffefcg128/77g10/7g30/7g23/7g40/6g35/efffff7g35/6g11/7g120/7g22/dg40/ddg147/"]

/-- Packed bitset 62 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask62 : Nat := sunMask% [
  "g117/6g15/eg17/eg74/7g58/dfffffdg157/dg28/7g30/4g10/7ffcfff4g21/eg18/cg46/ccffffefffff",
  "fdffffdg31/dg28/dg20/dfffdg16/dg34/dfffffffff7dg16/dfffffff7fffff7eg16/64g16/dg37/dg27",
  "/7g15/dffffffffdffffeg154/dffcg51/cfcg14/dffdfffffeg29/cg20/dfffffdfdfffffeg23/effffff",
  "ffedfeg129/eeg34/efffffdg24/effffeeffffdg49/dg17/dg20/dfffffffdddg17/dg55/e7f7fff7g17/",
  "dfffffff7g56/eg32/eg16/eefffeeefffefffffffeg130/6g13/dg25/df7fdfff7g17/7f5g56/dg31/eff",
  "ffffffddg13/effffffffeffeeg236/eg17/eg59/eg11/eg32/cfeffcg14/cffefffffddg13/dfffdg23/c",
  "g128/77fffff7ffff7g29/77g64/eg35/6f6fff7f7g23/5fffffefffeg11/7g37/eg17/eg47/eg28/dg10/",
  "dg59/dg129/"]

/-- Packed bitset 63 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask63 : Nat := sunMask% [
  "f50086f505fdff0084f51fb5f50f96g13/58f85f5048ff722f6ffff8ffdc88cfd57f5ff888cff40d4fd808",
  "4f52ccff58085fc001ffc440dff0104fccfe5fc0ff6fffffffc0004fc8f84fc0026ff2266ff1f15fc0f04f",
  "f322fff888effc8ecfc0024fd240efcf004f5f8bffcfd2fffff2ff4g17/cf82ff4ff3ffff86g11/aff4f82",
  "ffcf8affff8bffffaeffcfafffffc6ff4ff2ff6fff6f6ffefffff66f6ffe6f6ff66g10/6ef6fff6f6ff6ff",
  "fff66ffffeef6ff6efeff67ffffeeffff66feff66f7ff66f6ff6ff44f44f44f4dff4f44f55g16/c6ff6f5d",
  "f57fecfccf76f66ff4f44ff5f44fc5f45ffcfccff4ff4fccff4fdefcef4cf44fffc8ffffc8ffff88fffffa",
  "fffff8g10/88fffff8ffff8fffffbffffff8ffff88ffff88ffff8fffff8fffff98ffffd8ffffccg15/3f05",
  "f42faff42f07fffffffc2687f6af85f43405f727ffff2f05f4b405fc7405ffae8dffeccdff2415f52c07f4",
  "af05f448f4fc8ccdff004ff50fe4f40f46fffffffff144f48fc6f52444ff2266ff0f44f60044fc1045ff88",
  "ecff4844fcf146fffffff59155f45444f6666fff6444f64fe4f4ff4efffffffcf464f5df55f5555fffffff",
  "ff5f55f5d555ff5645ffccccffe6e6fffffffdedcef5d555f42f44fc9f8dff0f14f40fa4f40f26fffffffd",
  "1f1df48f84f4ff04f72fe6ff8f84f60f06fd1f05ff9f9dff4f44ff1f15f72f26fffffff418f4g11/4ff1ff",
  "4f41ff7fffffffd18f4f6fff4f419f4f7faf6ff1ff4f418f4fffeffff9afcff58f4ff9ff5ff3cfef4d9f4f",
  "680f4f684fdff8044f68fag14/ec804f6cf04f68004f7aa66ff8f04f6c444ff9125ff888cffc844fe810ff",
  "7a426f68404ff8fccffafefff8fccff2fe6ff0fcfffffffff0f56ffff4cff2f66ff2f66ff8ffcff1f44ff1",
  "f45ffafefff4f46ff0f54ff2fffff8f45f40004f4040dff0f04fffffff40f06fffffffe23a6f48f04f4000",
  "4f73266ff0f04f40204fc1015ff8c8cff6666fc0f04f52416f48004fd400ff4040fff010ffc8faff42f0ff",
  "ffffffe000ffdff1ff4f40fff337fff8f8ff40f0ffc745fffaaafff404ffc0f2ff5f40ff6e44ff4000ff40",
  "40fff8cfff44faff40f0ffffffffe000ff6af2ff6222fff22efff0f0ff4444ffc104fffdcffff604ffc0f0",
  "ff5ff5ff4840ffffffffc8cadff999dfd9facg19/ebfaffc888cffffffff8f9dfc888cfcf88dffa8acffc8",
  "ccfc88ccfdfcfffebbaef7733ff7373fff333ff73fb7f73f3fffffffff333ff7ff77fffffff73377ff3f37",
  "f73337ff3337fffffffffbfffffffff73777f7b337f400c4f5244dfffffff42fe4f44f46ffffffff9155ff",
  "8f44fc0244f72266ffaf5ffffffffd1155ff88ffff66e6fc0046f52446f48044g16/64f40fa4f51f37ffff",
  "fffe6666ff8f24f48024f72266ff0f24f400f4fc1025ff88acff4274fc1024f56426f59425feaabef6262f",
  "ff222ffe3fb6f62f26fffffffe2226f6af26f666e6f7f276ff2f27f63226fe3227ffaaaeff62f6fe2226f7",
  "2636f6e266g109/60004f5040dg10/a4f50f1ffffffffe2226f49f15fffffff72266ff0f04f4f6c4fc3005",
  "ff898cff4044fc0004fd246ff49004fcf88cfefebffffcccfcffecfcff8efffffffcf88cfcff8efdf99dff",
  "faffffff8cfff99cfcffcdfff8cdfffffefcfaccfdfc9ffef88cf42004ffffffff3117f53ff5ff2f06ffff",
  "fffc20f4ffffffff2c04f72a67ff2f05f42204fc7005ffa8acff6a67fc2246fffffff4f204ff6667ff26ff",
  "ff2226ff2fb6ff6f66ffffffff2a26ffaf26ff2226ff2af6ff3f37ff6666ffbaafffaaafff6266ff3337ff",
  "f626ffa236f4f0fff5f40ffff55ff4ffaff4ff2ffffffffcf00ff4ff0ff5f02ff7f26fffff0ff4f00ffcf8",
  "0ffff8affff24ffcf20ff5fc0ff4f08ff4f01cf4f44dfff66ef4ffacf6ff0efffffffef3fef4ff0cf4f32c",
  "f7f26fffff1df5f11ffcf0fdfffa8cfff0fcfcf00cf5f40ef4f00cf604fff405ffff11fff42fffff0g10/c",
  "00fff6fffff622fff72fffff2ffff400g10/88ffff40fffe62fffdfcfff480g110/"]

/-- Packed bitset 64 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask64 : Nat := sunMask% [
  "f50084f505fdff0084f51fb5f50f96g13/58f85f5008ff722f6ffff8ffd888cfd55f5ff888cff40d4fd008",
  "4f5248ff58085fc001ffc040dff0104fc4fe5fc0ff6fffffffc0004fc8f04fc0004ff2266ff1f15fc0f04f",
  "f322fff888cffc8ccfc0004fd2406fcf004f5f83ff4fd2fffff2ff4g17/cf82ff4ff3ffff82g11/2ff4f82",
  "ffcf82ffff8bffff8effcf8fffffc6ff4ff2ff6fff6f6ff6fffff66f6ffe6f6ff66g10/66f6ff76f6ff6ff",
  "fff66ffffeef6ff66feff67ffffeeffff66feff66f7ff66f6ff67f44f44f44f4dff4f44f55g16/c4ff4f5d",
  "f55fccfccf76f66ff4f44ff5f44fc5f45ffcfccff4ff4fc4ff4fdefcef4cf44fff88ffffc8ffff88fffffa",
  "fffff8g10/88fffff8ffff8fffffbffffff8ffff88ffff88ffff8fffff8fffff98ffffd8ffffccg15/3f05",
  "f42faff42f07fffffffc2405f4af05f43405f727ffff2f05f43405fc3405ffac8dffeccdff2415f52407f4",
  "af05f400f4fc8ccdff004ff50fe4f40f46fffffffff144f48f44f50044ff2266ff0f44f40044fc1045ff88",
  "ccff4044fcf146fffffff59155f45444f6666fff4444f44fe4f4ff46fffffffcf444f5df55f5555fffffff",
  "ff5f55f55555ff5445ffccccff6666fffffffdedcef5d555f40f04fc9f8dff0f14f40fa4f40f06fffffffd",
  "1f15f48f04f4ff04f72f66ff0f04f40f04fd1f05ff9f9dff4f44ff1f15f72f26fffffff418f4g11/4ff1ff",
  "4f41ff7fffffffd18f4f4fff4f419f4f7faf6ff1ff4f418f4fffaf7ff98fcff58f4ff1ff5ff3cf6f499f4f",
  "680f4f684fdff8004f68fag14/e8004f68f04f68004f7a266ff8f04f6c444ff9105ff888cffc044fe810ff",
  "7a406f68004ff8fccffafefff8fccff2fe6ff0f4fffffffff0f54ffff44ff2f66ff2f66ff8ffcff1f44ff1",
  "f45ffafefff4f44ff0f54ff2fffff8f45f40004f4040dff0f04fffffff40f06fffffffe2326f48f04f4000",
  "4f73266ff0f04f40004fc1015ff888cff6266fc0f04f52416f48004f5000ff4040fff010ffc8faff40f0ff",
  "ffffffc000ff5ff1ff4f00fff337fff8f8ff40f0ffc545fffaaafff404ffc0f0ff5f40ff4c44ff4000ff40",
  "40fff88fff40faff40f0ffffffffc000ff6af2ff6222fff226fff0f0ff4444ffc100fffdcffff404ffc0f0",
  "ff53f1ff4800ffffffffc8c8dff999dfd9facg19/ebfaffc888cffffffff8f9dfc888cfcf88dff888cffc8",
  "ccfc888cfdbcfffebbaef73337f7373fff3337f73fb7f73f3fffffffff3337f7ff77fffffff73377ff3f37",
  "f73337ff3337fffffffffbfffffffff73737f7b337f40044f5044dfffffff40fe4f44f46ffffffff1155ff",
  "8f44f40044f72266ff0f5ffffffffd1155ff88ffff6266fc0046f52446f48044g16/64f40fa4f51f37ffff",
  "fffe6666ff8f24f40024f72266ff0f24f400f4fc1025ff88acff4074fc1024f52426f59025feaabef6262f",
  "ff222ff63fb6f62f26fffffffe2226f6af26f66666f7f276ff2f27f63226fe3227ffaaaeff62f6fe2226f7",
  "2636f6a226g109/40004f5040dg10/a4f50f1ffffffffe2226f49f15fffffff72266ff0f04f4f444fc1005",
  "ff898cff4044fc0004f5240ff49004fcf88cfefebffffcccfcffacfcff8efffffffcf88cfcff8cfdf99dff",
  "faffffff8cfff99cfcff8dfff88dfffffefcf88cfdfc9ffcf88cf42004ffffffff3115f53fb5ff2f06ffff",
  "fffc20f4ffffffff2004f72267ff2f05f42004fc3005ffa88cff6267fc2006fffffff4f004ff6667ff26ff",
  "ff2226ff2fb6ff6f66ffffffff2226ffaf26ff2226ff22f6ff3f37ff6666ffbaafffaaafff6266ff3337ff",
  "f626ffa236f4f0fff5f40ffff55ff4ffaff4ff0ffffffffcf00ff4ff0ff5f00ff7f26fffff0ff4f00ffcf0",
  "0ffff88ffff04ffcf00ff5f40ff4f00ff4f01cf4f44dfff66ef4ffacf4ff0efffffffef3fef4ff0cf4f10c",
  "f7f26fffff1df5f11ffcf0fdfff88cfff0fcfcf00cf5f40ef4f00cf400fff405ffff11fff40fffff0g10/c",
  "00fff6fffff622fff72fffff0ffff400g10/88ffff40fffe22fffdfcfff480g110/"]

/-- Packed bitset 65 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask65 : Nat := sunMask% [
  "f5f6f6fffffffff7f5f5fff5fdg17/dfffdf5f6fff7f6g15/df7f5fffffffff6f5fff6f4fffffffff6f5ff",
  "fffffe66fffff7f7feeff7feeg16/eeffefe67feff66g10/eg17/eefffef6feff66fefff6f6fffffffeg11",
  "/6g23/efffffffeg21/eg13/efffefefffffeg121/cf7fffffffffdg25/dfffffefffcf7g15/cfcfff5g11",
  "/5fefffcg11/5g125/5f4effffceg16/eeffdg32/efffffeffdfff6f5f76ef7ffeff5g19/75ff7ffcg17/c",
  "ffff76fffffeg20/7ffefffff4ff7fffff7g11/7f6fff4g13/6fff4fffffeg17/dfdg27/5g23/efffff5g1",
  "11/eg16/5g29/5g17/dg17/7eg10/7fffffdffff7f6fcf7e6fffff7fdg25/ecffcf6c6fcf7eeg17/7fdffe",
  "fffffcffdfef7fff7eeffffc6feg109/5fff4f766g15/ddffeg13/ddffff756fff77g11/dffcfdf6f5ffef",
  "ffff66f7fffffff766f7ffc6g111/efefff66efffffffff44ffffceg16/eeg11/eeg10/cg17/6efffeg12/",
  "ceg10/eefffffffdfddffcg25/ccefcg14/effefcfefdffefffffcffdfefefcfffefffffffeg109/6f6f4f",
  "f6g10/66ff6g20/cffcfe66fef766g15/df7f5ffefffff66f7fef6f6ff66f6ffcff4g17/5f4fff5g27/7ff",
  "f7f6g13/dg15/ef5fef6f7f7f6f7fffefdg219/6f4ff6g14/4ffcg17/dffdffffffff66g13/cfff6f5ffef",
  "ffffc6fdfff6f4ff66ffffdefcfcfffcfefefffffffffcfffcfcfffeg13/cfffefdfffdfffeg13/cfcfffd",
  "g13/efefcfffefffffffdg111/6f7ff6efffff7f7ff6ff6ffeg24/efeffeeg10/effefffeffffefffff76f",
  "7fffffffff6f6ffe6fef5f6fffffefffff7fffefffffcg23/5f6g21/dg13/6fffffffff7fefffffeg326/"]

/-- Packed bitset 66 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask66 : Nat := sunMask% [
  "f7g17/7fff5g33/7g17/7f7fffffffff7fdfffffdfffffffff7f7fffffffeg11/efff7g19/efffefffffff",
  "ff6g29/efffefefefff6fffff6f6fffffffeg11/6g23/eg29/eg13/efffefefffffeg123/7g69/5g11/7ff",
  "fffcg139/cfffffdg17/efffdg41/dfff6f5g11/7g19/7ffffffdg17/dg41/dg22/6fff6g13/6fffcfffff",
  "eg77/7g176/dg18/eg63/edffdg27/7g15/ef7fff7fffffff6g139/eg41/eg27/efffffeg111/efffffeg1",
  "1/cfffffcg17/eg13/eg10/dg18/efffeg13/eg21/dg53/dfeg10/dg12/eg117/7fff7g41/efffffffffeg",
  "29/ef7fffef6fffefffffff6g19/efff7g47/dg15/ef5fefff7g231/7f6g17/4ffdg17/dffdfffffffff6g",
  "13/cfff6fdffffffffdefdfff6f4fff7fffffffefefffefeg11/cfffcfcg17/cfffefffffffffeg13/dfcf",
  "ffdg13/efefcg143/7g33/eg13/efffeg11/ef7fffffffff6fffff6feg19/eg53/dg358/"]

/-- Packed bitset 67 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask67 : Nat := sunMask% [
  "f7fff6fffffffff7f7fffff7g33/eg17/7f7fffffffff7f7fffefefffffffffeg17/7g99/eg35/eg49/eff",
  "fffeg121/cg71/5g11/5fffffcg137/5fdfffffdg63/dfff6f5fffefffffffdg23/7g20/dg32/7g11/7fff",
  "ff7g13/6fff4g17/4fffffeg77/dg212/dffff7f7fcf7fffffff7fdg25/edffefffffffffeg17/7fdg13/e",
  "f7fff7feffffdefeg115/7g21/eg57/7g11/7fffffeg111/efffff6g11/cfffffcg17/eg13/eg33/eg12/d",
  "eg75/dfeg17/efffffeg160/dg28/dg30/dg20/5feg69/5fefefff7fffffffeg221/7f7g17/7g33/eg17/7",
  "g17/efffff7fffffefffcfffffeg11/cfffffcg17/cg13/eg15/cg19/eg179/eg41/efffffefef7f7g11/7",
  "fffffffffeg79/eg326/"]

/-- Packed bitset 68 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask68 : Nat := sunMask% [
  "fff7f6g11/5fdfff5fdg17/dfffff5fffff7f7g15/df7f5fffffffff7fdfff7f7g21/6fffffffffefffffe",
  "g17/efffefffffffff7g29/efffff7fffff6g27/eg23/eg43/efffffeg127/eg11/dg35/dg19/dfff5g13/",
  "efffcg137/5fcfffffdg17/eg45/dfff7f7f7g36/dg22/7g36/dg26/6g13/efffcg25/dg27/dg141/eg16/",
  "dg47/dg18/eg63/edffeffdffdg37/eg129/eg20/dffeg14/dfffffdg17/dffdfffeg143/efffffeffffff",
  "fffdfffffdg17/eg24/dg18/efffeg25/eg63/efeg17/efffffeg119/6f7g45/7fffff7g15/df7f5ffffff",
  "fff6fffff6f7fff6f7g57/7fffff7g13/dg17/dfefffffff7f7g225/efeg20/dg48/7f5ffffffffd6fdfff",
  "6fffff6g13/efffefffffffffdfffcfdg17/dfffefdfffdg17/dfdfffdg15/efcfffeg119/6fffffefffff",
  "7f7fffff6g51/eg11/6g11/6f6g55/dg23/dg358/"]

/-- Packed bitset 69 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask69 : Nat := sunMask% [
  "fffff6g11/7fffff7g33/6g17/7f7fffffffff7fffffefeg20/77g46/77g35/7g57/eg49/eg127/eg49/7g",
  "21/5g13/efffcg137/5fdfffffdg67/7f5g125/6g17/4g53/7g23/eg134/7g130/edffefffffffffeg19/d",
  "g13/eg133/6g19/eg45/eg11/7g129/efffffffefffffffffcfffffcg17/eg13/eg59/eg13/eg51/eg17/e",
  "feg123/7f6ff7g11/7ff7g23/efffffffff7g15/df7f5fffffffff7fffff7f6fffff6g63/6g33/eg276/dg",
  "12/eg19/dg39/efffffffffdfffcfdfffeg13/dfffefffffffffeg15/dfffdg17/cg123/7ffff7eg10/7ff",
  "7g33/eg29/7g13/6fffffff7f7g11/7fffffffffeg47/dg358/"]

/-- Packed bitset 70 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask70 : Nat := sunMask% [
  "fffff6fff7fffffff6g11/eg27/eg17/7f7fffefffff7fffffefeg21/7ffff57fffdfffdg15/7fffddg11/",
  "7fffff5ffdg14/dg22/dfffdfffffffeg35/eg31/efffffeg11/efffffefffeg117/cff7fffff5g40/7fff",
  "fff7ffeg11/5g13/efffcfffffffddffdg122/7ff7fd7ffffdg11/d7g16/77fffff7g30/7f7g13/6fffffe",
  "ffffff5fffff7ff7fffffeg13/edg11/7fffff5g10/efff7ffdg10/efff6ffffffffdffff4fff4ff7g11/7",
  "ff4fffffeg14/dg20/dg11/7ffdg20/effdffdfcfffcffffffffdffcfdfffdfefffeg13/cfffeg25/dfffd",
  "ffdffdg11/dfffffefffffff5g18/7ffffcg11/d5g16/7g24/deg27/6f7fcf7ffffffd7fcfeg18/dffffed",
  "ffefffffff7feffffdffdfffffffff7fdfffefffffffffef7fff7fefeffdefefffffcffffffffdffcfffff",
  "effdg11/dg23/dffeg11/dg17/cffffffffdffff5fffff6f6g15/dg11/efffffcg21/cfffffffcfeg11/7f",
  "ffefffcf7f7fffdfeg111/cfffff6feffffdffffcfffffcg11/e7eg17/effff7g17/deg21/cdeg11/effff",
  "dffdfffffcg38/dg10/dfefdg15/efcfffefffffffef7f7fff7f7g10/7ff7g51/7f7g21/7f7g14/7g11/7f",
  "fffddg11/dfffffdg28/dg29/ddg20/5fcg17/efeg25/dfffffffefffffffefdfff7fffefefdf7f6fffdfe",
  "fffffffef676fffffffffefff6g14/77g15/7feffff7g10/efeg11/7fffef6f6f7f6f7fffeg219/efffffe",
  "fefffffffffefffcfffffefffffffefffffefffefffffffffefffffffdfffffffefffdg15/efcfffffffef",
  "ffcg117/efffffffeg21/efffffffefffffffffeg23/eg17/efefffefef4f7g11/7fffffffffcg11/effff",
  "fdg13/eg15/cfffffffefffffffffef6fffffefffcfeg326/"]

/-- Packed bitset 71 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask71 : Nat := sunMask% [
  "fffff7fff7g65/7f7fffffffff7g29/7g29/7g75/eg35/eg49/efffffeg121/cg71/5g17/cfffffffddffd",
  "g217/6g21/7fffffeg13/edg28/efff7g13/efff6g13/6fff4g17/4fffffeg50/dg20/effdffdg146/dg41",
  "/dg28/6f7fcf7fffffffffdfeg18/dffffedffefffffffffeg17/7fdg13/ef7fff7fefeffdefeg115/7f6g",
  "85/efff7fffffeg111/efffff6fefffffffffcfffffcg31/eg45/cdeg11/eg65/eg17/efffffefffffffff",
  "7f7fff7f7g13/7g51/7f7g21/7f7g31/ddg17/dg28/dg29/ddg20/dfcg19/eg43/dfffffffefefdf7g335/",
  "efffffefefffffffffeg23/eg13/eg35/efffffffffeg151/eg59/efefffefef6f7g21/eg77/efeg326/"]

/-- Packed bitset 72 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask72 : Nat := sunMask% [
  "fffff7g71/7g181/eg31/eg17/efffffeg121/cg71/dg17/dg229/eg27/eg13/eg18/dg10/eg17/eg17/4f",
  "ff4g17/4fffffeg71/efffffffefffeg19/efffeg13/eg57/efffffff7g240/dg50/dg17/dg13/dfffffff",
  "eg33/eg29/eg17/efffdfffffffffeg111/cfffffffefffffffffcfffffcg13/eg17/eg45/efeg11/effff",
  "fffdg44/dg12/eg17/efdfffefffffffff7g21/7g53/7g55/ddg120/eg43/dfffffffefefdf7g15/efffeg",
  "13/6g67/efef7fffeg225/efffffffefffffffffeg23/eg13/eg45/eg151/eg59/efeg63/eg47/eg326/"]

/-- Packed bitset 73 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask73 : Nat := sunMask% [
  "fffff6g11/7g11/eg45/7f7fffffffff7fffffffeg21/7fffffffffdfffdg15/7fffddg11/7g94/eg49/eg",
  "130/7g46/7g21/dg13/efffcg229/eg41/eg12/7g16/eg17/eg21/4g17/4g53/7g23/eg134/7ffffeg12/5",
  "g286/dfffffff6g33/dg31/eg11/7g129/efffffffefffffffffcfffffcg13/eg17/eg59/eg13/eg51/eg1",
  "7/efeg128/7g11/7g52/dg53/cg19/eg51/eg349/eg13/cfffffeg17/efffffffffeg19/dg17/cg129/eg2",
  "9/efffffffefffffffffeg43/efffffffcg13/7fffffffffeg17/dg47/eg340/"]

/-- Packed bitset 74 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask74 : Nat := sunMask% [
  "g127/dg23/ddg11/7g94/eg37/eg142/7g46/7ffffff7g28/eg233/eg41/eg12/7fffff5g10/eg17/eg17/",
  "cg215/dg18/7g16/d5g203/dg11/dg23/dg46/dfffffffeg63/efeg15/eg125/cfffffffefffffffffcfff",
  "ffeg13/eg17/effff7g388/dg19/eg41/efffffffffeg349/eg47/eg197/eg41/eg27/eg23/eg17/dg47/e",
  "g340/"]

/-- Packed bitset 75 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask75 : Nat := sunMask% [
  "fff7f6fffffffffdfffddff5ffdffeg13/5dfcfffd5fff7f7fffffffffdddddfff7f5ffffeffff5dffff7e",
  "7ffffeg15/767ffffdfdfddffdfedffefffffffefff6fedfc6ff5fffff776ffffffffddfddfff66g10/eff",
  "fcf46fff7feg17/7g32/efffffffdg17/dg17/efffffeg124/7f76ff7f7ffffffdg25/5df77ffdg26/5fff",
  "fffff5ffffcfff4g21/eg18/cg11/cg34/ecffffefffffeffffffdfffffcg24/5fd7g17/7ff7ffffdg20/d",
  "fdfdfff777fffffffffddffff555g27/5fffdfffffedfcg14/cffcffff7fffff76g16/64ffffefffffc5ff",
  "cfdg17/eeeg17/4g17/4f5ff57fff7g15/dfdffffff4dfffffffff6g12/ceg134/dffcg13/dfffdfefffeg",
  "27/efffffefffffefffffffdfffffeg26/dg16/edfdcfedfeeffdffdffffefffffffffdfddfffffdffffef",
  "fffffffeg126/7feeff76g16/dfeeg11/effdf6eff55ffff7fefffffffffdffdfff6g10/777fffffffff7g",
  "13/eg10/dfffddfffffffcg11/efffffdg20/ddfdffffddg10/efffdffeg16/efffff67ffffffffdg17/ef",
  "ffff6ff7fff7g17/dfffffff7fffffffff7f7g28/eg65/eeffffeeffffefffffeeg123/76f7ff76fffffff",
  "ffd7ff5g26/77fdfff7g17/7f5ffffffff76fffef6f7ff7ff7g32/dg10/e7fe6ffff66fffffff7776fffff",
  "fffddg13/efff7f7ffeff66ff7feeg225/efeg20/dfdg11/eeffffdg11/eg16/dcdffffffffdcdffffcdg1",
  "7/eg14/dfffcffffceg11/efdffcefffdfdg15/dddg22/ccg122/76ffff7efffff7f7ff7ff6ffffeg11/ef",
  "fffff6fff7g29/efffff6g12/e6g16/7g14/effeffffffffcffdff6ff6g11/eg17/5fffffefffff5g11/dg",
  "118/7fffff7fffff5fffdffffffdg10/dfffff7g24/ddg11/effffdffffffeg122/"]

/-- Packed bitset 76 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask76 : Nat := sunMask% [
  "fff7f6g17/7g19/7fffffff7fff7f7g17/7f7fffffffff7fffff7f7g20/76g15/eg17/eg13/7g29/eg30/7",
  "g32/eg43/eg132/77g11/dg59/5g13/cfff4g137/5g28/dg20/dfffdfff777g10/dffff7f7g38/dfdg17/d",
  "g10/7g17/65ffffefffffeg23/efeg17/cg27/7g15/dffffffff5g10/6g148/dg60/eg46/dg23/dfffffdf",
  "fdg23/dg13/eg133/eg40/dg17/dffffffeg143/efffff67g32/6ff7g21/dg48/eg65/eg17/eg125/6f7g1",
  "7/5g27/7fdfff7g17/7f5fffffffff6fffef6f7fffff7g73/dg23/eg235/efeg20/dg60/efffffeg37/cff",
  "ffdg14/dfffffffffdg17/dg23/cg123/6ffff7efffff7ffff7ff6g27/7g29/efffff6g13/6g52/7g29/5g",
  "11/7g130/7g11/7g10/dg41/dg12/effffdffffffeg122/"]

/-- Packed bitset 77 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask77 : Nat := sunMask% [
  "g23/7g19/7g13/7g17/7g11/7fffff7f7g29/dfdfffdg20/dfdfff7fffff77g17/77g14/df7g57/eg180/7",
  "f7ffffffdg73/cfffcg137/5fd7g25/dg41/dffff7f7g37/edfdg14/effdg29/5g14/eg39/4g22/5g29/5g",
  "24/eg157/eg37/efffffeg63/edffeffdffdg37/eg133/eg16/dffeg14/dfffffdg24/eg149/efffffffff",
  "dg23/6ff7g41/7g28/eg65/eg148/7g11/7ff7g26/7ffffff7g17/7g11/7fffff7f7g67/7f77g29/7ffeg3",
  "59/dfffcffffdeg13/dfffeg46/dcg128/7eg10/7ff7g23/eg33/efffff6g13/6g16/7g14/eg17/7g32/5g",
  "11/7g142/7g10/dg54/eg134/"]

/-- Packed bitset 78 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask78 : Nat := sunMask% [
  "g15/dg27/7fffffff5fffff7fffffffffdfdfffff7g11/7fffff7g39/eg15/efeffeg10/76g28/eg30/7g3",
  "2/efffffffdg17/dg17/eg138/7ffffffdg28/7g39/dffffcfff4g21/eg18/cg46/ecffffefffffeg12/cg",
  "24/5g28/dg20/dfffdfff77g10/ddffff777g27/dg10/dg16/cfffffff7fffff7eg16/64g10/cfffcfdg37",
  "/dg17/dfffffffff7g15/dffffffffcg10/6g148/dffcg13/dfffdfeg31/efffffeg13/dfffffeg26/dg16",
  "/edffdffdfffffdfffffffeg23/effffffffeg133/eg18/eg17/efffddffffffeg16/eg60/dg17/dg20/df",
  "ffffffddg41/7g32/6ff7fff7g25/7g106/eeffffeg12/eg130/eg13/dg29/dg33/eg46/dg31/effffffff",
  "ddg13/effffffffeffeeg268/eg35/eg54/cffffcg12/effffeffffdfdg17/dg23/cg128/7efffff7ffff7",
  "ff7g16/eg10/7g29/efffffeg12/e6g52/6g29/5g11/7g11/dg130/5g10/dg10/dg48/dg129/"]

/-- Packed bitset 79 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask79 : Nat := sunMask% [
  "g29/eg13/7fffffff7fffff7g17/7g11/7fffff7g31/dfddffdg22/dg10/7g17/77g14/df77g56/eg180/7",
  "ffffffffdg73/cfff4g21/eg18/dg11/dg34/edffffefffffeg12/dg24/5fd7g17/7fffffffdg41/dffff7",
  "77g38/dfdg14/effdg28/e5g10/efffeg39/cg27/7g24/5g10/6g13/eg134/dg16/dfffffeg37/eg250/76",
  "g16/dg17/df7fffdg24/eg11/7g48/dg47/dg50/dg23/6ff7g70/eg65/eg193/dg37/eg107/efffefffffe",
  "g353/cffffdg17/dffffffdg41/cg128/7eg10/7ff7g27/7g29/efffffeg13/6g31/eg11/efffff6g32/5g",
  "11/5g11/dg124/7fffff7g10/dg10/dfffff7g172/"]

/-- Packed bitset 80 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask80 : Nat := sunMask% [
  "g29/eg13/7ffeg12/effffeg18/eg10/eeffffeg21/dffffdfffdg14/7ffffddfdfffffffff7fffffff7g1",
  "1/7g14/dff7fffff5g17/efffff7g26/cg32/eg23/7g66/7g28/7g11/7g15/5ffdffdf7dg37/77f77ff7f7",
  "6fffffffcff7g14/cfffcg134/7f75fd7g16/d7fffffffdg41/dffffff7g20/dfcfff5f7ffffffffedfcg1",
  "1/effeffcfffffffff7fffff5f4ffffffffeff4g11/5ffeg35/efff4g15/effffffdg17/5g10/ecfffffee",
  "g16/ceg151/ddg42/eg148/dffdfffffeffdfdfffffffffdfdfffffcg11/eeffdffeg16/efffffdfffffdc",
  "g20/5efdff7f7g27/df6effffffff7fefffffeefffffffffeg12/7ffffffcffff7g26/cffffffffdg33/df",
  "effffffffcfedg11/dfffffefffffdg16/effffdffffcfffffedg10/efedff6ff7fffffffff7effff7f7ff",
  "ffffffcfedg11/5g29/eg65/eg17/eg131/ddg14/dfdg17/dg80/cfff4g13/efeefffff7efffffff7fe67f",
  "ffff5g15/eefffff7ffcffecffffeeg29/eg15/eefffffeeg27/eeffffeeeg10/effffffeg231/efffffff",
  "dfffffcffffceg10/cfffffcefffffffffeffffffcdg28/ccg129/eg10/7ff7ffffeg10/eeffffffefffff",
  "fff7ef6ff7f77g15/eg12/77fffff6g16/cfffff7ffffffffeg11/cfffff4g14/efffff7ffffffffcff4g1",
  "1/5ffcffffffffcg123/dfffffdg11/dg10/dfefff7g11/7g25/eg134/"]

/-- Packed bitset 81 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask81 : Nat := sunMask% [
  "g29/eg13/7g51/eg31/dfffdg19/ddg11/7fffffff7g11/7g23/7g50/eg56/7g123/7g53/7ffeg10/7g14/",
  "efffeg137/5fd7g16/d7g56/7g37/effdg14/eg12/7fffff5f5ffffffffeff5g11/5ffeg39/4g40/7g11/d",
  "g24/eg151/dg43/eg151/dfffffeffdg11/dg23/dffeg29/cg21/eg55/efffffffffeg12/7g136/effffff",
  "fffdg17/efefff6g13/effff7f7g23/5g380/efeg15/7fe7ffffffdg15/effffff7ffeg349/eg13/cffffd",
  "eg10/dffffffefffffffffeffffffddg28/dcg129/eg10/7ff7g15/efffffffeg14/7f7g16/eg19/6g31/e",
  "g11/cfffff5g20/7ffffffffcff5g11/7ffeg150/dg10/dfeg41/eg134/"]

/-- Packed bitset 82 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask82 : Nat := sunMask% [
  "g43/7g78/dffffdg18/7ffffddg31/7g23/7g50/eg56/7g123/7fffffdf7g39/7f7fff7g13/7g261/5f7ff",
  "ffffffeffdg14/eg12/7fffff5fdffffffffeff5g11/5ffeg269/ddg42/eg160/dg11/dfdg21/dg25/dg28",
  "/effffff7g58/eg12/7g11/7g26/cffffffffdg33/dg10/cffdg11/dg28/effffdffffcfffffedg12/eg16",
  "/7effff7g25/7g362/dg19/eg15/7ff7g22/effffff7ffeg91/efffffeg251/eg18/dg11/dg16/effffffd",
  "g29/dg141/7g35/7fffff7g61/7ffffffffeg17/5g44/5ffeg340/"]

/-- Packed bitset 83 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask83 : Nat := sunMask% [
  "g29/eg13/7g39/eg43/dfffdg22/dfffffffff7g19/7g14/dg59/eg180/5ffdffff7g45/7ff6fffffffeg1",
  "7/cfffeg134/7f7fff7g16/d7fffffffdg41/dffffff7g28/7g26/eg29/eg17/eg39/4g22/dg28/edfffff",
  "feg169/dg43/eg148/dffffffffeffdg11/dg23/dffeg29/cg20/5effff7f7g27/df7fffffffff7g18/eg6",
  "0/dg33/dg12/edg50/dg20/dff6ff7fffffffff7effff7g12/edg11/7g246/dg143/efffffffffeg23/eff",
  "fffffffefffeg345/eg13/cffffdeg16/defffffffffeffffffddg28/dcg140/7ff7g23/eg14/7ff7g52/d",
  "g14/eg11/efffff4g29/eff5g11/5ffcg132/dfffffdg11/dg10/dfffff7g172/"]

/-- Packed bitset 84 in the quad geo3r04pos z certificate. -/
noncomputable def certificateQuadGeo3R04PosZMask84 : Nat := sunMask% [
  "g43/7ffeg17/eg29/eg32/dg23/ddfdg29/7g74/cg180/5fffffdf7g45/7g167/7f7fff7g16/d7fffffffd",
  "g75/7f7g26/effefffffffff7fffff7g10/eg17/eg62/dg28/ecg176/dg43/eg148/dg11/dg11/dfdfffff",
  "cg35/efffffdg27/deffffff7g29/6fffffffff7feg16/eg12/7g47/dg33/dfeffffffffefedg17/eg22/e",
  "g16/dg13/dfffff7fffffffff7effff7g12/eg12/7g95/eg17/eg275/7ffffffff7fe6g22/eefffff7ffff",
  "feg88/eeg256/eg18/cg11/cfffffcg17/cg29/cg141/7fffffffeg11/eg21/7g55/dg32/5g32/5g11/5g1",
  "35/dg17/dg10/dfffff7g172/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R04PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R04PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R04PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R04PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R04PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R04PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R04PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R04PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R04PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R04PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R04PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R04PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R04PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R04PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R04PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R04PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R04PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R04PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R04PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R04PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R04PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R04PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R04PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R04PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R04PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R04PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R04PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R04PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R04PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R04PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R04PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R04PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R04PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R04PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R04PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R04PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R04PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R04PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R04PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R04PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R04PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R04PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R04PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R04PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R04PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R04PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R04PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R04PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R04PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R04PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R04PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R04PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R04PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R04PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R04PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R04PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R04PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R04PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R04PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g3240/"])
private noncomputable def m58 : Nat := (sunMask% ["g3240/"])
private noncomputable def m59 : Nat := certificateQuadGeo3R04PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R04PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R04PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g3240/"])
private noncomputable def m63 : Nat := certificateQuadGeo3R04PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R04PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo3R04PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo3R04PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo3R04PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo3R04PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo3R04PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo3R04PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo3R04PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo3R04PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo3R04PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo3R04PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo3R04PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo3R04PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo3R04PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo3R04PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo3R04PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo3R04PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo3R04PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo3R04PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo3R04PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo3R04PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo3R04PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [81882, 25260, 28276, 25243, 8146, 25434, 115849, 47153, 80367, 203147, 38719, 51604, 115777,
    70102, 145174, 25513, 91141, 230852, 211143, 47958, 20457, 189183, 59092, 118949, 150910,
    27445, 51768, 32872, 8238, 272305, 20341, 20258, 70454, 59143, 79301, 95813, 102565, 74598,
    20877, 108570, 102368, 115935, 240404, 8519, 25448, 74785, 304255, 142811, 154546, 47699,
    47311, 8714, 33508, 51972, 223810, 212069, 82883, 294989, 36440, 59392, 47727, 131109, 1896,
    245991, 100592, 70754, 21367, 46176, 145073, 211193, 60015, 145636, 110005, 116242, 20881,
    204123, 81933, 39600, 107556, 95974, 32886, 9330, 28778, 143030, 60196, 75094, 166527, 118681,
    74754, 9280, 50895, 39675, 52471, 59593, 151202, 52535, 52439, 36745, 21068, 21651, 151147,
    228314, 116801, 1567, 110261, 76803, 276365, 9474, 48425, 45815, 70895, 48581, 165799, 93417,
    122339, 116161, 999, 1368, 110141, 230822, 181592, 287163, 100350, 74854, 52424, 1495, 248666,
    61005, 35987, 31806, 52934, 25971, 76945, 91229, 72544, 268530, 10891, 53183, 13003, 151912,
    284793, 33715, 269277, 29651, 228897, 102400, 31913, 3149, 189880, 60878, 71806, 60544,
    248267, 198829, 165831, 206622, 145759, 224283, 107620, 141387, 129895, 53356, 214275, 72669,
    82290, 224559, 157872, 75046, 116341, 185746, 75198, 51338, 3194, 208141, 51198, 175277,
    179230, 206387, 29529, 253984, 54605, 45914, 13059, 230940, 269299, 54835, 29755, 141566,
    184853, 102428, 158382, 77573, 242173, 107861, 214494, 87311, 263430, 72894, 26904, 4209,
    291868, 223415, 235573, 283239, 266291, 249909, 305076, 146541, 232307, 54118, 4683, 14058,
    158842, 12953, 249717, 60793, 294006, 37299, 248288, 224403, 96987, 63115, 268346, 240569,
    163434, 169071, 129427, 179099, 3612, 208527, 29788, 97202, 3728, 55032, 4924, 102963, 96489,
    37506, 26790, 199250, 122466, 40634, 86990, 54043, 236959, 143850, 40738, 55389, 54091, 4962,
    137275, 111658, 184202, 50123, 218133, 79471, 180979, 72933, 199338, 179153, 221789, 27930,
    11535, 62842, 256959, 169465, 154423, 12749, 145929, 96808, 104955, 118374, 4530, 129618,
    4553, 13675, 73058, 2981, 22935, 29987, 120863, 124861, 182255, 13728, 230965, 146041, 111404,
    165760, 55906, 172511, 96447, 157984, 242035, 265393, 222438, 86481, 29812, 83171, 12156,
    112312, 212542, 104779, 55123, 224742, 232418, 179128, 151605, 194306, 54068, 23561, 36005,
    205799, 302878, 236185, 203634, 260792, 173535, 40339, 168866, 27630, 154174, 249602, 101021,
    138859, 208247, 285181, 259152, 37843, 135389, 55732, 139166, 105507, 97831, 97848, 240600,
    283199, 272461, 318448, 261747, 139203, 223133, 290587, 269417, 244077, 105586, 291532,
    245167, 97976, 73219, 167401, 317030, 232713, 91837, 318815, 303831, 78318, 276112, 109098,
    320852, 33027, 186331, 159355, 147732, 306798, 98199, 214814, 319489, 317063, 167468, 237195,
    249449, 249548, 105957, 176201, 137474, 179466, 290375, 291944, 65158, 299326, 309413, 137516,
    235200, 179513, 194628, 216573, 144236, 139547, 5651, 323517, 314414, 307822, 273414, 323534,
    274023, 312497, 253290, 316574, 200630, 154438, 298925, 322070, 203728, 319695, 85045, 285279,
    269572, 15211, 322315, 305351, 238167, 42642, 268675, 5953, 293262, 322099, 81443, 15441,
    285433, 254636, 262032, 281843, 194820, 66332, 305404, 194862, 295624, 81482, 323330, 297865,
    194907, 95411, 6214, 287776, 323539, 277314, 128536, 281479, 140128, 137652, 229881, 318737,
    176918, 193297, 193317, 318221, 312280, 311822, 280959, 295661]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [196676, 259900, 314849, 323564, 320542, 148701, 160548, 15989, 321235, 153160, 193415, 180833,
    238465, 317223, 148824, 248037, 279745, 67094, 317948, 315973, 303158, 126252, 175054, 130151,
    266342, 279257, 196728, 190864, 233724, 295397, 7078, 84457, 279270, 160887, 160896, 275160,
    160940, 133835, 170707, 273851, 296393, 183146, 239766, 270626, 271154, 312797, 258552, 58402,
    293761, 320782, 247506, 165206, 309368, 162322, 68903, 282320, 212278, 300189, 196782, 296641,
    162502, 44944, 221254, 308094, 297486, 318573, 81735, 81759, 323571, 180923, 287485, 265044,
    309788, 115384, 311289, 323588, 323614, 275636, 310551, 244365, 178480, 320705, 265131,
    249135, 263051, 74333, 316767, 128954, 210945, 304224, 127971, 171678, 308504, 150511, 156260,
    323628, 118091, 101651, 91066, 298900, 100179, 249695, 35839, 323644]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [20090, 39, 27246, 20139, 58941, 20099, 69922, 136949, 69949, 203175, 36322, 94364, 25469,
    165411, 8299, 51158, 197999, 206330, 203203, 75918, 736, 214118, 217489, 33522, 203227,
    121667, 249733, 59462, 184421, 673, 25386, 203166, 70159, 28453, 228206, 207919, 79239, 8739,
    51631, 118657, 25816, 222166, 26040, 76873, 77019, 52394, 269120, 82934, 130388, 52247,
    198505, 82801, 213638, 71685, 308130, 197208, 75978, 95139, 47213, 71099, 28739, 283221,
    84774, 27535, 228870, 249176, 47283, 70903, 144452, 70789, 59714, 52764, 70469, 21077, 145985,
    86826, 22400, 199412, 172648, 9307, 59839, 38772, 50031, 60375, 93047, 49980, 1551, 978,
    203492, 85455, 52816, 151828, 142523, 228895, 206030, 60959, 158164, 131223, 231477, 120507,
    288797, 152182, 54712, 3927, 182293, 49847, 13712, 5126, 1386, 163326, 77817, 3096, 92529,
    1144, 47410, 222679, 151168, 52881, 218206, 70689, 20848, 71735, 279289, 151368, 93560,
    124225, 296494, 168900, 157735, 232084, 60571, 22248, 204994, 1787, 297689, 147474, 207354,
    29610, 10176, 204676, 146253, 61599, 53104, 197090, 123995, 91451, 108616, 85956, 13776,
    40262, 129450, 12269, 13896, 83714, 2778, 232572, 124445, 61657, 123656, 147149, 158425,
    163972, 124505, 49642, 63558, 141684, 175592, 246326, 37759, 287543, 29954, 50323, 101048,
    190777, 75569, 63661, 120844, 147412, 83920, 165556, 164088, 139301, 318164, 137495, 290253,
    235903, 209258, 88158, 222255, 129535, 125675, 66340, 125955, 323656, 140182, 136394, 130105,
    80086, 292049, 240352, 318229, 323669, 133639, 279366, 201485, 43870, 238568, 161975, 162220,
    295549, 323683, 323708, 321179, 234482, 318768, 47044, 45614]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [98, 35165, 84, 184033, 58960, 74717, 47136, 27284, 58997, 118931, 393, 36387, 45736, 224065,
    20427, 181794, 110374, 203276, 59853, 77868, 138272, 10387, 117254, 83944, 82269, 1020,
    123140, 25941, 163268, 224114, 52845, 22165, 110155, 156506, 81991, 54689, 303755, 3909,
    81028, 242252, 249801, 208314, 132075, 208716, 31033, 139757, 300714, 299380, 292939, 6846]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [98, 35165, 32251, 165454, 165, 53, 277661, 74709, 82769, 47136, 25277, 27290, 85203, 8452,
    36387, 45736, 20427, 135850, 110374, 203276, 70064, 45751, 93295, 276679, 77868, 138272,
    54689, 8607, 8981, 22165, 26109, 22232, 81991, 116819, 10387, 212144, 303755, 219691, 117254,
    109723, 31033, 148617, 148797, 280343, 68788]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [98, 25332, 84, 118931, 27284, 74717, 393, 8452, 20474, 25941, 230389, 224065, 59853, 81961,
    102557, 82269, 71210, 92804, 52920, 117254, 49459, 8607, 1020, 184086, 163268, 165497, 52845,
    1991, 110488, 116502, 111469, 3909, 128443, 81028, 132075, 11580, 83944, 208716, 138056,
    31033, 139757, 312892, 308770, 292939, 254834, 6846, 140543, 178253, 156276]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R04.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo3R04PosZ_c6` for the quad geo3r04pos z case. -/
noncomputable def quadGeo3R04PosZ_c6 : List Nat :=
  [32251, 35165, 53, 84, 277661, 230873, 8165, 118931, 47136, 25277, 27284, 45736, 82769, 36387,
    8452, 70431, 36630, 110374, 45751, 123140, 52920, 181794, 8607, 1020, 92804, 22232, 81991,
    116819, 54689, 62093, 111469, 303755, 232238, 219691, 4155, 132075, 152654, 105523, 208716,
    164137, 31033, 254834, 148797, 280343, 178253, 156276]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) quadGeo3R04PosZ_c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 228149, 27246, 20139, 20099, 58941, 69922, 53, 35165, 136951, 32251, 58957, 165454, 25469,
    25277, 277661, 266578, 204294, 70064, 75918, 25386, 27467, 70264, 203203, 27290, 230873,
    214118, 33522, 240925, 673, 49459, 82795, 85203, 249733, 70159, 217489, 228206, 45736, 45749,
    26040, 271488, 20427, 8739, 93295, 198539, 82769, 95139, 174831, 203166, 47136, 25816, 82815,
    110374, 36387, 92378, 47213, 60056, 8452, 50031, 70903, 276679, 228895, 86826, 198505, 8405,
    249176, 145606, 71099, 70789, 95203, 95722, 284613, 137168, 116819, 269292, 158164, 288797,
    163326, 60375, 47283, 47630, 39546, 22165, 145490, 74891, 72468, 144603, 199144, 157735,
    60571, 144616, 194410, 231477, 22400, 29610, 167192, 318441, 62093, 54712, 222743, 219663,
    184566, 184596, 62470, 146428, 141684, 152654, 180307, 280499, 244784, 232077, 145457, 70439,
    8952, 85353, 20848, 21077, 27754, 141340, 93560, 22232, 296494, 81991, 221662, 83510, 207354,
    257720, 53104, 26726, 54689, 163612, 34127, 63133, 13776, 158555, 138631, 2513, 112244,
    116632, 72747, 163885, 75516, 218488, 212649, 3927, 129450, 219691, 2782, 4155, 124444, 61657,
    123658, 121542, 163972, 151677, 55458, 218568, 175592, 37759, 147404, 190626, 63661, 86792,
    91752, 146646, 83920, 13712, 165552, 23776, 125129, 252796, 299293, 65335, 76371, 182653,
    235306, 31033, 310710, 170293, 179629, 113125, 80086, 318229, 148797, 280343, 238568, 38107,
    174377, 161975, 58297, 289701, 58511, 222886, 162413, 202620, 202624, 47044, 234834, 318578,
    25208]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [203175, 51441, 69995, 74709, 165, 165411, 98, 36630, 135850, 85309, 32439, 171832, 184421,
    8299, 130991, 59462, 82934, 144452, 52764, 71038, 60316, 145985, 10349, 45767, 222166, 1551,
    988, 205981, 185062, 207386, 10176, 147412, 79239, 9307, 52394, 213638, 21293, 26109, 228240,
    168803, 168900, 205009, 232115, 146253, 248806, 86388, 54818, 303755, 29346, 185902, 29798,
    37483, 12269, 232572, 152317, 116687, 287543, 75569, 164137, 303013, 256472, 235903, 6572,
    140182, 323669, 279366, 313893, 99289, 234482, 318768, 107353]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20090, 8103, 82183, 69995, 51441, 165, 25543, 74709, 25594, 36378, 8551, 35548, 230398, 36630,
    32439, 59462, 115862, 95850, 52394, 1551, 218197, 52764, 26109, 92419, 185062, 3324, 171976,
    79239, 213638, 914, 166491, 205009, 223917, 120091, 163393, 248806, 86388, 199526, 104979,
    54818, 214320, 232572, 152317, 299864, 224970, 71640, 41612, 292919, 256472, 297031, 235903,
    179558, 56526, 184277, 107353]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [20090, 203175, 20206, 8165, 165411, 36378, 36630, 82183, 184421, 59462, 144452, 145985, 94364,
    59839, 213638, 52920, 36601, 978, 52764, 203276, 151842, 71777, 10349, 144625, 208036, 147412,
    79239, 9307, 71735, 168900, 206030, 11043, 120091, 171976, 163393, 10176, 248806, 54818,
    29346, 48133, 232572, 104814, 152317, 265570, 75569, 172648, 105523, 208716, 164137, 303013,
    297031, 125662, 125959, 6572, 323669, 279366, 143382, 323708, 318768, 45614]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20090, 20206, 58978, 82183, 25594, 204558, 115862, 36378, 36630, 32439, 8551, 166491, 151846,
    45938, 171976, 230273, 74820, 74913, 11043, 120091, 131223, 207386, 163393, 10176, 104745,
    29346, 224703, 71640, 14133, 164137, 303013, 292919, 297031, 15222, 179558, 133219, 125959,
    143382, 128615, 126437, 323704, 150046, 107353]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [20090, 39, 58941, 20099, 69922, 136951, 224031, 84, 203175, 92354, 94364, 102557, 184421,
    49459, 51158, 8299, 206330, 20474, 25785, 45751, 230873, 20745, 70159, 50739, 59462, 203166,
    211177, 109824, 28446, 185594, 222166, 294340, 51631, 118661, 79239, 25816, 28453, 203227,
    207919, 8405, 464, 217201, 77019, 82815, 47203, 80493, 28739, 27535, 308130, 52180, 79609,
    9307, 123140, 92529, 92804, 59687, 71099, 70689, 59640, 230389, 243901, 137048, 231473, 8452,
    1012, 249176, 163326, 50030, 222679, 52845, 70439, 203492, 120641, 76873, 79925, 52301,
    246007, 241870, 175198, 228870, 86826, 158164, 22400, 152182, 71210, 26073, 71685, 85455,
    52816, 21077, 27758, 142235, 151828, 181990, 145985, 60945, 208024, 30043, 131221, 137307,
    30207, 288797, 116301, 197090, 108616, 93114, 216417, 54712, 222743, 12269, 55297, 104814,
    123658, 124473, 146428, 141684, 11580, 12810, 272280, 41162, 199412, 172648, 228298, 95139,
    198641, 47219, 77817, 36601, 218206, 47622, 39546, 145688, 96219, 279293, 100450, 1955,
    124225, 1991, 168900, 72529, 60571, 34004, 269292, 147474, 207358, 11235, 10176, 60634, 48016,
    94680, 34127, 48133, 240439, 40262, 240265, 3965, 36171, 13896, 83714, 218007, 111625, 118769,
    131693, 79434, 124445, 279458, 141646, 132075, 62618, 40921, 41098, 122641, 199744, 83349,
    101048, 199386, 147412, 83920, 165556, 93153, 237874, 208716, 316065, 82693, 321435, 78353,
    263968, 5447, 5551, 5599, 284336, 290253, 292997, 172821, 138056, 292739, 225837, 186645,
    233328, 125662, 129535, 308770, 125959, 323658, 292939, 80086, 194026, 254834, 6846, 323669,
    278467, 201485, 259972, 272842, 321045, 137858, 285303, 58123, 161967, 161975, 213960, 162220,
    202640, 321179, 178253, 318768, 244717, 310095, 291785, 300407, 156276, 119758, 323717, 45614]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20220, 27246, 75777, 165411, 25332, 58960, 59315, 118931, 673, 25378, 121667, 736, 8607,
    137999, 36322, 393, 70903, 123797, 198505, 217489, 228206, 597, 145371, 52247, 182293, 211272,
    48376, 214118, 59258, 1112, 184086, 38772, 25941, 165497, 75978, 50165, 157735, 95216, 276744,
    203203, 92404, 10054, 3096, 47283, 49980, 35637, 131126, 20848, 205916, 232084, 60904, 297689,
    53104, 3909, 129450, 81028, 107680, 61657, 4248, 51021, 49847, 120844, 103539, 26294, 88158,
    222255, 259829, 142989, 43870, 238568, 140543, 47044, 217935]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20139, 35165, 27246, 165411, 8165, 20206, 53, 36378, 121667, 58957, 47136, 25378, 70431,
    214118, 82769, 8739, 70903, 36322, 198505, 59262, 36630, 115892, 110374, 52247, 228206,
    283221, 75978, 1787, 11043, 203203, 1386, 47283, 1520, 20848, 198853, 157735, 116819, 171976,
    29217, 53104, 129450, 219691, 61657, 4248, 151677, 265570, 174013, 49102, 218568, 147390,
    152640, 130894, 120844, 26294, 164088, 88158, 125675, 233553, 280343, 238568, 90351, 134939,
    234482, 47044]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [20220, 75777, 165411, 25332, 58960, 58957, 118931, 59315, 150803, 51778, 39272, 48368, 145371,
    36322, 82269, 20492, 85244, 26381, 198504, 597, 203332, 46234, 9759, 214118, 81941, 59262,
    115892, 1112, 184086, 25941, 232079, 35645, 22180, 1075, 60362, 75978, 50165, 306263, 276744,
    203203, 32723, 224152, 1047, 92404, 10054, 3096, 91319, 165497, 52897, 84774, 224176, 82656,
    60904, 29469, 21779, 229410, 211272, 81028, 51021, 62595, 103539, 282604, 5388, 139646,
    214950, 279591, 222247, 259829, 113122, 283774, 142989, 140543, 188019, 221323, 108495,
    228017, 217935]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [20220, 75777, 165411, 25277, 8165, 20206, 231872, 204294, 95901, 53, 47136, 58960, 79845,
    145371, 58957, 82269, 76003, 26381, 82783, 115892, 597, 85353, 77004, 59262, 20492, 1112,
    232079, 75978, 198853, 75918, 10054, 165497, 52897, 84774, 82656, 81961, 91416, 157735, 29469,
    116819, 21779, 26167, 156890, 171976, 29217, 121542, 62595, 174013, 49102, 147390, 246326,
    152640, 63699, 5301, 279591, 233553, 280343, 140543, 90351, 299634, 228017, 249162]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20090, 58941, 20139, 20206, 8165, 58957, 53, 94364, 25277, 82183, 58978, 165454, 123588, 49459,
    75918, 204294, 184421, 45710, 51644, 36378, 237444, 82769, 230873, 193232, 185594, 31896,
    36630, 45751, 115892, 59262, 95139, 47974, 47136, 25816, 26021, 228206, 8739, 192, 28446, 464,
    116131, 47203, 36601, 145457, 120641, 33651, 8452, 110374, 28739, 145285, 8405, 1012, 47630,
    104218, 52301, 21308, 277671, 21077, 199144, 71210, 163326, 9695, 232077, 52920, 52816,
    145490, 207321, 311441, 27758, 72468, 137168, 151842, 107578, 269292, 158164, 116301, 109443,
    146428, 121799, 47219, 93344, 151194, 85353, 28878, 198853, 163485, 93560, 77432, 168900,
    145765, 102060, 206030, 11043, 151437, 171976, 29217, 22400, 154947, 29610, 54712, 116542,
    158247, 29346, 12269, 121542, 37642, 141646, 151677, 40921, 120612, 169439, 156467, 131998,
    83859, 158809, 116735, 218568, 141684, 246326, 22069, 152640, 199395, 147412, 41162, 59579,
    77122, 145688, 279293, 60747, 1955, 22232, 240133, 198041, 194410, 120091, 131223, 257720,
    119017, 204184, 10176, 108616, 100581, 208456, 231495, 34127, 224589, 48133, 219691, 2782,
    104814, 279458, 61657, 111702, 12539, 174943, 249824, 97609, 231507, 83321, 265570, 147390,
    211983, 37759, 91752, 105523, 299276, 304360, 266857, 106142, 284336, 65320, 259465, 169918,
    148221, 323734, 309493, 308614, 209195, 186572, 204229, 297031, 323748, 292739, 160020,
    288403, 66258, 125662, 125950, 308770, 125959, 209532, 284414, 233553, 148797, 67196, 201411,
    282054, 308203, 257149, 56801, 280343, 143382, 128615, 174379, 209835, 231668, 161975, 212809,
    323708, 178253, 318768, 275618, 279066, 183419, 188246, 166457, 121404, 156276, 272165, 47044,
    323717, 45614]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 35165, 32251, 69922, 27246, 277661, 136951, 25469, 224031, 203175, 70159, 25386, 206330,
    214118, 85203, 20099, 27290, 203203, 198505, 70903, 249176, 47283, 144452, 241870, 217149,
    145985, 144625, 208036, 79239, 145606, 76873, 261627, 208024, 231477, 288797, 62093, 280499,
    203166, 82815, 50031, 217201, 20848, 74891, 81991, 221662, 207358, 137307, 11235, 197090,
    222743, 40262, 129450, 36171, 4155, 123658, 4248, 147404, 83920, 13712, 172648, 318890,
    220067, 292997, 182653, 235306, 186645, 43305, 6572, 130706, 323669, 238568, 234834, 234855]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 35165, 32251, 51562, 69902, 27246, 277661, 136951, 25469, 115862, 70159, 224031, 27290,
    673, 85203, 33522, 271488, 20663, 25386, 198505, 166491, 20099, 145161, 70903, 217149, 144452,
    91355, 74891, 261141, 231477, 280499, 82815, 39524, 50031, 244784, 21293, 52768, 20848, 26371,
    74913, 29474, 221662, 207354, 167192, 181699, 48016, 318441, 62093, 163612, 222743, 230273,
    129450, 147404, 224703, 146646, 83920, 303013, 23776, 316065, 182653, 235306, 220195, 272741,
    122824, 238568, 283798, 285308, 58297, 289701, 234838, 234855]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35165, 51562, 20220, 8120, 47600, 136951, 224031, 27246, 184060, 231872, 25785, 188998, 79845,
    79618, 70159, 59464, 47131, 33465, 20745, 230389, 189842, 145371, 144452, 29115, 52897, 26381,
    203166, 154002, 123140, 71685, 76873, 77004, 60421, 241870, 138491, 208024, 30043, 10392,
    30169, 249867, 49102, 261251, 82815, 59687, 217201, 26073, 151070, 261627, 181990, 21779,
    279503, 137307, 288797, 48016, 93621, 108635, 222743, 36171, 55297, 257753, 123658, 62595,
    41468, 174952, 12810, 83920, 172648, 112059, 316065, 318890, 220067, 304964, 159879, 292997,
    170045, 138056, 182653, 186645, 160209, 220195, 323658, 276864, 130706, 272842, 137858, 58123,
    90351, 202640, 117998, 150200, 239266, 268079]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [51566, 8120, 20220, 47600, 136951, 69902, 277661, 27238, 184060, 224031, 75821, 231872, 25785,
    25918, 20298, 27290, 79845, 25386, 47131, 145161, 33465, 9347, 27410, 189842, 82815, 123140,
    145606, 144452, 33968, 91355, 52768, 52897, 77004, 26381, 241870, 217149, 138491, 30169,
    60661, 108887, 59687, 217201, 26073, 116050, 96034, 151070, 261627, 29474, 221662, 268309,
    21779, 30043, 279503, 48016, 151291, 11921, 54767, 163608, 36171, 55297, 4155, 117383, 12465,
    63934, 249867, 13663, 63697, 64347, 304964, 292997, 91921, 182653, 233193, 112802, 186645,
    205382, 220195, 194961, 320513, 318226, 254966, 302112, 294659, 285308, 102302, 101677]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [20090, 25277, 47073, 27238, 58957, 25469, 8191, 115777, 75821, 25582, 91141, 51644, 20272,
    189183, 91121, 277661, 203188, 204294, 28446, 145161, 20474, 25513, 254, 150789, 28423, 20800,
    228206, 8471, 51830, 27445, 432, 45749, 8452, 82769, 25918, 85203, 8794, 145216, 223810,
    28540, 181817, 28553, 47699, 47982, 25848, 8749, 20767, 258823, 230873, 294989, 204558,
    222358, 39449, 166075, 204534, 232077, 102408, 120649, 997, 39524, 96034, 71216, 45938, 59579,
    45978, 9102, 79209, 206346, 145606, 8952, 85355, 110141, 243883, 9951, 47328, 32792, 168738,
    77020, 203288, 9847, 9863, 120287, 1057, 21259, 168774, 241884, 241827, 277671, 27410, 198641,
    108887, 204115, 174732, 145490, 221596, 192754, 1459, 163298, 38748, 9474, 145457, 52510,
    22191, 116161, 181592, 166491, 217149, 276365, 33968, 1356, 93537, 93560, 83445, 138389,
    218972, 3218, 91273, 165831, 92755, 230985, 122080, 71378, 37225, 74950, 145800, 71887,
    214194, 2436, 154709, 214184, 75198, 151846, 83147, 107578, 91229, 60544, 60941, 181946,
    208141, 224283, 100502, 269349, 40000, 129703, 198043, 151912, 21802, 221688, 11010, 229484,
    144616, 11043, 206387, 120091, 53356, 207354, 80864, 257720, 265518, 263747, 2149, 85865,
    239417, 61074, 280334, 142902, 208079, 244453, 3510, 40176, 121722, 53576, 85894, 166655,
    84967, 168475, 217272, 120520, 269277, 29311, 62093, 104745, 182124, 263464, 48678, 280485,
    214467, 41760, 32558, 121799, 128385, 138820, 51070, 55535, 292832, 37759, 152654, 41822,
    259152, 122053, 12983, 151331, 49991, 74913, 156876, 102060, 268309, 135374, 11079, 171976,
    71850, 61950, 3455, 2271, 2274, 189969, 218546, 157934, 54510, 166660, 281629, 26637, 152140,
    10567, 100537, 163393, 247992, 54605, 151291, 55816, 91445, 108616, 100581, 53706, 29318,
    61609, 172419, 219463, 214217, 54712, 97036, 235042, 131626, 53722, 157963, 230273, 111010,
    95374, 212612, 135451, 167340, 40738, 111075, 256061, 4155, 50993, 37609, 235752, 12456,
    151677, 130001, 221789, 80002, 79713, 219517, 283239, 120612, 152531, 143504, 246394, 249867,
    156556, 154423, 307580, 246305, 184627, 86764, 141684, 208395, 211983, 4555, 232355, 182255,
    208431, 12938, 12969, 55723, 83383, 217233, 143057, 269292, 172200, 2111, 156890, 146051,
    174927, 276508, 37282, 154947, 71450, 82290, 310017, 107586, 108862, 63735, 119174, 212592,
    230940, 54689, 112173, 37377, 214320, 185881, 13180, 211251, 37001, 156799, 37535, 216444,
    229410, 203592, 219691, 248381, 22610, 282757, 213155, 4953, 56007, 40770, 219476, 152269,
    54068, 54091, 246267, 206381, 129389, 199117, 208581, 61657, 21968, 102130, 111716, 77722,
    130517, 147650, 13985, 97535, 93772, 40339, 169465, 83859, 158727, 295246, 179195, 77761,
    197628, 120843, 37816, 54187, 14058, 158842, 23721, 218988, 37160, 169227, 40545, 54835,
    199282, 175789, 22681, 4278, 194350, 168410, 236189, 223415, 83821, 291881, 164047, 235108,
    242259, 109035, 237878, 323772, 323789, 237125, 143222, 14545, 219899, 276384, 317503, 147732,
    306798, 98199, 323799, 132442, 78358, 214814, 64741, 64762, 237182, 98225, 159441, 249544,
    292704, 314719, 179411, 320003, 311680, 287519, 139466, 311736, 266857, 65158, 290690, 139482,
    322664, 148088, 23856, 14827, 65320, 322292, 323812, 275763, 223202, 186528, 274560, 14932,
    209142, 223217, 155546, 184877, 102483, 225794, 65798, 143939, 316415, 200700, 76371, 182653,
    322804, 191944, 302808, 160136, 66088, 323837, 212663, 245201, 205382, 310728, 133219]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [66258, 267074, 316144, 66332, 56308, 296202, 135542, 301147, 113100, 280814, 276844, 15709,
    194961, 125959, 56685, 242903, 176918, 56730, 36277, 209575, 66803, 300811, 323843, 319551,
    314369, 192246, 117578, 140358, 308174, 155634, 323857, 264479, 252893, 317407, 160576, 94059,
    148886, 286167, 43767, 233656, 260835, 277599, 259941, 32649, 43838, 160758, 279345, 6974,
    43870, 323881, 278526, 122824, 267309, 190864, 280341, 38080, 317962, 144888, 273624, 174377,
    164750, 285308, 213423, 305517, 24568, 315327, 249060, 113780, 56960, 323888, 73774, 161070,
    84481, 170772, 321265, 314915, 238682, 173169, 318482, 134017, 323917, 216705, 319660, 16565,
    76475, 252962, 299957, 177465, 308258, 190177, 57562, 255206, 311882, 210073, 44198, 34765,
    255245, 270224, 134347, 89775, 270243, 201738, 260639, 189579, 187695, 195739, 239747, 164919,
    44472, 129765, 291218, 313806, 221010, 317000, 309692, 227026, 255417, 68285, 149634, 243338,
    245571, 293618, 17485, 201986, 266183, 141001, 44658, 161859, 301065, 315625, 227224, 309010,
    270435, 260942, 273175, 313366, 251347, 121230, 210365, 322181, 90278, 292388, 279451, 17946,
    267707, 127268, 106596, 296380, 231668, 307323, 68617, 90397, 243514, 78858, 212809, 214073,
    183146, 210500, 90505, 299534, 184277, 115237, 157408, 270800, 44944, 248498, 150046, 322798,
    153750, 297486, 275855, 295920, 264992, 69253, 247708, 316798, 197897, 202944, 90851, 323929,
    271686, 162771, 150252, 311318, 99840, 25061, 74348, 171636, 178696, 188246, 171678, 150518,
    102302, 153872, 312264, 49403, 207695, 31620, 69624, 287072, 180222, 166457, 121394, 298997,
    123084, 128069, 69663, 35064, 256519, 272164, 204085, 58817, 100114, 239341, 217441, 157479,
    216228, 101677, 228833, 240556, 228860, 249681, 45664]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [81882, 20137, 25260, 28276, 20099, 58941, 25243, 136951, 8146, 51566, 32251, 165454, 53, 27290,
    47153, 230852, 35165, 165, 70264, 198505, 51153, 75918, 145174, 118949, 59092, 25386, 79225,
    214118, 217489, 102368, 142811, 303, 74598, 36459, 93295, 115862, 211193, 32870, 673, 33522,
    35548, 70102, 70064, 212069, 272305, 20427, 193240, 20663, 8405, 70454, 8551, 26040, 163157,
    271059, 240404, 32439, 20608, 151147, 230398, 36745, 31896, 70689, 1567, 20881, 32886, 277691,
    48425, 193968, 128318, 76848, 81933, 92419, 80557, 36387, 32775, 70903, 22165, 60056, 276679,
    74754, 60015, 52471, 39600, 52424, 20848, 28778, 21077, 228895, 3324, 197004, 207386, 116931,
    219663, 47136, 237444, 47203, 39675, 163326, 50031, 47417, 1495, 93417, 131804, 3154, 74891,
    156856, 3194, 22248, 81991, 84930, 10891, 136292, 36209, 151437, 29610, 167192, 40237, 224559,
    232135, 318441, 35987, 268338, 299145, 158247, 158555, 29337, 122132, 102150, 199338, 128475,
    112594, 104947, 280499, 71640, 26021, 50895, 9667, 93344, 35259, 47630, 116131, 1896, 21293,
    95203, 72468, 137168, 131271, 221662, 189054, 116819, 261141, 158164, 83510, 158499, 22400,
    33725, 72669, 232115, 63115, 104979, 111466, 97101, 290732, 13776, 102940, 26790, 199250,
    276538, 3927, 40650, 26849, 23561, 121542, 79455, 26904, 147149, 158797, 63485, 235573,
    203634, 154128, 104867, 46440, 228444, 80021, 154174, 96704, 102174, 112547, 305076, 184541,
    208235, 72345, 101021, 138859, 91752, 54196, 120863, 124861, 13728, 93898, 252796, 221852,
    299293, 250090, 282622, 256472, 65335, 236485, 23940, 91864, 76358, 308614, 209195, 65717,
    148331, 203728, 297031, 305351, 179558, 129510, 323950, 265714, 311822, 238405, 280959, 80086,
    318229, 143001, 220638, 245534, 274171, 164689, 266342, 280244, 238568, 126437, 160940,
    133835, 17978, 297372, 103817, 45359, 127924, 178749, 107353, 74484]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35093, 39, 69902, 8103, 203166, 231907, 25434, 69922, 115849, 95850, 249733, 69995, 79601,
    271488, 21477, 25928, 102337, 82801, 35604, 287157, 185062, 231477, 21367, 228314, 141225,
    26109, 284613, 157743, 146253, 222739, 167229, 75480, 138631, 139203, 244077, 289701]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35093, 41, 69902, 8103, 20221, 203166, 231907, 20206, 69922, 95850, 249733, 271488, 60331,
    27267, 95128, 102337, 185062, 39983, 231477, 32684, 82815, 33289, 26109, 231282, 157743,
    30180, 241003, 123435, 199017, 100792, 62123, 37404, 138631, 202447, 305916, 156276, 319755]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [35093, 41, 69902, 82183, 203166, 25434, 20206, 69922, 115849, 20877, 36378, 271488, 95850,
    287157, 185062, 231477, 36630, 82815, 21367, 228314, 26109, 166673, 179239, 62123, 222739,
    55906, 138631, 289701, 156276]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35093, 41, 8120, 69902, 71, 20206, 207133, 115849, 36378, 355, 231282, 27267, 95128, 145636,
    185062, 39983, 21367, 59775, 287163, 123435, 179239, 108919, 62123, 37404, 13647, 63982,
    292737, 156276, 319755]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [35093, 81880, 41, 20137, 69902, 20206, 20221, 20099, 8150, 32251, 71, 35165, 51566, 198505,
    27267, 25404, 277974, 70064, 27290, 70116, 115862, 95128, 20877, 53, 35508, 35861, 47153,
    58941, 165, 355, 673, 231907, 20592, 32870, 198428, 163157, 193968, 20881, 303, 70465, 32886,
    35604, 142223, 231282, 240404, 21077, 31896, 32439, 26040, 39675, 52512, 128318, 81933,
    287163, 70899, 52489, 92487, 151789, 92419, 74891, 119006, 72669, 116931, 86302, 194098,
    299145, 32775, 9325, 93344, 59775, 47417, 70689, 39600, 59647, 118249, 183673, 20848, 300551,
    156856, 39983, 246046, 10318, 38983, 22428, 123435, 111338, 30262, 224458, 71997, 13092,
    63115, 179279, 268346, 138019, 62123, 96424, 97077, 290732, 37404, 29337, 104947, 72345,
    78263, 63982, 269323, 4644, 199884, 94268, 240602, 14161, 64387, 221852, 233179, 197855,
    238963, 58246, 221143, 251452, 202447, 305916, 18953, 107353, 156276, 319755]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [8103, 203166, 75918, 69949, 69922, 25260, 74598, 214118, 217489, 48041, 185062, 30180, 231477,
    70090, 102588, 241003, 35987, 199017, 214409, 102940, 40650]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [8103, 69949, 70090, 25260, 69983, 52136, 123600, 25929, 214118, 48041, 70392, 104603, 52729,
    102588, 185062, 190724, 27672, 21131, 60736, 151586, 90625, 44931]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [8120, 75918, 115849, 231872, 69983, 25260, 74598, 59805, 47131, 48041, 185062, 74754, 217489,
    32684, 145636, 1495, 10581, 102940, 5075, 112707, 297031, 305351, 44931]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [8103, 69949, 70088, 38718, 69983, 123600, 52136, 52180, 48041, 70392, 104603, 52729, 190724,
    52792, 145636, 30011, 21131, 74754, 60736, 151586, 58106, 44931]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81880, 20139, 38696, 8120, 69902, 20206, 58941, 8146, 51566, 115849, 53, 123588, 231872, 27290,
    85099, 58978, 75918, 213925, 211193, 79225, 59092, 47131, 74598, 102368, 36378, 217489,
    142811, 165454, 145174, 115862, 59262, 70064, 673, 273885, 8405, 20877, 32347, 35516, 118949,
    85478, 70102, 212069, 9043, 26371, 192, 237444, 20663, 163157, 70454, 464, 115892, 193240,
    1495, 36745, 48425, 21367, 151151, 20881, 93344, 128318, 207133, 76803, 145636, 222672, 74754,
    95198, 36630, 71210, 47723, 47630, 60878, 27612, 146771, 151437, 121485, 179239, 252262,
    13535, 47136, 50895, 39675, 91355, 28878, 107556, 287163, 3194, 10891, 2027, 294006, 13003,
    158164, 36209, 22428, 48016, 146282, 34104, 63115, 268346, 158247, 242035, 175800, 124973,
    156467, 147244, 62739, 305076, 231507, 306279, 104955, 79474, 31896, 163326, 223828, 20836,
    144182, 52424, 183673, 76945, 116815, 77122, 60700, 95506, 72468, 137168, 156856, 84930,
    83510, 284793, 22400, 33725, 128271, 10581, 96138, 72669, 45870, 224338, 248302, 229339,
    194446, 62117, 163608, 34127, 290732, 102940, 144538, 189836, 276765, 26904, 147149, 141646,
    102150, 199336, 81144, 63934, 135485, 97503, 263811, 154128, 96678, 71183, 55450, 206677,
    208235, 218568, 78263, 91752, 239465, 13728, 130617, 272438, 64387, 237212, 209195, 148331,
    204229, 148357, 203728, 182614, 297031, 322319, 305351, 148486, 322099, 316128, 129510, 34611,
    280959, 259900, 246863, 250650, 286516, 279745, 265474, 318255, 179724, 262333, 155757,
    164689, 311130, 196728, 126421, 280244, 78669, 197855, 185251, 313685, 136939, 178605, 282467,
    19502, 180149, 178749, 193223, 156276, 74484]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25260, 28276, 136951, 20099, 32251, 35165, 8165, 25434, 198505, 47153, 51153, 36459, 203147,
    38719, 74785, 230852, 32870, 8900, 25243, 26040, 33522, 271059, 70899, 228314, 277691, 25386,
    1567, 74891, 116931, 240404, 32439, 92419, 21077, 207386, 224559, 8551, 193968, 60015, 1012,
    1386, 50031, 70895, 70754, 47417, 74820, 116131, 21293, 20848, 60747, 168935, 167192, 55906,
    97101, 137275, 111658, 158797, 203634, 228444, 96704, 102174, 184541, 303013, 23776, 221852,
    65717, 292737, 179558, 285433, 311822, 272741, 143382, 133835, 323704, 308094, 293866, 107353,
    234855]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 25260, 35165, 51153, 47153, 198505, 26040, 8900, 45714, 20311, 95128, 277691, 32870, 79232,
    35604, 70899, 231282, 8551, 20608, 193968, 59805, 81933, 21077, 146590, 25386, 8346, 236040,
    20654, 20427, 123140, 52806, 59775, 1567, 92419, 74891, 41634, 116931, 180463, 199439, 32439,
    60015, 155082, 52471, 59647, 52512, 156832, 39983, 207830, 10111, 240133, 197045, 248245,
    207380, 237521, 167192, 23154, 224559, 60661, 224458, 121513, 272396, 211353, 13092, 104979,
    111466, 97101, 37404, 78084, 79455, 63586, 63982, 5075, 4584, 221852, 148386, 133063, 292737,
    218876, 288403, 318917, 143001, 28158, 133835, 160963, 119955, 119983, 308094, 107353, 234855]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [25260, 240041, 28276, 94364, 8165, 47153, 51153, 184060, 25434, 230852, 203147, 74785, 45714,
    184919, 25243, 33465, 304255, 38719, 49459, 51768, 35610, 228314, 25386, 79845, 1665, 1567,
    9710, 224219, 52301, 240404, 20654, 123140, 59775, 92715, 145688, 181678, 145285, 74891,
    138491, 217224, 224559, 146590, 79232, 25816, 70895, 70754, 217201, 39860, 104218, 75094,
    60747, 168943, 279503, 30169, 60661, 240569, 55906, 236959, 222372, 203634, 83304, 101021,
    22864, 304964, 169918, 133063, 218876, 288403, 260651, 233553, 67196, 143382, 323708, 308094,
    245393, 323628, 310434]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [240041, 69929, 8165, 51153, 25434, 184060, 70116, 35861, 36459, 59450, 28395, 25761, 236040,
    92305, 115914, 79232, 69983, 95128, 8551, 8900, 184919, 77368, 95969, 9710, 45714, 35610,
    193968, 224219, 60418, 241846, 79845, 52375, 116237, 21293, 1665, 49459, 20654, 20608, 123140,
    52512, 52897, 92419, 181678, 60747, 74891, 2072, 207380, 146590, 224064, 9508, 47406, 104218,
    156832, 75094, 185697, 168935, 197045, 248253, 237521, 190724, 224458, 11929, 180463, 37404,
    78090, 175697, 222372, 284802, 244038, 199666, 23645, 41463, 145881, 83304, 269369, 13663,
    269323, 37843, 133063, 279540, 218876, 212199, 143001, 6906, 127637, 323704, 90648, 45028,
    245393, 188897, 323628]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [81880, 49903, 20137, 38696, 69902, 8120, 20206, 8146, 51566, 115849, 35861, 231872, 184060,
    123588, 213925, 35165, 28395, 27290, 198000, 51153, 36378, 58978, 20401, 236040, 32870, 70116,
    70168, 79225, 115862, 70088, 45714, 184430, 69983, 355, 95128, 20877, 36459, 20311, 193240,
    20608, 20592, 32347, 20663, 193968, 32377, 92528, 85478, 207133, 35215, 9710, 224219, 272321,
    36745, 39767, 79232, 8551, 52375, 70465, 92419, 154619, 52180, 8346, 20654, 27405, 93344,
    39687, 128318, 183673, 59805, 241846, 36630, 1665, 81933, 287163, 74754, 231282, 47136, 32435,
    224064, 71210, 59775, 30011, 91355, 21293, 116815, 77122, 9901, 41634, 116931, 224458, 13534,
    83304, 155082, 145636, 1278, 151151, 103077, 52512, 156832, 151789, 39983, 246046, 83478,
    36209, 151437, 207380, 119006, 166529, 237521, 121477, 190724, 30262, 229343, 272396, 180463,
    32042, 244046, 62723, 156467, 80038, 146590, 47723, 47417, 222672, 110306, 28878, 46013,
    101755, 204705, 189054, 22997, 197045, 2072, 158164, 310450, 248253, 95735, 253973, 22428,
    10581, 167192, 55833, 111338, 86345, 104966, 71997, 13092, 163557, 268346, 62123, 163608,
    290732, 37404, 157980, 26790, 144538, 78090, 117197, 48644, 82304, 111604, 179136, 26896,
    142305, 147616, 199336, 225081, 81144, 63934, 199666, 23645, 97516, 41463, 156528, 102174,
    145881, 145889, 55450, 78263, 63982, 5075, 4584, 269323, 139072, 199439, 13728, 112707,
    152740, 14161, 64387, 237212, 176427, 259413, 65547, 276322, 308592, 176450, 272546, 139647,
    301992, 305351, 133063, 179558, 301352, 278308, 291032, 218876, 24196, 306860, 242774, 140258,
    317196, 38010, 143001, 16041, 126165, 286516, 275032, 220639, 265484, 291347, 251452, 44931,
    311267, 245393, 150176, 19502, 248518, 180149, 185330, 150529, 203031, 178749, 162949, 74484]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 35093, 71, 25404, 70064, 277974, 58941, 75918, 108768, 59262, 673, 198505, 217489, 181678,
    27267, 47131, 142223, 192, 163157, 20881, 35508, 26040, 35604, 1495, 21077, 74891, 146918,
    72669, 252262, 116774, 52897, 107556, 72468, 10111, 23154, 60661, 146282, 54683, 194098,
    34104, 63115, 102940, 242035, 199884, 182614, 18953]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 35093, 71, 25404, 70064, 38718, 277974, 58941, 69949, 108768, 198505, 673, 198428, 27267,
    123600, 192, 52136, 26040, 74891, 20221, 48041, 21131, 47348, 59647, 118249, 102588, 75138,
    60736, 168901, 10111, 47762, 23154, 54683, 63115, 179279, 129427, 121750, 72345, 241635,
    83975, 199884, 233179, 91961, 18953]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [240041, 58941, 69929, 217489, 92305, 115914, 75918, 25434, 25404, 70198, 118949, 47131, 59262,
    673, 70064, 184919, 26410, 181678, 53, 116237, 173695, 192, 52897, 76693, 163157, 75138,
    74891, 27612, 146771, 224332, 146918, 11929, 464, 35610, 22159, 47630, 85391, 72468, 29469,
    2027, 146823, 224399, 63115, 175697, 222372, 62706, 263166, 61800, 169137, 22864, 98809,
    139885, 323964, 126067, 155757, 164689, 323704, 281302, 45028, 248533, 197932, 297513]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 79156, 71, 69929, 35174, 25404, 230863, 277974, 223023, 115914, 69941, 108768, 110155,
    25434, 109801, 207893, 47129, 59262, 219, 50753, 198428, 246007, 59647, 102588, 181678,
    273754, 224332, 146918, 54683, 100777, 20221, 51820, 76693, 48041, 47348, 85391, 59621, 28620,
    75138, 10111, 23154, 75428, 129427, 138691, 55550, 169137, 22864, 174028, 199884, 91973,
    194724, 18953]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [81880, 25277, 8120, 8165, 94364, 53, 20220, 224031, 20320, 166044, 203145, 38719, 35516, 25513,
    185594, 51768, 25785, 49459, 184060, 47600, 203166, 206545, 207899, 192673, 51922, 115931,
    240404, 20800, 109824, 8405, 59262, 432, 25816, 464, 20492, 8570, 230873, 304255, 59464,
    20745, 217058, 33465, 240921, 231921, 36362, 85283, 28597, 115892, 20592, 59385, 211193,
    95874, 76782, 32775, 1112, 245991, 123140, 93375, 59687, 217201, 28878, 77122, 47630, 1057,
    70895, 1896, 116801, 93417, 77004, 28638, 31930, 52301, 137048, 21102, 77817, 144182, 1368,
    145688, 52897, 95974, 95997, 84791, 33602, 52535, 221547, 191002, 9800, 228312, 9330, 9759,
    59805, 26381, 277671, 94176, 194205, 60362, 145285, 48417, 70934, 110005, 35951, 123884,
    85630, 1495, 91507, 288945, 232079, 102408, 36601, 21536, 205981, 39727, 52693, 144448, 26073,
    27574, 1356, 25971, 120641, 28778, 79863, 151070, 9695, 168067, 96048, 2072, 60987, 29507,
    155184, 166700, 131456, 85391, 72386, 143611, 124144, 91376, 279293, 229299, 168912, 100642,
    21779, 221688, 110571, 272336, 261575, 33644, 197068, 146832, 22400, 33725, 190592, 71450,
    10594, 131437, 100581, 185697, 224264, 197023, 3120, 72435, 75198, 168900, 168092, 169227,
    29469, 217224, 60941, 240133, 30043, 118587, 2055, 240211, 111232, 49600, 48016, 230246,
    214184, 60747, 1955, 261627, 138491, 145999, 198041, 279503, 116861, 232048, 11235, 123637,
    10176, 29651, 232382, 11921, 62149, 163457, 48887, 2674, 48133, 263464, 53958, 49627, 229410,
    236959, 13392, 131677, 205799, 4301, 5025, 169439, 97597, 232286, 71581, 143504, 249824,
    122199, 83859, 141666, 120813, 141686, 83349, 218258, 100495, 163838, 136993, 108635, 34123,
    157980, 163859, 23451, 158559, 102940, 265395, 61618, 97143, 231307, 34169, 86923, 204845,
    100901, 30359, 240820, 124675, 3853, 248312, 124346, 163928, 124919, 144113, 244031, 230498,
    40262, 40697, 23530, 22610, 81049, 179310, 131693, 79438, 63374, 96565, 206170, 96585, 62595,
    175697, 199336, 40921, 225063, 124518, 147650, 86690, 168866, 131763, 305076, 185982, 265288,
    71183, 76065, 61830, 11580, 105443, 71616, 224980, 41162, 165556, 97754, 323972, 259152,
    83385, 172406, 237081, 54751, 163434, 144641, 169604, 240153, 303761, 175469, 199592, 86481,
    204829, 3704, 248364, 80689, 124355, 13308, 36171, 189952, 189058, 49010, 242218, 152461,
    40941, 199711, 266450, 116696, 232307, 118649, 147412, 208427, 37843, 135389, 55732, 64019,
    75589, 109033, 237878, 139207, 101132, 137383, 87569, 139330, 312388, 257775, 300572, 186268,
    73211, 246402, 49143, 249985, 105790, 301684, 189988, 208879, 169813, 109642, 317503, 238038,
    132446, 64782, 5388, 323994, 225461, 282899, 206843, 65029, 254296, 109183, 290906, 266857,
    318890, 139482, 220067, 148071, 284336, 281760, 291746, 299355, 314776, 310935, 65475, 314037,
    23983, 308606, 321552, 308614, 98773, 179549, 200653, 322061, 319695, 5759, 235260, 292997,
    85045, 138056, 269572, 159923, 198162, 109418, 159964, 15136, 297031, 182653, 274628, 276276,
    80077, 266978, 300681, 314793, 112802, 186645, 33381, 307794, 37912, 211995, 288403, 160209,
    318926, 112918, 240862, 6041, 42758, 295263, 240705, 278349, 113006, 278358, 56412, 300741,
    165956, 220290, 113036, 295778, 95411, 133308, 6212, 314250, 307539, 133381, 113086, 291083,
    320845, 140128, 200964, 6532, 176821, 286729, 81539, 279669, 291102, 36273, 229902, 140235,
    311822, 310503, 288669, 197294, 153122, 320542, 209661, 148677]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [222008, 133596, 257516, 278467, 88673, 143342, 258209, 276929, 148936, 173040, 244974, 201340,
    265474, 153321, 252909, 16197, 279366, 92151, 272842, 226444, 266363, 190891, 284423, 180332,
    149166, 137858, 228598, 216953, 58088, 298795, 324005, 274015, 192369, 231668, 128782, 74131,
    297372, 297399, 18041, 315900, 213960, 18284, 320669, 58329, 221169, 251426, 165178, 294246,
    31518, 99289, 324024, 189111, 271883, 227417, 259130, 202576, 184277, 183286, 202640, 78871,
    31536, 272096, 178253, 290764, 90751, 78977, 109758, 196831, 202755, 127692, 207622, 275612,
    19245, 135050, 299634, 279066, 99799, 248078, 150176, 150200, 324041, 317321, 74333, 107279,
    188919, 323628, 310434, 31620, 298997, 156276, 150622, 128142, 171756, 91079, 276293, 268725,
    268043, 45619, 211112, 128204, 228139, 323644]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [20090, 28276, 58960, 25243, 58941, 20206, 47153, 115777, 25332, 123588, 92354, 25434, 231872,
    84, 100210, 20341, 184421, 102557, 91141, 27445, 8263, 145174, 32872, 118949, 245, 51778,
    198504, 32723, 82269, 28446, 20877, 48439, 154002, 142815, 118661, 597, 95901, 244571, 8714,
    223810, 39368, 51830, 206574, 52635, 79239, 151202, 102565, 25833, 102368, 224152, 52354,
    203332, 25996, 52180, 21077, 74655, 29097, 48732, 247954, 46176, 1646, 27535, 122339, 156671,
    27758, 50030, 47219, 22180, 9196, 217122, 110141, 116161, 241870, 181509, 8452, 52845, 48468,
    74854, 21259, 35645, 109969, 29115, 52816, 1567, 48581, 310108, 224176, 60421, 75094, 26143,
    189842, 72544, 194224, 25448, 192725, 92396, 92404, 21651, 10054, 145371, 116237, 154359,
    76873, 79925, 10855, 53183, 197044, 92565, 38983, 109443, 156467, 146513, 192754, 71210,
    198699, 35259, 222679, 32792, 218177, 28739, 20881, 46234, 85550, 82656, 155088, 151869,
    71806, 4829, 208024, 166161, 276504, 53595, 180283, 82288, 248288, 55845, 172511, 167321,
    240265, 118769, 78138, 4957, 83201, 54068, 223413, 199358, 169131, 73020, 62842, 249867,
    11556, 232184, 174013, 54118, 29987, 120849, 261251, 45815, 76974, 107556, 173784, 151356,
    26446, 91416, 151427, 75305, 281629, 10166, 288797, 22512, 29318, 96987, 268346, 296891,
    23392, 97106, 214350, 29336, 229386, 276380, 199250, 40634, 86976, 128443, 151605, 78101,
    83714, 77618, 12351, 36005, 124445, 279458, 274141, 121542, 111089, 37642, 224899, 144689,
    246141, 224928, 174952, 27930, 96765, 246305, 116733, 118628, 152640, 22935, 124861, 55661,
    138892, 172648, 122660, 141699, 112059, 318448, 97976, 321435, 147724, 5301, 238096, 132623,
    5651, 148221, 200676, 320279, 139646, 170045, 172821, 322315, 292739, 225837, 214950, 272254,
    15286, 15397, 279582, 256728, 81443, 15422, 279591, 220195, 308770, 81526, 293311, 6455,
    293330, 37990, 143359, 286434, 6970, 275056, 149073, 24529, 140543, 58123, 161992, 165129,
    90505, 282314, 156111, 294953, 318573, 202777, 320703, 19559, 180162, 193666, 268220, 228017,
    51408, 45614, 249162, 249695, 45660]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 75777, 76648, 8146, 47958, 164, 198460, 145166, 230852, 115849, 150910, 70159, 8519, 93300,
    48376, 48485, 248223, 150803, 75978, 37330, 28453, 51901, 79609, 21367, 80300, 230822, 80493,
    81961, 41200, 306263, 13059, 123658, 204535, 142843, 9307, 39675, 25941, 145636, 39546, 85455,
    100592, 1075, 287163, 74754, 72529, 86826, 222728, 276056, 83510, 276746, 108952, 81028,
    232476, 51021, 49646, 41098, 116713, 4553, 138859, 2981, 272280, 63699, 4683, 228298, 314488,
    81374, 87964, 285279, 294356, 228504, 186898, 259829, 201038, 324057, 294123, 221323, 318585]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75777, 8146, 76683, 198460, 189183, 47958, 115849, 20629, 33548, 230852, 197999, 48368, 47136,
    79845, 82217, 150910, 100592, 150803, 8519, 93302, 145490, 28453, 45751, 49498, 39524, 230822,
    198853, 41200, 51901, 9307, 25941, 21367, 85455, 36745, 80300, 80493, 311441, 156890, 13059,
    147390, 79609, 39675, 145636, 165497, 52881, 52934, 52424, 70572, 181592, 287163, 72529,
    22249, 228368, 276056, 61915, 179230, 206387, 10392, 29217, 45914, 93609, 230940, 117353,
    82641, 235573, 97609, 158809, 206677, 104955, 12810, 246326, 4553, 138859, 272280, 146673,
    63699, 4683, 302201, 205382, 186898, 34690, 280343, 90351, 173306, 294123]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [75777, 76648, 76683, 51734, 198460, 164, 145166, 48034, 20629, 192647, 33548, 123741, 116136,
    48376, 130375, 150803, 253914, 109847, 74686, 74709, 51901, 48485, 142843, 39524, 203203,
    28453, 79609, 70169, 20439, 204535, 9307, 92715, 85455, 80493, 81961, 222728, 62433, 211956,
    49498, 1047, 52409, 9059, 165497, 1443, 52343, 1075, 80300, 118613, 74754, 91522, 22249,
    61915, 249631, 306263, 241434, 185393, 93609, 36159, 193328, 276746, 87255, 108952, 182192,
    81028, 146371, 40791, 117353, 119930, 218713, 83852, 41098, 246326, 138859, 228298, 314488,
    287641, 294356, 88139, 88149, 312518, 194778, 228504, 186898, 259829, 201038, 324057, 246788,
    300820, 179677, 34700, 294123, 221323, 318585, 100196]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [204282, 76683, 47958, 51734, 164, 198460, 20629, 123741, 85110, 51562, 33548, 48328, 48376,
    82217, 303, 74686, 423, 70169, 230822, 75918, 28453, 51901, 49498, 39524, 52375, 52510, 9307,
    253262, 52252, 311441, 198853, 107620, 306263, 211956, 253914, 184086, 52424, 92715, 52343,
    52513, 122321, 36745, 80560, 22249, 222728, 61915, 265545, 206387, 185393, 55875, 193328,
    276746, 182192, 83219, 117353, 83852, 228502, 246788, 300820, 179677, 201221, 195244, 82389,
    127342, 211688, 173306]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20090, 115849, 25243, 58941, 20206, 25761, 58978, 123588, 165454, 115777, 25434, 51562, 47958,
    20341, 85110, 47131, 48328, 184421, 51734, 32872, 231872, 79845, 118949, 93275, 20877, 47136,
    75918, 51897, 28446, 118661, 33548, 82217, 153989, 95901, 102368, 95139, 79618, 45751, 193240,
    82783, 229173, 120287, 423, 8452, 206346, 116237, 76945, 104218, 47982, 145490, 9347, 287163,
    93344, 52424, 52510, 310108, 241870, 39729, 311441, 71210, 70754, 22159, 145636, 45938, 1646,
    163302, 48081, 70572, 163326, 92715, 28739, 207808, 75094, 48613, 221710, 146012, 47406,
    59579, 9009, 151789, 107556, 36745, 169211, 107620, 61915, 158164, 194410, 85753, 279458,
    192754, 39524, 20881, 46234, 60878, 129703, 151946, 179230, 276508, 180283, 248688, 48854,
    93114, 93609, 13081, 268346, 23392, 104984, 182124, 290732, 276757, 259625, 121542, 72187,
    236189, 146428, 82641, 12465, 224899, 223413, 156715, 97503, 263811, 156467, 62842, 154174,
    83321, 5057, 218568, 104955, 246326, 152640, 63697, 91375, 22249, 294006, 151437, 257720,
    281629, 10581, 245425, 119174, 55845, 240569, 193328, 3918, 86976, 12269, 55297, 131893,
    214389, 257753, 211283, 246141, 156524, 97609, 246313, 206677, 269369, 306279, 116733, 147390,
    63643, 29987, 124861, 239465, 214529, 97771, 186156, 261719, 318448, 291692, 242436, 321435,
    284312, 320912, 102213, 147768, 51233, 308574, 132623, 248655, 316386, 148221, 268608, 91921,
    323160, 142617, 170045, 47537, 322315, 305351, 292739, 225837, 322804, 235317, 66120, 279591,
    205382, 281479, 308770, 125959, 207036, 274798, 130674, 280959, 314851, 181543, 140358,
    201221, 252893, 308819, 275056, 34690, 126407, 280341, 82389, 161996, 24840, 247621, 323704,
    281302, 318573, 118495, 202777, 79567, 313210, 275618, 123041, 190466, 193219, 121404, 51408,
    295584, 47044, 298900, 108549, 256344]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28276, 58960, 8146, 47153, 230852, 84, 245, 91141, 27445, 82269, 48439, 192, 145174, 59092,
    8519, 181592, 58957, 102557, 244571, 212069, 47699, 22180, 597, 206574, 29099, 223810, 21651,
    85353, 100592, 122339, 198610, 52354, 189842, 21077, 272305, 25448, 59143, 8714, 999, 39675,
    21367, 47727, 29115, 25996, 253262, 80300, 82656, 71806, 189183, 102565, 154516, 10054,
    222679, 151202, 52816, 82273, 76873, 224176, 282543, 60421, 26143, 76803, 27758, 77102, 53595,
    230940, 63115, 249867, 172648, 145371, 47219, 151147, 46176, 154359, 74854, 52934, 109969,
    1567, 246207, 137168, 91416, 4829, 224283, 208024, 269292, 10392, 137307, 146911, 86255,
    82288, 248288, 108616, 96987, 242035, 199250, 40634, 240265, 77573, 199117, 111658, 117353,
    73020, 292561, 131998, 11556, 232184, 54118, 138859, 120863, 55661, 13723, 14058, 112059,
    261251, 64035, 97976, 147724, 5301, 323534, 204229, 214950, 272254, 15286, 279582, 220195,
    24452, 148797, 67094, 140543, 127303, 58123, 161975, 320705, 239266, 228017, 249162, 268079]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [28276, 240041, 69929, 8146, 277661, 91141, 75821, 145174, 8519, 192, 59092, 214113, 58957,
    258823, 181592, 20298, 198526, 25918, 142815, 21651, 51644, 223810, 272305, 25848, 39675,
    230389, 228206, 198699, 47727, 1665, 110141, 21308, 27410, 207321, 189183, 25448, 59143,
    85353, 100592, 9706, 217149, 71806, 32347, 108887, 21367, 96034, 52816, 1567, 282543, 76803,
    189842, 248666, 72468, 269292, 77102, 261531, 230940, 63115, 999, 52375, 47219, 151147, 74854,
    52934, 91355, 183673, 241884, 60086, 82656, 137168, 268309, 224283, 83478, 146907, 86255,
    22428, 306268, 29610, 82288, 40545, 248288, 10680, 151291, 118731, 11339, 54767, 32042, 62165,
    242035, 317468, 111658, 111716, 151757, 13728, 271096, 64347, 200256, 14568, 306798, 98207,
    214814, 319489, 65158, 323534, 209173, 209195, 204229, 284354, 133063, 279582, 129510, 34611,
    125950, 50391, 148797, 209835, 161975, 185251, 179978, 307375, 44944, 99408, 45085, 230639,
    263003, 19231, 128943, 102302]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204282, 28276, 198460, 58960, 92354, 20629, 20298, 27445, 48439, 245, 51778, 84, 76683, 244571,
    102557, 8263, 214113, 91141, 253914, 25448, 597, 272305, 48376, 102565, 70169, 223810, 25996,
    228206, 29115, 76873, 60389, 110141, 29099, 92388, 92404, 47219, 22180, 82273, 253262, 52252,
    181509, 169587, 10054, 151202, 109969, 71107, 282543, 156671, 217149, 146911, 11339, 198504,
    39368, 52409, 247954, 71082, 48468, 74854, 35645, 240807, 183665, 122321, 9196, 224176,
    252121, 155088, 11006, 92565, 22328, 82288, 248288, 86344, 96987, 80671, 172511, 62165, 40634,
    151605, 112364, 274141, 117353, 144689, 73020, 292561, 211956, 272400, 97976, 147724, 5301,
    228502, 81526, 285516, 316234, 195244, 211688, 178379]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [204282, 28276, 58960, 69929, 35857, 224064, 75821, 82269, 245, 76683, 214113, 51804, 8263,
    123600, 84, 102553, 25448, 223810, 25996, 20298, 198504, 51876, 25918, 261483, 9710, 217149,
    80550, 272305, 228206, 180622, 169587, 8471, 20561, 108887, 10054, 85353, 109969, 29115,
    39505, 156671, 261531, 131522, 158130, 52409, 50030, 71082, 52513, 240807, 183673, 224176,
    60086, 173784, 93537, 85633, 11006, 75249, 119848, 83478, 27772, 254050, 94652, 22428, 253985,
    63096, 54767, 32042, 54068, 40878, 117353, 271917, 73020, 151757, 246394, 11556, 64347, 14568,
    225407, 98207, 319489, 209173, 209195, 204235, 194961, 285516, 211688, 320406, 178379, 128943,
    102302]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [204282, 58960, 25243, 25259, 198460, 25332, 92354, 25582, 231872, 219205, 164, 76683, 51734,
    123741, 20629, 184421, 102557, 245, 32872, 8263, 27445, 75918, 48376, 118661, 32723, 81941,
    237455, 51755, 79301, 51778, 102565, 217459, 51901, 33548, 70169, 84, 25650, 95901, 102368,
    597, 8452, 49498, 59284, 214134, 198504, 25833, 163175, 74686, 20457, 29097, 192703, 52252,
    423, 203332, 206340, 25996, 145073, 60204, 310108, 253262, 181509, 28453, 33508, 224152,
    122321, 110141, 110216, 156671, 94369, 196984, 223810, 50904, 79340, 76974, 217122, 857,
    33652, 123841, 217149, 39368, 71210, 92404, 52375, 59593, 780, 219265, 104519, 168738, 224176,
    33669, 207326, 74717, 142843, 39524, 45926, 116136, 52343, 52510, 1646, 29115, 22180, 9196,
    203401, 20690, 104463, 47406, 52409, 10054, 52813, 35259, 52845, 154359, 48468, 203351, 35645,
    92715, 21286, 109969, 207808, 221710, 79703, 172210, 223917, 156936, 86860, 41361, 279506,
    83219, 119930, 263811, 1047, 50030, 9324, 92804, 52513, 94479, 120629, 52816, 154383, 61169,
    142874, 22249, 208024, 222728, 156734, 61915, 10166, 131440, 120103, 147535, 41266, 163525,
    86344, 208176, 55845, 30302, 29336, 314199, 83657, 166755, 219404, 37458, 212649, 172546,
    240439, 276746, 199250, 40634, 55145, 103345, 175487, 83714, 4957, 62433, 13385, 112364,
    279458, 61650, 117353, 213733, 260542, 252749, 175822, 62842, 246388, 211956, 145371, 116237,
    71082, 36642, 107556, 301024, 151356, 224522, 206602, 91416, 92565, 151437, 198059, 306263,
    107586, 241434, 29318, 213562, 13108, 55875, 36159, 80671, 269309, 95374, 214350, 183727,
    32945, 182149, 143146, 95650, 213590, 102110, 92614, 117181, 229007, 96491, 40251, 101817,
    86976, 276765, 151605, 182192, 97352, 40753, 146371, 78138, 77618, 83201, 36005, 22668,
    124445, 259625, 131937, 62568, 37642, 80773, 224899, 144689, 246141, 86612, 246297, 271917,
    83852, 235586, 146513, 249602, 278205, 272400, 289098, 208734, 304512, 14275, 172697, 200201,
    312478, 216540, 14600, 200304, 238096, 308574, 132623, 293172, 125300, 283586, 65402, 182514,
    274560, 174111, 268607, 209173, 15397, 206250, 15422, 279591, 33081, 228502, 6051, 284396,
    6075, 66504, 226213, 231419, 117548, 56586, 6455, 201038, 293330, 246788, 269868, 141991,
    179677, 316234, 37990, 140358, 201221, 321245, 312958, 43647, 204488, 155693, 195244, 143359,
    58123, 324067, 300076, 211688, 173306, 171437, 165121, 58402, 297650, 320778, 31477, 305825,
    309368, 243610, 69074, 294953, 69100, 183321, 318573, 234505, 202777, 320703, 19502, 319679,
    214023, 157436, 162844, 25112]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [20090, 75777, 28276, 20206, 100210, 25434, 76648, 82236, 31788, 79609, 58941, 123588, 25448,
    79239, 59418, 154002, 91141, 145166, 74854, 95274, 74655, 223961, 85455, 91159, 204535, 48732,
    247954, 151202, 61147, 28446, 203203, 52354, 138217, 47219, 9059, 165497, 32792, 1567, 150957,
    143046, 173836, 75414, 185393, 296891, 4931, 87255, 78101, 108952, 321435, 264006, 186898,
    84399, 324057, 221323, 153824]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [20090, 28276, 25434, 20206, 48328, 51562, 76648, 51804, 272305, 74655, 82217, 28553, 58941,
    123588, 25448, 214113, 154002, 303, 85110, 74854, 59418, 39505, 194212, 48732, 52354, 247954,
    52424, 82273, 71107, 265545, 180283, 78101, 154174, 245464, 28446, 95799, 228206, 45815,
    47219, 151202, 240807, 48581, 311441, 146012, 173836, 29071, 75480, 82641, 249434, 306348,
    27930, 249867, 321435, 248655, 127342]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [8093]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [8093]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204282, 69929, 25243, 25259, 25434, 198460, 123588, 58978, 25315, 51562, 25761, 20298, 322,
    165454, 164, 51804, 76683, 47129, 303, 20629, 75918, 32872, 48376, 93275, 47119, 75861, 51734,
    231872, 224064, 211143, 219205, 8263, 272305, 198000, 245, 33548, 84, 102553, 198504, 118661,
    48396, 51897, 153985, 198526, 70543, 95901, 79634, 193240, 28553, 228206, 231191, 214113,
    74717, 70169, 192703, 74686, 95813, 423, 123600, 120287, 52375, 181509, 20561, 229173, 25996,
    178973, 22180, 185666, 857, 76873, 60389, 180622, 196984, 311441, 8471, 92404, 47406, 1132,
    52424, 183665, 780, 123841, 36530, 217149, 102368, 224152, 52409, 21286, 39505, 60196, 265545,
    50030, 116237, 70813, 45938, 145466, 122321, 71115, 207808, 224176, 154738, 169587, 53821,
    163895, 154166, 10054, 9324, 50904, 206340, 151151, 71082, 154359, 52510, 52513, 240807,
    46223, 109969, 29115, 144447, 194179, 240193, 151356, 11006, 61915, 173836, 85753, 10581,
    41266, 95374, 144513, 277308, 83624, 117128, 219404, 37458, 169616, 101817, 3918, 13385,
    256997, 117353, 62630, 207443, 73020, 245464, 39524, 45926, 39860, 92715, 52343, 45978, 72401,
    224522, 169211, 49991, 22249, 119848, 151946, 52997, 10680, 241434, 86860, 147535, 104692,
    78012, 55845, 55875, 182124, 245133, 29336, 184573, 183727, 142300, 32945, 166755, 32065,
    107824, 279506, 117181, 72826, 224492, 103344, 204697, 175487, 212163, 79996, 78130, 4957,
    83201, 40770, 13434, 131522, 268761, 82641, 224899, 246141, 260542, 246297, 306348, 271917,
    211956, 103563, 272400, 291692, 191563, 307584, 143887, 208814, 191582, 14424, 263270, 159310,
    191595, 51233, 311682, 310572, 248641, 293172, 139451, 125300, 283586, 281805, 250147, 209173,
    215049, 206250, 164526, 228502, 170377, 198214, 284396, 242816, 197788, 66504, 298728, 160438,
    226213, 316475, 56621, 212676, 238431, 316234, 148667, 140358, 201221, 317950, 309930, 211688,
    320778, 305825, 165225, 300396, 162469, 248494, 323683, 167902, 90643, 69100, 263003, 162587,
    202777, 256496, 192507, 19454]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [20090, 20206, 58960, 92354, 184421, 48328, 224062, 25650, 20877, 8452, 25448, 597, 51778,
    47958, 20457, 27445, 223810, 28446, 123741, 154584, 104463, 110141, 25582, 28453, 102565,
    25833, 29099, 203332, 9196, 310108, 36745, 112364, 48468, 107556, 28739, 20881, 241827, 60086,
    61169, 208024, 248288, 48854, 40634, 36005, 259625, 279458, 213733, 144689, 252749, 246388,
    97609, 321435, 284312, 308574, 132623, 182514, 33081, 81526, 37986, 43647, 301489, 162844]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [20090, 115849, 20206, 35857, 59209, 48326, 8452, 20877, 82783, 47958, 20457, 123741, 28446,
    51876, 253515, 85457, 76893, 261483, 184919, 60464, 48081, 310108, 36745, 85633, 72565, 32042,
    145025, 22018, 117407, 244038, 35845, 29099, 108887, 48468, 91355, 168774, 52871, 151789,
    28739, 241827, 60086, 218254, 61169, 48613, 39987, 129703, 22997, 94652, 40545, 48854, 108616,
    131893, 243926, 259625, 279458, 40878, 96678, 246394, 64347, 64733, 308574, 132623, 316544,
    232868, 14833, 33081, 125950, 81526, 280955, 79567, 309788, 108704]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [8093]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [207104, 100217, 35857, 48326, 28838, 59209, 70264, 81940, 230863, 47958, 141208, 82783, 123741,
    25660, 82754, 8643, 790, 59284, 253515, 49555, 91355, 217577, 76893, 51876, 25833, 261483,
    184919, 142843, 60464, 203332, 48468, 85457, 837, 143736, 36745, 85633, 286549, 230935,
    145025, 22018, 117407, 244038, 116010, 29099, 104463, 108887, 1408, 145606, 52871, 241827,
    60086, 218254, 75182, 83145, 190573, 244589, 72565, 94652, 40545, 30213, 172451, 105074,
    54931, 12112, 48158, 32963, 4112, 40833, 206582, 12456, 252749, 246394, 64347, 225531, 232868,
    14833, 209470, 81526, 43305, 254908, 43647, 212435, 19040, 320714]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [204282, 8120, 20146, 49424, 69929, 25434, 165454, 25761, 8238, 272305, 20298, 47958, 184060,
    20258, 198000, 92305, 51730, 70198, 115914, 150908, 47131, 75918, 70264, 141208, 51922, 423,
    79232, 82783, 47599, 207919, 36630, 224064, 198526, 70543, 20492, 51876, 214113, 228206,
    59165, 59262, 150789, 109832, 108570, 28421, 81940, 8471, 8564, 193232, 153985, 530, 39331,
    218096, 142825, 85309, 184919, 47974, 145215, 84810, 8749, 261483, 178940, 74727, 48011,
    118572, 229173, 121988, 85252, 20663, 151151, 110005, 1368, 52897, 85391, 76893, 85626, 21536,
    76945, 28878, 104218, 143736, 28905, 296834, 219242, 230822, 120287, 52375, 9710, 191002,
    168803, 20930, 151124, 71214, 207306, 151789, 144443, 26381, 9822, 96034, 91355, 183673,
    166491, 217149, 52510, 36745, 185631, 243883, 311441, 1408, 59687, 85355, 116815, 50914, 9516,
    70926, 1896, 39860, 61155, 93537, 138491, 77432, 131388, 2027, 61932, 155184, 85793, 138331,
    253973, 91445, 46013, 124172, 94195, 86124, 72534, 60878, 151251, 22249, 217224, 181946,
    151895, 189731, 119848, 22997, 197045, 83478, 85753, 223917, 198976, 85777, 143807, 26649,
    237521, 22428, 253985, 306268, 154108, 10680, 268086, 105074, 259587, 107824, 237797, 77560,
    230712, 102983, 3918, 263466, 224660, 79996, 87277, 55413, 4112, 145025, 63379, 105286,
    193499, 63915, 147616, 12465, 165749, 131346, 84853, 169211, 1707, 265272, 51338, 280378,
    60849, 75213, 85633, 197553, 77960, 21808, 79874, 85775, 151437, 26512, 257436, 72610, 26205,
    304942, 53488, 116908, 61074, 280334, 124609, 2361, 174927, 51476, 111246, 11255, 36895,
    108862, 85957, 11929, 100683, 29730, 54767, 32042, 23451, 62165, 2512, 54871, 83624, 175469,
    184855, 83657, 142300, 208527, 219404, 41705, 249885, 2669, 248730, 224492, 144113, 244029,
    86976, 117197, 12269, 77593, 107895, 40770, 219476, 278146, 131522, 50993, 206657, 96642,
    142305, 175697, 222372, 225081, 62739, 207443, 151757, 27630, 154166, 246394, 76057, 112648,
    61800, 173511, 166634, 83145, 102779, 230729, 206729, 244814, 222705, 2380, 199180, 110814,
    182084, 39951, 34044, 85925, 96374, 111302, 157872, 55816, 163838, 138551, 63096, 211353,
    163434, 165760, 224589, 37377, 290732, 169587, 54835, 117128, 197220, 116632, 208505, 212999,
    97223, 199623, 158302, 182065, 37506, 230498, 266719, 63374, 26904, 147149, 236189, 5025,
    119933, 32977, 63934, 79713, 306348, 156467, 96678, 111948, 254050, 29566, 85884, 248594,
    137096, 10581, 232382, 194446, 61611, 278080, 124278, 103155, 108919, 241405, 144210, 2590,
    204845, 54983, 13985, 224928, 298636, 197601, 48190, 232286, 86690, 199712, 112528, 14071,
    143187, 231523, 81228, 139108, 320749, 261719, 284279, 30760, 199894, 158900, 237878, 105523,
    36251, 232632, 175911, 64347, 64387, 5171, 200111, 251936, 87661, 125180, 300572, 307584,
    142958, 174049, 218776, 64434, 324081, 200117, 168214, 296070, 308528, 219871, 176037, 236646,
    172704, 5257, 206215, 320852, 125266, 242416, 14424, 186331, 190016, 281708, 242432, 179383,
    324107, 191595, 276384, 317503, 165907, 102213, 214820, 186369, 248924, 132523, 314689,
    313970, 322460, 263966, 219190, 236270, 166931, 311682, 248641, 190048, 139436, 324117,
    176232, 304360, 316544, 108182, 268224, 311514, 65158, 186465, 84160, 192951, 225635, 84176,
    273796, 291539, 5720, 193389, 197716, 14911, 242539, 308592, 169918, 198145, 252830, 132861,
    172769, 200622, 222594, 204235, 109250, 200653, 225794, 203756, 300681, 314793, 218876,
    274181]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [306856, 88252, 298040, 242701, 133219, 73566, 34611, 276808, 289955, 34636, 15541, 262099,
    130638, 310657, 139966, 94317, 314053, 253605, 240705, 314071, 120877, 242816, 297865, 197788,
    238225, 137615, 81490, 236534, 309566, 280814, 66534, 15709, 125950, 308770, 200895, 194961,
    320513, 121850, 274798, 66600, 299117, 50391, 27079, 209532, 316475, 51296, 15761, 282994,
    250529, 293344, 295950, 274903, 312219, 275817, 24391, 167597, 155577, 239646, 257516, 252303,
    126165, 148824, 266559, 246863, 285551, 263596, 195221, 309930, 269888, 265484, 261326,
    155743, 120983, 179716, 259941, 226404, 89193, 67718, 283406, 7171, 89298, 67775, 134122,
    187465, 211527, 134161, 79770, 260075, 205582, 260095, 44020, 119449, 315030, 323348, 57500,
    317710, 190181, 306081, 195603, 161606, 258362, 119477, 307985, 275464, 57740, 300929, 268512,
    222824, 294544, 314127, 74012, 290198, 136709, 311957, 313732, 24663, 258412, 220954, 180891,
    128761, 130741, 243234, 192369, 304855, 187969, 253089, 175098, 34874, 288303, 18171, 101910,
    267756, 58342, 251452, 243547, 294246, 223796, 270699, 99230, 162322, 258577, 99289, 271673,
    297910, 162379, 218063, 106827, 215966, 314135, 315392, 18545, 234410, 202576, 95787, 248494,
    162518, 47934, 323704, 99408, 188127, 202640, 45028, 45085, 288759, 78942, 263003, 222122,
    18934, 81759, 287485, 178379, 213321, 311580, 207624, 221396, 268296, 324134, 323614, 35449,
    234591, 123041, 248064, 128943, 38661, 273722, 102298, 94339]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [20090, 81880, 38696, 25243, 20220, 8165, 25277, 35857, 58957, 115849, 8146, 53, 38719, 192673,
    51566, 115892, 75821, 28446, 20877, 123588, 45714, 115777, 94364, 185594, 464, 45749, 231872,
    25315, 207899, 20272, 33548, 20654, 25918, 25848, 95874, 49459, 47136, 102368, 58978, 145216,
    20592, 33465, 8778, 223810, 59385, 20206, 36601, 96000, 173695, 217478, 287163, 116237, 47723,
    163298, 207808, 241846, 38748, 621, 74854, 92715, 232079, 217201, 277671, 47406, 145636,
    39505, 179230, 229339, 179195, 123140, 9695, 102408, 222672, 47630, 1665, 168774, 85572, 9009,
    185697, 60747, 22232, 158164, 194410, 146823, 276508, 45870, 151291, 100581, 54751, 62123,
    37535, 144538, 280481, 13396, 54068, 179317, 40878, 111716, 83859, 231507, 83321, 39524,
    108887, 1057, 45938, 45978, 77122, 72435, 83445, 60941, 268309, 100502, 154095, 21779, 279503,
    257720, 281619, 217274, 10567, 40545, 48016, 108616, 29311, 268546, 268346, 237081, 230273,
    189836, 131693, 199336, 147650, 175800, 158130, 305076, 214529, 278188, 105586, 320902, 14568,
    14582, 306798, 98207, 319489, 51233, 208947, 5388, 261931, 65121, 291944, 293204, 139545,
    305172, 322061, 102483, 264208, 203732, 323833, 205382, 259896, 140358, 223042, 262333,
    155757, 164689, 58088, 324005, 255764, 161996, 221169, 24840, 127637, 281302, 230639, 320807,
    309788, 275618, 107094, 267890, 245393, 25088, 190466, 323628, 178749]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [69902, 47073, 27238, 58941, 166044, 51768, 203145, 192, 91141, 118949, 8405, 47193, 25513,
    181592, 189183, 51897, 240404, 204558, 27410, 21367, 145688, 39675, 70895, 228312, 20881,
    151070, 145285, 207830, 48613, 265518, 120520, 224559, 230940, 26790, 40262, 48678, 97535,
    25816, 999, 145457, 211201, 1495, 107556, 241884, 110141, 224264, 279293, 261627, 74913,
    224283, 104651, 154947, 252262, 34123, 110996, 158559, 242035, 317468, 48135, 236959, 151682,
    83821, 249824, 272438, 14545, 321435, 282581, 214814, 209195, 211995, 288403, 287761, 318926,
    185251, 94083, 18274, 44944, 81735, 247708, 308483, 188246, 310434]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [69902, 47073, 27238, 70116, 20582, 79156, 236040, 32660, 254, 192, 95128, 48444, 118949,
    115862, 8405, 47193, 8882, 189183, 181592, 91141, 204558, 193968, 95969, 184430, 20608,
    230407, 85478, 224219, 60418, 221596, 997, 241884, 80492, 224332, 120520, 230940, 138610,
    26790, 97535, 145606, 39687, 52512, 48105, 172137, 218254, 74913, 224283, 26637, 104651,
    154947, 190724, 63735, 252262, 231443, 211251, 78090, 48678, 244046, 83821, 199666, 41463,
    145889, 83304, 156556, 14545, 64733, 214814, 212663, 143001, 282054, 94083, 165297, 90648,
    247708, 202944, 150529, 203031]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [69894, 25259, 27238, 224031, 8263, 51768, 75861, 32872, 95901, 240404, 8882, 203145, 84,
    219205, 20608, 123600, 25996, 271064, 21286, 51897, 211193, 240807, 46234, 145576, 91376,
    231443, 8405, 70895, 228312, 94479, 145688, 80550, 151070, 224332, 191249, 261531, 25816,
    1112, 245991, 154359, 26073, 52343, 52513, 120629, 48105, 218254, 72425, 279293, 145971,
    207830, 131407, 75249, 72565, 29507, 156936, 166700, 224559, 172379, 110996, 158559, 48135,
    40715, 37572, 117353, 22018, 117407, 152461, 151682, 246297, 199666, 41463, 249824, 284312,
    225407, 64733, 132623, 148221, 209195, 186645, 211993, 288403, 318926, 278838, 297399, 18284,
    211688, 178328]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [69902, 47073, 25259, 59209, 79156, 230863, 20582, 28838, 203145, 184430, 48444, 236040, 32872,
    47193, 8882, 75861, 211193, 271064, 8452, 20608, 219205, 20637, 100287, 21286, 35845, 51897,
    204558, 85478, 221596, 240807, 94479, 230407, 241884, 80492, 48105, 224332, 120520, 217294,
    231443, 97535, 48719, 203332, 145606, 39687, 52343, 52513, 120629, 74913, 207830, 34003,
    224283, 72565, 266721, 26637, 190724, 191249, 211251, 158559, 223684, 48158, 40625, 40262,
    78090, 78175, 41444, 205816, 22018, 224850, 117407, 152451, 83262, 199666, 41463, 83304,
    156556, 219530, 75617, 64733, 194778, 198214, 143001, 101205, 178328, 247708, 188218, 180190]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [20090, 81880, 69902, 38696, 79156, 47073, 35165, 58957, 35857, 115849, 8146, 32660, 230863,
    75821, 213925, 51566, 123588, 115777, 231872, 49459, 20582, 236040, 28446, 45714, 184430,
    20877, 115862, 70116, 206330, 94168, 48444, 47193, 8452, 8882, 58978, 20629, 47136, 45749,
    145216, 20654, 36440, 20592, 204558, 193968, 20608, 100287, 621, 20401, 163298, 217478, 32377,
    21307, 241846, 277671, 20206, 85478, 241884, 221596, 287163, 115892, 85572, 38748, 48105,
    10061, 145636, 47723, 110306, 211251, 179195, 101685, 31806, 74820, 39687, 143752, 211201,
    52512, 1665, 45978, 168774, 39505, 80492, 75138, 218254, 221606, 207177, 124023, 246046,
    77885, 224283, 2072, 25892, 60604, 151982, 54367, 284793, 26637, 224332, 120520, 263769,
    123980, 151291, 229343, 138610, 223684, 37001, 82304, 261653, 54091, 146437, 97535, 111923,
    83859, 39524, 108887, 203332, 79209, 145606, 9695, 33241, 59579, 103077, 151331, 39960, 1991,
    87185, 83445, 22983, 74913, 60941, 204705, 102060, 268309, 189054, 221688, 110507, 207090,
    230438, 146823, 95735, 146185, 217272, 190724, 45870, 40545, 224399, 108616, 29311, 75428,
    26747, 224477, 180463, 141523, 100777, 212592, 71531, 63748, 62123, 163608, 230273, 37404,
    167200, 23464, 78090, 93723, 48678, 280481, 111604, 244756, 199282, 78175, 179317, 41440,
    141646, 199336, 82036, 108002, 30556, 284802, 112429, 130001, 32558, 147650, 244046, 199666,
    41463, 156528, 158130, 147282, 219705, 145881, 249867, 145889, 83304, 307580, 253855, 219530,
    296920, 30773, 35752, 194549, 14545, 14582, 241699, 319493, 5388, 98225, 159441, 237212,
    176427, 102483, 261973, 291032, 323833, 194778, 242655, 135542, 323964, 126067, 317196,
    177180, 140358, 143001, 127637, 165297, 311267, 153750, 178328, 247708, 210779, 45273, 284185,
    35463, 121389, 279066, 107167, 188218, 210885, 180190, 150518, 150529, 153872, 178749]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27238, 8165, 20220, 25277, 53, 95128, 20272, 185598, 69941, 91121, 25513, 75861, 118949, 25582,
    60418, 207899, 173695, 189183, 70465, 8778, 26410, 26790, 144538, 192754, 997, 206346, 116237,
    145457, 27574, 1356, 77122, 109357, 60747, 72468, 91229, 29469, 154095, 146771, 230940,
    156799, 48644, 13534, 175800, 83821, 23645, 214814, 51233, 132511, 193567, 155757, 164689,
    281302, 202944, 203031]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [35174, 27238, 203125, 166039, 141186, 70168, 219205, 95128, 25469, 20272, 108768, 69941, 51631,
    207893, 91121, 25513, 219, 76693, 109801, 189183, 20474, 25582, 8772, 163142, 92528, 21293,
    70465, 26410, 75893, 192754, 997, 22949, 91319, 145457, 28620, 91229, 72565, 310450, 268742,
    207380, 230985, 230940, 97036, 54856, 141574, 156799, 144538, 48158, 205816, 22028, 221789,
    23645, 97516, 80038, 199884, 5269, 306719, 214814, 132511, 193567, 182514, 304966, 314580,
    275032, 324154, 202944, 203031]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [25259, 35172, 8165, 20220, 25277, 53, 69941, 94364, 207899, 59209, 20272, 219205, 25315, 75861,
    51897, 193430, 154516, 271064, 33548, 47406, 26410, 35845, 8778, 92715, 94479, 107555, 145576,
    173695, 144538, 49029, 48719, 116237, 27574, 52343, 9009, 109357, 21779, 72565, 266721,
    268742, 191249, 48158, 40262, 138691, 205816, 22028, 147174, 152451, 51233, 208947, 155757,
    324154, 281302]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 203125, 25259, 35172, 207899, 219205, 20220, 69941, 32226, 82754, 59209, 154516, 25315,
    188999, 193430, 74672, 35845, 33548, 75893, 75861, 9242, 92528, 52602, 91319, 76766, 1083,
    145576, 27943, 116237, 38881, 109357, 39911, 101755, 72565, 22028, 147174, 152451, 80038,
    314554, 51233, 208947, 132511, 193567, 153025, 126332, 307653, 324168]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [81880, 25259, 69894, 25277, 20220, 58957, 35857, 8165, 53, 38719, 203145, 51562, 123588, 84,
    224031, 25315, 75821, 59209, 51708, 211143, 230863, 28838, 94364, 75861, 32872, 100217, 76683,
    8263, 95813, 92702, 35845, 51897, 219205, 92987, 45722, 49459, 20320, 231872, 207899, 240404,
    20637, 47119, 74672, 322, 8643, 231191, 95901, 256037, 8882, 20592, 20608, 211193, 33548,
    36362, 190547, 221596, 116237, 780, 221547, 39727, 175198, 21286, 25996, 123841, 224176,
    137783, 59385, 110306, 837, 277671, 288945, 47406, 76111, 70813, 36601, 52343, 85572, 39505,
    145576, 271064, 60196, 77004, 75249, 54367, 123140, 203332, 70895, 1132, 217201, 154359,
    26073, 27574, 52871, 857, 46234, 60156, 71115, 104519, 180622, 136291, 61915, 29507, 144475,
    286529, 108616, 41266, 93618, 144513, 277308, 53958, 8405, 32775, 1112, 101685, 21241, 145606,
    45938, 144182, 92715, 240807, 45978, 145688, 93417, 39960, 72435, 189054, 21779, 30043,
    259551, 72565, 151946, 279503, 222222, 45870, 40545, 26240, 154738, 191249, 231443, 251913,
    316879, 211364, 112312, 124355, 111029, 229410, 40715, 179317, 147174, 117407, 240455, 175800,
    111923, 108887, 45926, 93375, 71082, 70934, 52513, 94479, 25969, 120629, 77122, 9009, 48105,
    72386, 172137, 218254, 75182, 279293, 224522, 60747, 49991, 26446, 168092, 22991, 145971,
    181913, 77194, 116819, 294006, 130341, 154887, 265545, 261575, 141387, 94652, 86860, 172379,
    55875, 54751, 172451, 104984, 34123, 158559, 223684, 184573, 97120, 213362, 86923, 32945,
    34217, 216355, 124675, 124716, 103260, 97234, 34275, 3853, 80689, 124350, 4923, 48158, 40262,
    103344, 204697, 212163, 280481, 189952, 131693, 105239, 79438, 22669, 205799, 257005, 141622,
    302878, 41444, 40878, 117353, 205816, 22018, 235753, 186070, 199336, 152461, 83262, 244038,
    260542, 246297, 199666, 266450, 245464, 112511, 219705, 61780, 151298, 299055, 200013, 219827,
    143887, 34480, 257799, 248884, 159310, 248899, 235142, 64733, 51233, 310572, 132595, 293172,
    318926, 322499, 198214, 235345, 125788, 179629, 226213, 209470, 81526, 176821, 218360, 260552,
    133596, 140358, 261118, 244974, 220662, 101205, 278838, 297399, 211688, 221169, 227369,
    305825, 212859, 310841, 183286, 281302, 272096, 178328, 320807, 320406, 35463]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [228149, 25243, 38696, 185594, 51804, 51768, 115849, 198504, 20206, 47600, 25816, 464, 115892,
    222632, 25785, 20877, 10054, 145466, 35654, 9695, 232079, 207808, 32905, 58978, 25660, 45749,
    240921, 50030, 163298, 241846, 94176, 224361, 53821, 54068, 102553, 28446, 102368, 192703,
    174831, 245991, 60464, 52409, 145636, 222672, 74854, 228312, 29115, 80550, 151356, 168900,
    100642, 198041, 241434, 230935, 240163, 206133, 131893, 62630, 40921, 143504, 249824, 241699,
    319489, 65668, 186645, 223243, 6212, 201125, 209661, 282040, 18284, 58329, 300396, 127692,
    202777]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [228149, 79156, 25243, 207104, 38696, 51768, 70024, 20582, 236040, 20206, 115849, 184430, 20654,
    20877, 82754, 214135, 222632, 51785, 39687, 141181, 45749, 204558, 174831, 253535, 163298,
    241846, 58978, 47136, 100287, 47723, 244589, 146823, 217294, 53821, 158130, 142843, 145636,
    109996, 74854, 1057, 84825, 287163, 74913, 198043, 179230, 122075, 138311, 224332, 217272,
    146296, 62123, 240163, 104752, 91634, 53983, 206133, 54068, 224850, 143504, 138820, 320902,
    241699, 319489, 65668, 6212, 160530, 247583, 202777, 180190]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [207104, 185594, 130975, 198504, 51804, 245, 51768, 70024, 47600, 35654, 82754, 115892, 70169,
    35516, 25785, 303, 10054, 9695, 145466, 253535, 240921, 192703, 245991, 137190, 25660, 224152,
    60464, 50030, 49555, 232079, 123884, 32905, 131047, 104537, 168900, 244589, 23037, 53821,
    163895, 37458, 12351, 102553, 48326, 28453, 116010, 188999, 92404, 206340, 1057, 228312,
    32799, 109969, 241827, 196984, 151356, 190573, 198041, 269291, 197068, 231002, 241434, 185197,
    12090, 34187, 54931, 102428, 158318, 206133, 32967, 206582, 62630, 40921, 143504, 249824,
    146503, 175880, 306774, 73161, 191582, 321552, 101178, 228502, 6214, 307539, 43305, 324181,
    238431, 160530, 209661, 43647, 282040, 18284, 58329, 324024, 300396, 127692, 202777, 180190]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [228149, 79156, 207104, 38696, 130975, 213925, 51804, 198504, 35172, 236040, 20582, 70024,
    184430, 82754, 100238, 222632, 20877, 145466, 39687, 52232, 241846, 102553, 188999, 100287,
    47723, 32799, 253535, 230409, 131047, 244589, 207090, 146823, 241410, 217294, 53821, 12351,
    48326, 25660, 116010, 45749, 50030, 9324, 206340, 74854, 21259, 84825, 151356, 137190, 53150,
    143057, 71818, 122075, 138311, 231002, 10166, 190724, 241434, 110996, 185197, 184580, 240163,
    104752, 91634, 206133, 2877, 146503, 138820, 73161, 241699, 319489, 101178, 160530, 39041,
    18284, 180190]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [81882, 79156, 25259, 207104, 47073, 69902, 38696, 203125, 35165, 20220, 35172, 58957, 35857,
    75821, 219205, 20320, 230863, 213925, 236040, 20582, 70071, 94364, 25315, 25588, 130975,
    20206, 141181, 35845, 184430, 20637, 70024, 45722, 49457, 75861, 20877, 51897, 48444, 100217,
    20401, 59209, 188999, 211193, 8882, 8643, 198030, 74672, 330, 45749, 214135, 190547, 82754,
    780, 33548, 20608, 100238, 123841, 47119, 185615, 204558, 837, 39727, 115892, 116237, 142681,
    39687, 35895, 1210, 221596, 80492, 20654, 203332, 52343, 253535, 60156, 60196, 241846, 131047,
    8405, 100287, 21113, 47723, 110306, 94479, 85572, 1083, 84825, 241884, 276484, 54367, 217294,
    144513, 277308, 91634, 101685, 21241, 145606, 1132, 91319, 217201, 21259, 27574, 47348, 59640,
    1665, 76766, 52871, 145576, 21704, 169221, 92742, 246046, 294006, 244589, 110507, 218220,
    151982, 146823, 11100, 259552, 257629, 26637, 224332, 271523, 45870, 154738, 276316, 191249,
    103142, 2501, 240153, 41304, 242152, 240163, 112312, 158318, 30433, 147174, 199666, 41463,
    158130, 111923, 156556, 142843, 108887, 206340, 31802, 45938, 116242, 92830, 138380, 218254,
    101755, 205916, 198887, 22983, 31988, 197026, 74913, 143057, 61276, 231823, 55756, 268742,
    138311, 146185, 217272, 10166, 190724, 86860, 26248, 54648, 116968, 246379, 93618, 72699,
    141523, 136993, 62139, 230273, 182129, 167200, 184573, 97120, 34187, 12105, 163653, 163885,
    104752, 103260, 97234, 72780, 212637, 3853, 124346, 103344, 280481, 81056, 205816, 22028,
    235752, 199336, 117407, 152451, 83262, 105318, 219705, 61786, 138820, 30773, 181059, 219795,
    143887, 237979, 208797, 205225, 235142, 319489, 5388, 98225, 14675, 225753, 256962, 242655,
    300741, 311000, 260552, 195134, 275032, 175052, 221169, 183186, 227369, 165201, 101939,
    222877, 212859, 227437, 288942, 227793, 180190]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [228149, 115849, 123588, 70015, 207899, 8165, 231872, 211143, 21286, 145216, 145636, 52439,
    58978, 8452, 36440, 154359, 163298, 51566, 47136, 20592, 174831, 47406, 71082, 92715, 97535,
    123141, 93375, 45978, 277671, 145971, 131407, 21779, 198043, 213480, 40545, 62123, 211251,
    265395, 168488, 131826, 143504, 83304, 65668, 125593, 112967, 133596, 140358, 143001, 35463]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 228149, 70001, 8146, 69941, 8579, 123588, 8484, 58978, 95831, 8452, 9242, 145636, 193430,
    145216, 32226, 51566, 47136, 174831, 221547, 156528, 277671, 83445, 207177, 213480, 207090,
    206104, 224638, 33846, 237736, 48678, 165879, 236983, 83304, 219921, 153025, 143001]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [228149, 74547, 76711, 231872, 8579, 8165, 198504, 107447, 51708, 25660, 52439, 256037, 20792,
    95813, 95831, 154359, 21286, 288945, 174831, 180622, 51562, 48326, 123141, 93375, 71082,
    92715, 32799, 168067, 104519, 277671, 137190, 145971, 198939, 40045, 136291, 213480, 207090,
    286529, 184580, 53821, 244006, 237736, 12351, 2877, 229621, 146503, 188527, 299055, 266908,
    125593, 133596, 140358, 292068, 130140, 220662, 305825, 58536, 35465]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 74547, 76711, 39200, 8579, 51708, 8484, 32226, 256037, 95831, 145216, 20792, 193430,
    174831, 154359, 857, 181509, 77399, 198939, 244006, 156528, 51566, 48326, 70783, 93375, 71082,
    144182, 21286, 32799, 48572, 168067, 77123, 87185, 221602, 207177, 137190, 145971, 40045,
    234918, 213480, 207090, 206104, 231307, 53821, 97166, 213362, 63170, 33846, 237736, 2674,
    183757, 232164, 146554, 188527, 193766, 174074, 266908, 209654, 133596, 292068, 305825, 58536,
    218470, 308477]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo3.R04.PosZ
