/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R05Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R05.PosY
/-- Packed bitset 0 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask0 : Nat := sunMask% [
  "64c4fc66e6fe6feefe56c4fc66e6fe45e6ff67e6fecfccffd4c6fc54c4fdf4effd45c5fc44c6ff4cf4fdff",
  "e7fc46d4fc5cefffffffff45d4fccccffceccffc44d4fe4fecf456c4f46ef6ff45e6ff67e6f6ccfcffd4c4",
  "f454c4f544cff467fef654f6ff54f4f5dfeffd46f4fc5ceff5ffffff4dd4f4fccffc64c4d4fedcdc4fcfd4",
  "ffffff66f77f6fe67e45c4d4cdccdffffffff6e6f744cf5445c4544cc6ff44f455ffe7f646d454dcef5cff",
  "ffff45d457ffffffecccccfccdccffdcd4ffffff66e66645e64c65c5544fe44fffffff54d445ffffff65c4",
  "4465c64f44f4475fe7f4ffffff5fefc4ffffff45d474cecffc64f6f446f44feffdc45ff5f566f76f55f64f",
  "f5f45644f44ff4f4f45ff46544fff455f44444f6cf44f4455ff7f446f44c5cff44ffffff67f666ccfffc77",
  "f7f777df5d7fdfd5f7d7f577f77777f75dfffffffdffdff5d7f5ffffff75df5577f75575d75f75f7557ff7",
  "f577d7557dff55ffffff75df55fddffdefd4fccfc44ccfcccdd7ccfee7f66ec5ee4dfffffff5d55ff7effe",
  "d5c4cdc5cf4cd7d55dcdc6cfc5f44ddfe7fceffcccddef4cffffffe7f66eedcffcg12/7fffe676cff47fef",
  "667fef4cfdcfde74cf4ff4cff4ffffff74cf657dcf54ffffff76ff777feff476ff44g13/5df44fccffcfcf",
  "cfc44e47c4fcdf4d6c4f466e67645e6fc45e57464c57fd4ffff54cf75ffffff45c47544e77f55f5755fe7f",
  "f46d4745cef74ffffff45dff4fffffff5d5d5cff44c4fccc457d4f4e7e66fcfeefc45c65445d44fd5fcf47",
  "7e67f4fef4445c4f445c64f45f4f55ffff547df645deff6ffffff4dd444ddcffcf4fcc4f4fcccfffcc4fff",
  "ff4fefeeefffeeefdfcf4f6fccff4fff4fffffff4ffc4f5fdd4f4fedff4fccdfffff6f6fcc4fcffc4g13/c",
  "fffcfdddddffffff5fdfd5f7ddf577ff7f57ff5d5ddd55fffffff7fff7f7ff7fd5dfd555dd5577ff7f55ff",
  "555ffff557dd557fff77ffffffd5dd57dddffdeccccdcdcccccfdcecdeccfceffffecdeecffdfcddccdcff",
  "dcccfcdcccefcccfccdfddfdeeeeefccfccddfefffcedeccddffccffffffddffddcccffcffffffd5f5fd5f",
  "dddd57d5f5g12/55d55555d55ff5d7fd5fd55577ff7755d55555d75f55f7555ff7f557ff557fff7fffffff",
  "d5df55dfdffdf7f6ee47ffdccffdcc57f4fc67f6eef5feec45d4dc45d4efd5fffcfffffffddfccfddccc45",
  "f6ef45f4cd5ff7fec7d5cf5dffecffffff4fd4eccddffcfef6e6ccf44ccffcc4fffff5eef6f6cdff5ccff4",
  "54ccf64fdcf4f4dcf445ccff44cdff44cef64fcff455fff7f4fef444deff45ffffffcdf44fccfffffefccc",
  "44e46c4fefc47ee4f466e66665e64cffffff44e54ff6e6f654e4c544ef4f67f66646e64f5ff4455ff7f446",
  "f4f55cff44g12/cceffcfdddfdeeeeffcfcdfcdfccfceefffeffffffcdccfceeeeffffffffdcccfdcecffc",
  "cdfcfccdcfffccfcfddfeffccedcfedceffeffffffeddcffcccffce6e4c444e44cg12/66e7e655f7df4fec",
  "5464ef4fd4e4f454e445c4ef64ffffff4fe64f5ff4457fe7f646f4455cef44ffffffedfccfdeeffc6cf4c4",
  "fcfccc5ffdd5def4f47ff7f7cdf64cfff6f64cf44fdcfcfc5df55f4cff4fcdfccc4cff4f4cf4475ff7f46e",
  "f4445cff44ffffff6ffef6ccfffc64d6c4f4d64ccfdcd4dedffc66f6e645fe4cc5d45f44d54fdfd4f4fff6",
  "c544dfff65f54f4fff4f44f4455ff7f6c6df445cff44ffffff65dc45ecdffc74ccd6f4cc5e7feeff56ccfe",
  "ffee7e55eede55ec5675dd5ff4ccf654cc57f4cfd6ffffff54ce5f54ff57fffff6ffffffdcff56ffffff55",
  "dd56decffeedcdcc67f76fffcdc457c5f467e76645e74c45c5f445c54fd5c5fcdfcdcf45cf4f45c544ffef",
  "efffffff5fe7f567f766g12/47f544fdcffc66f6g14/56c4fc66f6ff45f6fc45e4f444c4ffdfc4f454e4f5",
  "44cfff45c4f644c6ff66f6f75ffff446d4f4g12/67f6f6cecffffddddd5fd55d5fddd55fd5f577f77775f7",
  "5d55d5f555d55fd5dff577f555ffffff55d5d555ff5ffffddfdffffd77d7575dff55ffffffddddfffddffd",
  "6eefe66ccffdffcff4fecff46fef6f6def6cedcffc6cef6ffcfff67ccf656fcff46dcf64ffffff6cff6d7f",
  "fff4eedfef7fef64ffffff6ddf64fccffffcccccdcceceffcffedfccfceeeeeecdeeccedccddcccfcfdccc",
  "fddccffdddffddcfcccccccfcfffffffffeffcdedcdcdcffccffffffcddcfecddffceceecc44e44e5ffdd5",
  "56e4f47ff7f755e64c45e55f7fe44fd4e4f4g12/45e544fffffff4ff555fe7f446ff447eeff6ffffff55f7",
  "55edeffcf4c6cfc4c64f4fcecfd7c6ff66f66fffffffc5c65f44c64fd4ceff54c65fffffff45c64f44c64f",
  "f4f64f5fefff46f64f5eef4fffffff6ff66fffffff75ccdf74c47f5fccfffeccff76e67f55f65f55c45f75",
  "c65fd4c4ff5fc4ff76ef7f75e45fdccfdf5ff45fdfefff5ff55g13/5ff45fdccfff"]

/-- Packed bitset 1 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask1 : Nat := sunMask% [
  "64c4fc66e6fe6feefe56c4fc66e6fe45e6ff67e6fecfccffd4c4fc54c4fdf4cffc45c4fc44c6ff44f4fdff",
  "e7fc46d4fc5cefffffffff45d4fccccffceccffc44c4fc4fccf456c4f466e6ff45e6ff67e6f6ccfcffd4c4",
  "f454c4f544cff467f6f644f6ff44f4f5dfeffc46d4f45ceff4ffffff45d4f4fccffc64c4d4fcccdc4fcfd4",
  "ffffff66f67f67e67e45c454ccccdfffffff76e67744cf5445c45444c6ff44f455ffe7f446d4545cef54ff",
  "ffff45d454ffffffecccccfcccccffccc4ffffff66e66645e64c45c4544fc44fffffff54c445ffffff45c4",
  "4444c64f44f4455fe7f4ffffff5fef44ffffff45d444cccffc64f4f444f44f4ffcc457f5f566f66f45f64f",
  "f5f45444f44fd4f4f45ff44544fff445f44444f64f44f4455ff7f446f4445cff44ffffff67f666ccfffc77",
  "f7f775df5d7fdfd577d7f577f77775f75dfffffffdffdff5d7f5ffffff75df5575d75575d75f75f7557ff7",
  "f577d7557dff55ffffff75d755fddffdefc4fccfc44ccfccccd7c4fce7e66ec5e64cffffffd5d55ff7effe",
  "d5c44dc5cf4cd5d55dc5c64fc5f44ddfe7fccffcccddef4cffffffe7f66ecdcffcg12/7fefe676cff47fef",
  "667fef4cfdcfdc74cf4ff4cff4ffffff74cf4475cf44ffffff76ff677feff476df44g12/75df44fccffcec",
  "fcfc44c47c4fccf456c4f466e67645e67c45c47444c47fd4ffff54cf75ffffff45c47444c67f55f5755fe7",
  "ff46d4745cef74ffffff45df74ffffff75d5d54ff44c4fccc457c4f467e66fcdeefc45c45445c44fd5f4f4",
  "77e66f45cf4445c4f445c64f45f4f55ffff547df445deff4ffffff45d444cdcffcf4fcc4f4fcccfffcc4ff",
  "fff4fefeeef7feeef5fcd4f4fccff4fff4fffffff4ffc4f5fcc4f4fecff4fcc5fffff4f6fcc4fcffc4g13/",
  "cfffcfdddddffffff5fddd5f7ddf577ff7f55ff5d55dd55fffffff7fff777ff7f55df5555dd5577ff7f55f",
  "d555ffff557dd557fff77ffffff55dd55dddffdeccccccccccccfccccdeccfceeffeecdeecffdfcdcccccf",
  "fdcccfcdccccfcccfccddddfdeeeeefccfccddfefffcedcccdcefccffffffdddfddcccffcffffff55d5fd5",
  "fddd557d5f5g12/55d55555d55fd5d5f55fd55577ff7755d55555d75f55f5555ff7f557ff557fff77fffff",
  "f55df55dddffdf7f6ee45dfcc4fdccc57d4fc67f6eef5f6cc45d4dc45d4cfd5dffcfffffff5dfccfddccc4",
  "5d6cf45f4cd5ff7fc47d4cf5dffccffffff4fd4cccddffceef6e6ccf44ccffcc4dffff5eef6f6cdff4ccdf",
  "454ccf44fdcf4f4dcf445ccff44cdff44ccf64fcff445dff7f4fef444dcff44ffffffcdf44fccffffececc",
  "c44e44c4fefc456e4f466e66645e64cffffff44e44ff6e6f654e44544ef4f67f66644e64f4ff4455fe7f44",
  "6f4f45cff44g12/cceffcfdddfdeeeeffcfccfcdeccfceefefeffffffcdccfceeeeffffffffdcccfdcccff",
  "ccdfcfccccfffccfcfddfeffccedcfcdceffcffffffcddcffcccffc64e4c444e44cg12/66e66655f75f4fe",
  "45444ef4fd4e4f454e44544ef44ffffff4fe64f4ff4457fe7f646f4445cef44ffffffcdfccfcceffc6cf4c",
  "4fcf44c5ffdd55ef4f47ff7f74df64cfff6f64cf44fdcfcfc5df55f4cff4fcdfccc4cff4f4cf4455ff7f44",
  "ef4445cff44ffffff6ff6f6ccfffc64d4c4f4d44c4fdcc4dedffc66f66645f64c45d45f44d44fdfd4f4ffd",
  "44544dfff45f44f4fdf4f44f4455ff7f446df445cff44ffffff45d444ccdffc74ccd6f4cc5e7feeff56ccf",
  "67fee7655ee5e55cc5655dd5fd4ccf654cc57f4cf56ffffff54ce5f54ff57ffeff6ffffff5cff56ffffff5",
  "5dc56dccffeedcdcc67e76fffcdc457c5f467e76645e74c45c5f445c54fd5c5f4ddcdcf45cf4f45c544efe",
  "fefffffff5fe7f467f766g12/45d544fdcffc66e6g14/56c4f466f6ff45f6fc45c4f444c4ffdfc4f454c4f",
  "544cfff45c4f444c6ff66f6f75ff7f446d4f4g12/67f6f6cccffffddddd55d55d5fddd557d5f577f77755f",
  "75d55d5f555d55fd5dff555f555ffffff55d55555ff5ffff55fdffffd57d5555dff55ffffffddddffdddff",
  "d6eefe66ccffcffcff47ecff46eef6f6def6cedcffc6ccf6ffcfff47ccf656fcff46dcf64ffffff6cff657",
  "ffff4eedfef7fef64ffffff6ddf64eccfffecccccccccccffccfcdeccfceeeeeecdeecccdccdccccfcfdcc",
  "cfcdccffdddffddcdcccccccfcfffffffdfeffccedcccdcffccffffffcddcfccccffcececcc44e44c5ffdd",
  "556e4f477f7f745e64c45e45f4fe44fd4e4f4g12/45e444fffffff4ff455fe7f446ff447eeff6ffffff55f",
  "555cceffcf4c6cf44c64f4fcecf56c6ff66e66fffffff45c65f44c64fd4c6ff54c64fffffff45c64f44c64",
  "ff4f64f5fefff46f64f5cef4fffffff67f66fffffff74c4df54c45f5fccffdeccff76e67f55f65f55c45f5",
  "4c45fd4c4ff5fc4ff76ef7f55c45fdccfdf5ff45fdfefff57d55g13/5fd45fdccfff"]

/-- Packed bitset 2 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask2 : Nat := sunMask% [
  "fdfdfd77fefeg15/6fe77f6ff77f7ffffffffddf6fc5dfcfdf5ffff55fffc5df6ff5df4fffff7g20/d5f4f",
  "cffffffffdffdg19/ef6fff7f6g15/cf4fffcdcf5fffffff7fef6fdf6fff4f4fffffffdfffffffcfff7fff",
  "ffffdf4fffcdffc7dfddffffcdeg12/7eff7f7fee7effeddg14/efef766effe65fd564deeff44ff5ffffff",
  "7ffffffddef5fffffff4ffcf7g126/7dfff576fe6g13/7ef76ff7f6fff7f77g10/6f6fffce777fffd57f77",
  "5ddfeff5cf4ff7ff7f7ffffff5cfff5ffffff77f666dcfffcffffff77ff5g19/77f77g14/df7f5g12/77f7",
  "5d7df75f7df75f7ffffdg10/77g13/dfffdfffdfdcfcdceg16/eeffeg21/ddfdcdedffccdfddddcdcfcfcd",
  "ffefdffffcfffffffdg10/efffeeedcffcg26/ef667fef7efdcfdfffffffffefffffffff7ccffd7dcf54ff",
  "fffffeff7f7feff6g19/dff64ffcffcfffffff4ef7cg12/7eef7677f7fe45e57g14/cdff5ffffffcdcfff4",
  "df77g31/47fff5fffffffdddddcffcecg24/cdcfdfffffffddfffcfffeffefefcfcdccfcffffffddfdffdf",
  "fffdffffffffeffeffffffcdfcecddcffcfffffff5ffddg25/dfdfffffffffdfff5fffffff5fffdf5fdd5f",
  "dffdffdfddffffff7fffffffdffddg13/dfffdfdddfdg30/7g16/7fffffff5dffd77fff77fffff55g28/dd",
  "fdffdffffffdfdddg23/efffffffdfddffffffffeeefedcdcefecffeedfddffefeeefccffcg13/dfffcfff",
  "ffffddfffdeccffcg36/55dd7ffffffffdfffddfdddd77ff7f55ddf5ffffff55ff5g13/7fff7fffffffd5f",
  "f75ffdffdffffff57fffdg15/7g34/dfddfddddd7fffff5df5ffdg11/5dfffdffffff7ff7g14/dcff4g14/",
  "effffffff7fdfff5fffffffdcffffddffcffffffffdff4fdfff4fdfff5g17/7fffffffdfff6fdcg14/6eg1",
  "3/eeff6ffff7eg19/cffcffffffff7ff66ffef4fffff4ffffffcfffffffdff55g13/ceffffdfdfdfeg17/e",
  "fffeg27/cfdffffffeffefecdffffccfcfffffffdffffffdcfffeffffffedfcffcffffcfffdff55ff7dg12",
  "/7ff7f777f7ff7fff5g13/7ffffff5ff7dffffff5ff75f5ff55f7ffff7ffffff7fff77fffffffdfdg13/7f",
  "efeeg22/67efff7g13/e7fffff6eff6feffeef6fff6f6ef6ef7ff7f7ffffff7eff66ffffff6ffeffffffff",
  "fdffdff4fe6g17/eff7fe7ff5ff5g10/4fffffeeff6g14/4g10/7fffffffffcff5ffffffff7fe6ffcfffff",
  "ffff7f6effeg18/77eeff7feg10/eeefe7efef7feeffeffffffffeeff76g17/efff6ffffff77fff6ffffff",
  "fdfddd67ff6g13/7ff7ee77f7ff65f5fffffffffdf5fefffdcf6fff4f65f54cffffefffffff7ff7fdg18/6",
  "7ff6efdfffc7g23/7ff6ff77f6fe45edffffffffdffff4fcfcf5ffffffffe6f64ff6ff66ffffdffffcg24/",
  "cecffffddddd5fdd5g25/7dd5ffffffffddfff57ffff7ffffff55ddd5g17/dffffff5dffd5ffffffdffdff",
  "fddffdffffffeccffdg20/effeg13/cfffefddff56fcffcedcf64ffffffecff6f7ffff5ffffff7fef6cfff",
  "fff7dfff7fccfffffddddfeeefeg13/eeeeeffeefefddddfffffffddfdfddcdfffffffffcfcccccdffdg12",
  "/cffffffdfffccffffffcdfcfecddffcfdffdd44ec6eg12/7ff7f777e67e55e55fffffffdefcfcg13/dedc",
  "efffffff5ffdf5ff7ffffffff7eeffeg12/edeffcfddfdfffcfcg13/7effefffffffddffdfffffffdcffff",
  "7cdfdfffffff65c7effdcfcff4ffcf7fefffffffffdeefffffffff6ff7efffffffffdffff5ddg17/7fff7f",
  "7fff7f7fffffffffdf5ffffddfff7fffff5f5g11/5g33/ddfff"]

/-- Packed bitset 3 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask3 : Nat := sunMask% [
  "ffffff7ffefeg15/7fefff6ff7g11/dff6ffdg16/cfffeff7ffefffff7g20/dffdfdffffffffdg22/ef7ff",
  "f7f6g15/cf4fffedg12/efffff6fff4fdg15/cg13/5fffcffff7dfffffffffeg12/7fffffffeg26/7g11/e",
  "7defff45fffffffff7ffffffddefffffffff5g131/7dffff76feg18/eff7f6g17/6ffffffef77g16/5cfcf",
  "f7ff7ffffffff5cg10/77f77fddg53/df7g18/ddfdf7dfffffdffffffdg10/7g14/dg10/cffdcg17/eeg43",
  "/ddfffedffefdffffcfffffffdg21/eg26/efe7fffffffddg11/eg10/ddffdffdfdg15/eff7g26/eg10/5f",
  "f7dg19/7f7ff77ff7g18/7ffffffffdfff7dff7g31/57fffdg10/dffffcfcg24/dfffdfffffffdg15/dfff",
  "fffdffffffdffdg16/eg12/dfddfeffeg121/dg34/7g24/dg16/57g28/ddg277/7g42/df7fffff7g17/7g1",
  "1/7ff7g14/ddffdg14/eg10/dfffdg17/cg11/cfffffcfdg29/dfffffdeg14/6g15/eff7g25/effcg11/eg",
  "11/4ffffffdfffffffdff5g14/dfffffdfffffeg71/cfefffffffdfffffffcg11/dfdfffffffeg78/dffdg",
  "27/dfdg62/7g21/7fffffff7ff7g20/7g18/6ff6g20/7feg17/effffffeff7g14/6g23/7ffffffff7ff7ff",
  "eg11/7g28/7g17/7ffff7g18/77g28/77g11/dg22/7ff7fff7f7ff7dg20/dfffffdffffffdg12/7ff7fdg2",
  "5/dffff7g23/7ff7fff7f6fe55g10/dg10/7ffffffffeefeffffff66fffffffffeg31/ddfdffffd5g25/7d",
  "dfffffffffdg19/dffdg17/dffffff5dffdfffffffdffdfffdg10/eceffdg20/eg16/cffffffdff7ffdffd",
  "ffcfedfffffffdg16/7fef7fffffff7dfffffcefffffdfdfffeefeg14/eeeeffeefeg12/ddfdffdeg14/dd",
  "fdffdg19/dfffdfffffffddfdffedg10/6fef6eg12/7ff7f7fff6fe7fff7g10/cg19/eg12/7ff7g26/efef",
  "fefddfdfffefcg13/7effefffffffddg11/effff7fdfdfffffffffcfeffdcfcffcffcg13/deefffffffff7",
  "g18/5g19/7fff7f7fff7g11/dffffffdffff7g19/dg38/"]

/-- Packed bitset 4 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask4 : Nat := sunMask% [
  "ffffff7g24/7ffff77g10/ddffff5g18/dg35/7g35/efffff7g17/cfffffddg16/dfffff4g17/cg11/dg10",
  "/7dg22/7eg34/6g11/7dffff44g28/5g131/7dg26/eg31/7g17/5cffff7g11/5eg10/7fffffddg10/7fff5",
  "g38/dg22/7dff5fffffdf7g15/7g14/dg10/dfffdg17/efffeg21/ddffdfefffeffffffffdcfffcdffefdg",
  "12/dg50/7fffeffffdcg11/eg10/cg17/eff7fffeg22/dffffffcg34/7ffff55ff7g31/7dff7g31/57g14/",
  "dg31/cfefdg19/efefcg13/dfffffdg13/eg15/dfeg10/dffdg26/dg23/5g17/dffdg17/dg20/dg34/7g24",
  "/5g16/55g28/ddg11/dffdg32/dffdg13/dddg39/dfffdfffffffddfffffddg195/7fffff5fffffdg11/5g",
  "11/7g17/ddffdg14/eg10/dg18/dffdg17/cfdfffdg25/dfffffdcg14/7g44/dffdg23/4g14/dff5g20/dg",
  "77/dg17/dg11/dg16/dg71/dg30/dg64/7fffff7fff7g11/7fffffff7g23/7g21/7g17/eff7fffff7ff7g3",
  "5/6g23/7ffffffff7g46/7g17/7g23/77g28/7g131/7g23/7ffffff7ffff45efffffffffdffffffdg16/7f",
  "ffff66g167/dg41/cfffffdffffefeg15/ecffef7g11/7fef7g14/ceg31/eg19/ddffffddg17/dffdg19/d",
  "fffdfffffffddffffddg42/efdg41/dg33/effffddfdfffffdg13/7fffeg25/7fdfdg15/cfcff5ffcf7fef",
  "ffffffffdfefffffffff7g18/dg23/7fffff7g11/dffffffdffff7g58/"]

/-- Packed bitset 5 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask5 : Nat := sunMask% [
  "ffffff7g29/77g10/ddffff5g11/77fffffdffff5dg29/5g35/eg23/dfffffdg11/7g11/4g17/cg11/dg10",
  "/7g24/eg34/efffff6fffffcdffffc4g17/dg142/7dffff7g18/effeg11/7g19/7fffff7fff7fffffff5cf",
  "fff7g11/5eg16/dcg130/dfdfdg43/ddffffedffcfffffffcdcfcfcdffefdg12/dg54/ef7fffcfdfffffff",
  "ffeg10/ccfff7fff7g13/7feg22/dffffffcg10/dg17/eef7fffffff57ff7g15/dfffffffffeffffffdff7",
  "g32/7g46/cfcfdfffffffdg11/efefcg13/dfffffdg13/eg15/dfcg124/dg34/7g24/5ffff77ffff7fffff",
  "55g29/dg256/5g55/dfffffffff7fffff5fffffdg11/5g29/ddffdg14/effffffff7fdg33/7fdfff4fdfff",
  "5g17/7g14/cg38/7g20/dg11/7ff6fffefcfffff4g14/dff5g14/eeffffdg23/eg46/cdffffccg16/dcg11",
  "/dffffdg11/ddg46/7g17/5fffff5fffff7g11/7g12/dg44/7g19/7ffffffeff7fffffef7fff6ffeffef7g",
  "12/eff7g56/7ff7g35/6g20/eg11/7g48/eg11/eg10/eeg11/effff6g17/eg28/7g29/7g23/7fffff7fff7",
  "g13/7g71/dg11/dffffffdg16/cfffffeeg34/cecg130/ddg40/dfffffddfff6fefffefffeffffffffcffe",
  "f7g11/7fef6g14/ceg129/5dg28/d7efdg38/5ffdf5g11/7eeg15/edeffffdffdfffdfdg37/ddffff7ddff",
  "fffffff7fffeffdcfeff5ffcf7fefffffffffdfeg141/"]

/-- Packed bitset 6 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask6 : Nat := sunMask% [
  "ffffff7ffeg17/eff7fffff7g11/ddffff5dfffffdffff5dfffffdffff5dfcg27/dfcg33/ef7g21/cf5fff",
  "dfdg11/efffff6fffcfdg15/cg13/4fffcffff7g10/eg13/eg33/77fffff6ffffeffffffccfffffffff7ff",
  "fffffdg15/7g126/7dffff7ffeeg17/eg10/77g10/7fffffdff7ffffffff77ffffeff5dfcff7ff7fffffff",
  "f5dg13/6g14/7g59/7ff77fffffff7fff7g17/77g24/cffdcg18/eg25/dfdfdfdffdddfffddffcfeffdffe",
  "fdffffcfffffffdg16/efeg29/efefffff7eg14/eg10/ddffdffffdg15/effeg23/cffeffefffffffdfffd",
  "g18/7ffffe5df57g18/5ffffffcdfffffdff7g36/5g11/dfffcfcg24/dfffdfffffffdg17/cffffdffffff",
  "dg19/effeg11/edfeffeg121/dfffdg30/7g24/dffff7g11/5g30/dfdg164/dddf7g13/dffddd7fff7f5df",
  "ff5ffffff5dff5g17/7ffffffffdfff5g33/7g39/dg10/5dffffdg11/5dg13/7g14/dcffcg14/effffffff",
  "7fdg21/dffffffffdffffffff4fdfff5g17/7g14/eg14/eg18/7g25/dffdg11/67g10/4ffffffdfffffffd",
  "ff5dg13/ceffffdfffffeg70/ccfefffffffdfffffffefffefffffffdfcfffffffeffffffdffffdg53/dg1",
  "2/dg30/dfdg42/7g19/7fffffffff7ffffeefffff6f7efeff7ff7g23/efffffffffdfffffffeeg40/5g24/",
  "4g10/7fffffffffcff5g10/efffcfffffffff7fefffeg24/7g12/eeg23/eeff7eg21/eg11/6g33/7fe7fff",
  "ff7ff7g20/7fff7feffffeg12/7ff7g31/e7g26/6ffffffff5dg10/dffffffdfff5fffffffff6f7ffffff6",
  "eg166/eceffdg23/eg13/cfffffdfff57ffffdedff64g10/7g13/7fef7cg13/ceg124/dffdd6ceceeg15/7",
  "f77ffffe7df55g29/cefffffffdffdf7ff7ffffffff7eeffeg12/edeffffdffdfffefcg17/eg19/ddffff7",
  "fffdfffffff6df7effdcfeffdffcg13/dfeg12/7g128/"]

/-- Packed bitset 7 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask7 : Nat := sunMask% [
  "75dffde7fefeg12/67e6fe77ffff77f7ffffffffdfceffd7fffff5ffff45cffcfddfffeffeffffe7fef7d4",
  "fdg12/ddfdffeffffffdg22/7ef7ff77f6g15/cf4fffff5ffffffff77fefffff6fffeffffdfffff7ff6ffd",
  "cg10/5ff5fffcffff7fdffffffffeg12/67ffff7ffffef5g17/7fff7ffffff6fcffefddfffe7fffffffff6",
  "c7fff6ddefffffffff4dfff7g126/75ffff76f66g14/effeff7f6g15/ef6fffff5ff57fffff5f66ffff6ff",
  "fefe7f7ff7ff56ff7f5cg10/7ff76g56/dg11/5ff5d77ff5dfdffdff7ff77fffff5f7ff5fffff55g13/dff",
  "fffffffdcffccg13/effeeeg27/dffddffddffdfddffdeffffffefdfeffcfffffffdg16/effffeg26/efe6",
  "ffff7effdg10/ecg11/dffdffdfdffffffff6ff7fffeff6f6ff44g16/44feg10/cdedfcg18/77f7fe55f57",
  "g13/5ffff7ffffffcdcffffdff7fffffff5ff7ffcfddfd7fef76ffffff4ffff5g10/d5fff47cg24/dfffdf",
  "ffffffdfffff7ff7ffffffffcfeffdfffecfeffeg12/645feff6ffffff4ff544fffffeg121/dfffdg30/5d",
  "fdg20/ddffffddfffdfffffff7g11/7fdf77ffff7ffffffddfdg134/d5fdfdg24/d5df7g19/77ff7f55df5",
  "5fddf5ff7fff75g15/7fffffffddff55dg30/7f7g39/ddfdffdfffff7ffffdfffffd7dfdf5dg10/7ff7g14",
  "/ddffdg25/dfffdg25/dfffffffffcg14/eg16/dfffcffefffffffffd5ff57dg15/7f7g21/7ff57f5f7fff",
  "fff77f777fff7ffffff775ff7f57ff5f55dff7dg12/ddfffffddffdfefeg27/dfdg26/ddg10/eefeffffff",
  "fdcedcffdcg10/edfdfffefffeffffffddg16/efeffeffffffdffdffffffffdcefffdffdffdg28/ecefdff",
  "fffffefffffffdfdfffeg11/cfeceg21/eg14/dfffff5ff7fffdffffddfecffdff4ffffeffdg23/7ffff6f",
  "efffef5fffff6f66g14/7fffff7feg17/4fffffffff7dg13/4ff6ff6ffff7ffffdfdfffff5ffffffffdfd4",
  "ffcfffff7dff7f5fdg20/77ffff5ffdg10/ddff57fdf7ffdg11/dffff7fff7fffff7ffffffdg11/7fff77f",
  "ffffffddffdg18/67e7fe77f7ff5dd7fffffffffdcfffdfffff5ddf7fcdcffcg12/7ff7f567f77g20/dfff",
  "e77g22/66f6fffffefe5dg10/dfeffff7f7f75fdfff4dc6f6fffffff6fef7fffffff6f6f6g12/effffefff",
  "ffffddfdd7ff5dg14/7f7ff77f77f77f7ffffffffdfffffffffdfffffff5fdff5ffff5fffffffdffffd77f",
  "7775dff5fffffffdffdfffdg10/eceg21/7fff7fffdg10/cg10/7fdfff6dcf6g11/7fffffffeedfef7fef7",
  "fffffff7dff7ffcffffffdfddfeeefeg12/eeeeeefffefefddddfffffffddddg14/dfffddfdffdg13/dfff",
  "dddfffddffffffcdfdfeedfffffdffdd44e44eg12/7ff7f777f6fe55f55fffffffddf5g14/ddefceffffff",
  "f7fff7dffffd67ff4g19/edfffef5dfffcfe7g14/66g10/dddfffffffffdcdeff5ff7ffffffff65c6fffdd",
  "eg20/5eeg12/7g14/74ef7g14/ef6ff7ff67f77f77ffffffffccdfffffffff7ffff77e67g10/e7fffeffff",
  "fff7g20/effff"]

/-- Packed bitset 8 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask8 : Nat := sunMask% [
  "75dffd67f6feg12/67e6fe77ffff77f7ffffffffdfc6ff57fffff5ffff45cffcfddfffeffeffffe7fef7d4",
  "fd7g11/5df5ffeffffffdg22/7ef7ff77f6g15/cf4fff7f5ffffffff77fefffff6fff6ffffdfffff77f6ff",
  "5cg10/5ff5fffcffff7fdffffffffeg12/67ffff7ffffef5g17/7fff7ffffff6fcffefddfffe7fffffffff",
  "647fff6ddefffffffff4dfff7g126/75ffff76f66g14/effeff7f67g14/ef6fffff5ff57fffff5f66ffff6",
  "fff6fe7f7ff7ff56ff7f5cg10/7ff76g56/dg11/5ff5d77ff5dfdff5ff7ff77fffff5f7ff5f7fff55g13/d",
  "fffffffffdcffccg13/effeeeg27/dffddffddffdfddffdeffffffefdfeffcfffffffdg16/effffeg26/ef",
  "e6ffff7effdg10/ecg11/dffdffdfdffffffff6ff7fffeff6f6ff44g16/44feg10/cdedfcg18/77f7fe55f",
  "57g13/5ffff7ffffffcdcffffdff7fffffff5ff7ffcfddfd7fef76ffffff4ffff5g10/d5fff47cg24/dfff",
  "dfffffffdfffff7ff7ffffffffcfeffdfffecfeffeg12/645feff6ffffff4ff544fffffeg121/dfffdg30/",
  "5dfdg20/ddffffddfffdfffffff7g11/7fdf77ffff7ffffffddfdg134/d5fdfdg24/55df7g19/77ff7f55d",
  "f55fddf5ff7ff775g15/7fffffffddff55dg30/7f7g39/ddfdffdf7fff7ffffdfffffd7dfdf5dg10/7ff7g",
  "14/ddffdg25/dfffdg25/dfffffffffcg14/eg16/dfffcffefffffffffd5ff57dg13/7f7f7g21/7ff57f5f",
  "7ffffff77f777fff7ffffff775ff7f577f5f55dff7dg12/ddfffffddffdfefeg27/dfdg26/ddg10/eefeff",
  "fffffdcedcffdcg10/edfdfffefffeffffffddg16/efeffeffffffdffdffffffffdcefffdffdffdg28/ece",
  "fdfffffffefffffffdfdfffeffff7ffff7fcfeceg21/eg14/dfffff5ff7fffdffffddfecffdff4ffffeffd",
  "g23/7ffff6fefffef5fffff6f66g14/7fffff7feg17/4fffff7fff7dg13/4ff6ff6ffff7ffffdfdfffff5f",
  "fffffffdfd4ffcffff77dff7f5fd7g19/77ffff5ffdg10/ddff57fdf7ffdg11/dffff7ff77fffff7ffffff",
  "dg11/7fff77fffffffddffdg18/67e7fe77f77f55d7fffffffffdcfffdfffff55df7fcdcffcg12/7ff7f56",
  "7f77g20/dfffe77g22/66f6fffffefe55g10/dfeffff7f7f75fdfff45c6f6fffffff6fef7fffffff6f6f6g",
  "12/effffefffffffddfdd7ff55g13/77f7ff77f77f77f7ffffffffdfffffffffdfffffff5fd7f5ffff5fff",
  "ffffdffffd77f7775dff5fffffffdffdfffdg10/6ceg21/7fff7fffdg10/cg10/7fdfff6dcf6g11/7fffff",
  "ffeedfef7fef7fffffff7dff7ffcffffffdfddfeeefeg12/eeeeeefffefefddddfffffffddddg14/dfffdd",
  "fdffdg13/dfffdddfffddffffffcdfdfeedfffffdffdd44e44eg12/7ff7f777f67e55f55fffffffddf5g14",
  "/ddefcefffffff7ff77dffffd67ff4g19/edfffef5dfffcfe7g14/66g10/dddfffffffffdcdeff5ff7ffff",
  "ffff65c6fffdd6g20/5eeg12/7g14/74ef7g14/6f6ff7ff67f77f77ffffffffccdfffffffff7ff7f77e67g",
  "10/e7fffefff7fff7g20/effff"]

/-- Packed bitset 9 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask9 : Nat := sunMask% [
  "7fffffeg17/6feg23/eg17/efffffffffefffffffeg58/efffff7g19/eg17/efffffeg21/eg22/7g10/eg1",
  "2/67ffff7ffffff7g17/7g12/effeffffffe7g18/efffffffff7ffff7g127/7ffff76g20/eff7g19/effff",
  "ffff7ffffffffeeg10/efffffffff7ff7f7eg10/7fff7g68/7ff7fffff7ffffffff7ff77fffff7f7ff7g31",
  "/effeg65/effffffeffffffeg56/efe7g20/eg28/7ff7fffeff6f7ff77g16/77g43/7ff7g13/7ffff7g16/",
  "7g31/7ffff7g15/e7eg42/7g39/777g11/7fff77g162/7g42/7g11/7fff77g150/7g29/7ff7g19/77ff7ff",
  "fff77ffff7ff7fff7g16/7g11/7g86/7g16/7g11/7g185/77fff7g10/77g11/77ffff7fffff7ffff7g26/e",
  "g89/eg46/effffeg59/eg37/efeeg43/7g14/eefffff7g31/7g21/eg40/eg24/efffffeg38/7g34/7g42/7",
  "fff7g24/7fff77g30/efeffeg38/effeg17/7f7g29/7g22/eefeg41/ef6fffffff7fef7fffffff7fff7g54",
  "/77ffff77g53/7ff777fff7g25/eeeg21/7g37/ef6g25/7fef7fffffff7fff7g31/eeeeeeg96/eeeeeeg10",
  "9/7ffffefeg15/67g25/eff7g13/eefffffeg50/76eg16/efeff7ffffff7g12/eg10/7ffffffeeg16/eg33",
  "/"]

/-- Packed bitset 10 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask10 : Nat := sunMask% [
  "fffffffffefeg12/7fe7fe7fffff7g11/dfefffdg13/effcfffffffffeffffeffffff5fdg12/dffdffffff",
  "fffdg23/ef7fff7f6g15/cf4g17/efffff6fffeg13/7fffcg13/5ffffffff7g10/eg12/67ffff7ffffff5g",
  "17/7fff7ffffffffeffefdffffe7g16/ddefffffffff5dfff7g126/7dffff76f6g18/eff7f6g17/6ffffff",
  "ff7ffffffffeeffffffffefe7ffff7ffd7ff7f5cg10/7ff77g56/dg20/ddfdffdfffff77fffffdf7ff5fff",
  "ff7g25/cffddg13/efffeeg44/dfffffffefdffffcfffffffdg48/efe6fffffeffdg11/eg11/dffdffdfdf",
  "fffffffeff7fffeff6ffff55g16/55g13/dfdfdg18/77f7fff7ff7g13/5ffff7ffffffffdffffdff7g31/5",
  "ffff5g15/47cg24/dfffdfffffffdfffff7g16/dg22/757fefffffffff7ff555g127/dg34/7g34/dffffff",
  "f7g11/7fff77g11/ddg275/7f7g63/7ffff7dg10/7ff7g14/ddffdg29/dg35/cg31/dfffdg16/dg41/7fff",
  "7g26/77fff7f5fff5f5fdff7g20/dfffffeg29/dg41/efefffffffdfffdfffcg13/dg98/dffdg15/dfdg62",
  "/7g21/7g31/7g12/dffffffffeg40/cg24/cg23/dg26/7g28/7g42/7fff7g24/7fff77fffffffdg22/6ff7",
  "fe77ffff7dg22/7g10/eg12/7ff7ff77f7g26/7g23/66f6fffffefe5dg10/dffffff7fff7fffffffffefef",
  "ffffff6fef7fffffff7g37/5dg19/77f7ff7g11/dg19/dffdg17/d77f7775fffdfffffffdffdg14/eceg21",
  "/7g18/cg12/dfffffcfeg11/7g13/7fef7fffffff7dff7fffffffffdfdfffeeg14/eeeeeefffefefddfdff",
  "fffffddfdg18/ddfdffdg13/dfffdddfffdfffffffddfdfffffffffdffff64e46eg12/7ff7f777f6fe75ff",
  "7g10/5g27/7fff7ffffff77ff7g26/ddfffffe7g14/66g10/ddg11/effff5g13/cffffddg36/7g15/6eg16",
  "/ef6fffff7fff7g11/cedfffffffff7ffffffeeg16/eg33/"]

/-- Packed bitset 11 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask11 : Nat := sunMask% [
  "fdg24/efff7g17/dfefffdffffffdffff5dfffffddg11/efffffddg14/dffdg32/7effff7g18/cfdfffffd",
  "g11/efffffefffeffffdg11/dcg10/5ffdffffffff7g10/eg12/6g12/dg21/7ffffff6ffffeffffffeg16/",
  "7ddefffffffff4ffff7g127/dffff7efe6g14/effeg28/dff5ffffffdfffffffefffefeff7fffffdfff7f5",
  "cg10/7fff6g73/7fff7g11/7ffffff7ffff7fffff77g24/cffdcg46/dfffdffddffffddffdfffffffefdff",
  "ffcfffffffdg48/efe7ffff7g15/eg11/dffdffffdg15/eff6ffff75g16/64g36/7ffffe5dfd7g13/dffff",
  "7ffffffcdffffffff7g13/dfddfdg12/4ffff5g11/5fffc7cg24/dfffdfffffffdfffff7g11/cffffdffff",
  "ffeffeg12/755feff6ffffff4ffd44g127/dg34/7g23/ddffffdg26/df77ffff7ffffffdffdg139/dg24/d",
  "ddf7g19/7fff7f5ffff5g28/7fffffffdfff55g73/dg16/dfffffdfffff5dg10/7g17/dfffdg29/dg35/cg",
  "31/dfffdg16/d7g18/7g27/df7g10/77g10/7ffffffdfffdf5fdff7dg23/dfeg29/dfdg38/eefefffffffd",
  "dffdfffeg10/effdg14/dg17/effffeg24/dfffffdg28/edffdfffffffefffffffffdg62/7g14/eefffff7",
  "g31/7g12/dfffffffe6g40/dg24/4g15/dfdfffff5g10/d4g12/7g30/7g71/7ffff7g11/dg18/6feffefff",
  "fff7fdg23/df7feffffcg12/7ffffdg30/7g23/6ffeffffffff5dg10/dg10/75fdfff6ffef7fffffffefeg",
  "26/eg17/7ffddg19/7fff7f7g11/dg17/5ffff5g17/dffff775dff5fffffffdffdg14/eceg21/7fff7g14/",
  "eg10/7fffffedff6g21/dfff7fef7g140/dffdd4cec6eg12/7g10/e5dfdffffffffddfdg14/ddffceg12/d",
  "fffffffff5g26/dffffffeg15/6g11/ddg10/ddffff5g11/6dfffffddg21/5feg28/cef7g14/effffffff7",
  "fffff7ffffffffcedg29/e7fffefffffff7g25/"]

/-- Packed bitset 12 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask12 : Nat := sunMask% [
  "g26/eg23/eg35/effffffdg17/dg33/eg23/efcfffffdg11/efffffeg21/eg33/eg59/eg23/6ffeg14/7g1",
  "33/efeg18/eg20/efefffffdg11/eeg10/efffffffffeff7ffeg14/6g71/7g17/77fffff7ffff7g34/ccg5",
  "3/ddffffddfffeffffffefffeffcg56/efe7ffff7g14/eg15/dffffdg15/eff6feff44g16/64g65/7g16/7",
  "g23/77g11/5g15/c7cg59/dg22/64ffeff7fffffffffd44g219/dg17/dg137/dfdg52/7fffff55g11/7g16",
  "/7g11/5g137/dg65/dg14/eg20/dg16/d7dg45/df7g10/77g11/7fffffdfffdf5ffff7g26/efeg79/dfefd",
  "fffeg13/dg34/effeg19/eeffffffdg31/efefffffffffeg25/efeeg58/eefffff7g52/e6g40/cg24/4fff",
  "ff6g17/5g10/d4g16/dg73/7g28/77g32/effeg41/eg17/7g55/efeg22/effffffff7fffffffffef7fffff",
  "ffffef7g70/7g23/dg30/dffff77ffff5g10/dg15/eeg40/eg20/6g20/effefffef7g143/dffeecceg39/d",
  "g18/ceg17/dffffcg33/eg42/eg23/eg51/eeg16/efeg21/eedg34/eg33/"]

/-- Packed bitset 13 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask13 : Nat := sunMask% [
  "746f8f592f8fffffff502f4f7b2f2ff22f6f502fffd9bf9f546fff5f3fff506f5f722f3f74ef4f547f4f50",
  "2f2fffffff583f4f513f1f722f2f54ff4ff02f8f492f8fc89f8f400f4ffa2f2ff2af2fffffffd99f9fc01f",
  "0ff11fff404f4f726f6fd00f4ff01f0f400f0fffffff580fcf511fff600fffffffff684f8fffffffc9cf8f",
  "405f4f7e6f2fff6f6f4f4f0f517f1fffffff515fff424f4f6f7fffd8cfaf405f0f5f5f1fffffff5f4f4f55",
  "5f5f4f5f0f404f0ff11fdff93f1ff99f9ff11f5ffb3f3ffbbfbff13f1ff33f3ff57f7ff33fffff7f7ff33f",
  "3fff1ffff11f1ff31f1ffffffff91f5ff31f1ff3ff1fff1f1f68ff8f482f8fe88f9f4f0fcf7e6feffb3fbf",
  "6a2faf5d5fdf6a1f8f5f1fff795fff7b3fbfffffff485fff6aafffffffff5a0fcf5f1f9f480faf489f8ff0",
  "1f8f583f0fd89f8f505f4f7a3f6ff2ff6f70ff0f591f1f711f4f513fff515fff723f2f501f0f509f0f501f",
  "0fffffff581f4f511f1fffffff581fffffffffcfefcfffffffcccfcffeefeffeefefcccfcfdddfdfdddfdf",
  "dfdfffcccfcfeeefeffccfcfcedfcfccdfcfffffffdccfcfdddfdfcccfcfffffff6c6fcf482f0fc8af8f6a",
  "2f6f7f3f3ffa2f2f482f8fffffff5f2f0f59ffffc87f4f6a2f3f582f0ffa3f1f4c6f4fffffff582f4f5d7f",
  "5fc82fff4f2f0g13/c8afff401f6f7a2f7ff2ff2f511f3ff99fbfc88faf711fff404f6f6e2f2f512f2f40f",
  "f2f5f1f7g13/511f3f420f2f400fffffcfcfefefefcfcfdfcfcfcfffefefffffffcfcfcfdfdfdfefffefff",
  "ffffcfcfcfefefefffffffdfdfffdfdfdfffffffffefefdfdfdfefcfcfcfcfcff00f8ff82f0ff8cf8ff00f",
  "4ffa3f2ff22f2ff00f0ff55f5ff00f0ff33ffff44f4ff32f6fff0f0ff81f0ff20f0ffffffffa8fcff11f1f",
  "f0ff4fffffff60ff8fc8af8fffffff408f5ffaeffff22f2f5f0f0fff1f1f420f0f711fff405f5ff32f2f72",
  "6f2f419f0g13/d88fcf5f1f1f400f0fcf8f8fe88f8fc8af8fc9afcfc88fcffbffbfffffffc8ff8fd99f9fd",
  "99f9fd99fffeaffefeaefag13/eaafffffffffdccfcfd99f9fc98f8fc88f8f622f9f482fffd88f9f510f5f",
  "faafbff33f3f400fff733f3f400f1fd99fff406f7f622f3f50ff1f401fbf400f1fffffff588f5f515f1fc0",
  "0f1fffffffffbfbfdfbf9fdf9fbfdfffdfffbfbfffffffdf9f9fdf9f9fdf9f9fffffffdfdfdfffbfbfffff",
  "bfdfffbfdf9f9fffffffdf9fffdf9f9fdf9fdfffffffe8ff8f48ff8fffff8f6cffcffaffaffaffaf4fff8f",
  "59ff9f6affff59ffff5dffdf6affaf5cff8f48ff8f48ff8fffffff7affef5dffdfcfff8f48ff8ff88fcff8",
  "2f4ff88fcff00f6ffa2ffff63f6ffffffff19f7ff00f4ff11ffff0ff4ff22f6ff00f4fff1f4ff88fcfffff",
  "fff82f4ff11f5ff00f4ff00f4f740faf5a2f0ffaafafdf4f4ffaafffff3f3fd8cf8f5f1f9fffffff531fff",
  "524f5f736f2fd98f8fd89fffd40f1fffffff5c0f4f555f5f502f0f5f8f0f791fffff7fffffffff591fff7b",
  "3ffffb3fff5dffff791fffdf1fff7b3fff595fff7f3fff591fff59ffff5b5fffffffff595fff5d5fff791f",
  "ff5f1fff689fcf483f4ff99fef6aff6f7a3f6ffaff6fea1f4fd99fff481f4f593fff485f5f6a3f6f7c1f4f",
  "cf9fcf489f4fffffff5c1fffd99fdf4a3f4f591f5ff2afaffa2f2ffaafaff22f6ffa2faff66f6ff22f6fff",
  "fffff62f2ff33g10/26f6ff32f6ffffffff22f3ffffffffa3f6ff33f3ff22f2ff3ff3f602f8ffd2f0fcaaf",
  "8g17/2f422f0f51ff1f4f2f0f5f3fffd8efcf666fff702f0f587f0f446f4fffffff582fff737f3f4f2f0f4",
  "22f1f71bf9f7b7f3fddbf9fffffff7b7f7ff33fbf5f3f1fffffff553f3f533fffdfffff777f7f733f3ff13",
  "f1f533f1fffffff597f5f513f1fd33f1f513f1f726faf48ff1fffffffd9dfff7a6f6ff2ffaf404f4f51ff5",
  "fd15f1f515fffffffff626f2f504f0f62ff2fc8cfcg15/7f3fffffff424f0f6c0f8f48af0fc98f8f440f4f",
  "feafafffffff404f0ff11f1fc88f8f53ffff404fff73bf3f511f1fffffff644f4fffffff580f4f55g10/40",
  "0f5ff00f8f482f0fffffff600f4g19/531f1f444f5f591fff414f4feaafbff44f4fffffff42ff2fffffff5",
  "a0f4f511f1f40ffff412f0f6affaf6fff2fc8ff8f48ffcf7bff2ffaff2fffffff59ff9f48ff0f59ffff59f",
  "f5f6aff6f59ff8f59ff1f4cff4fffffff59ff4f59ff1f48ff0f59ffff608f8f482f8fc9af8f5f3fdf7aaff",
  "ff6ffaf400f8f511f9f42ff8f777fff404fcf733fff5f0f8f401f8f410f8fffffff580fcf511f9fcf8faf6",
  "44fff600f8ff82f0fc88f8f601f4g13/c00f0ff19f1f401f0f711fff41ff4f722f2fffffff401f0f622f2f",
  "ffffffd80fcf5f1fff48ff0f600f0fff0ffffcfffff88ffff22ffffa2ffff62ffff00ffff11ffff00ffff9",
  "1ffff04ffff22ffff00ffff01ffff00g10/8fffff91ffff22ffff2afff"]

/-- Packed bitset 14 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask14 : Nat := sunMask% [
  "702f8f582f0fffffff502f4f7b2f2ff22f2f502fffd9bf9f546fff5f3fff506f5f722f3f546f4f547f4f50",
  "2f0fffffff583f4f513f1f722f2f54ff4f600f8f482f0fc89f8f400f4ffa2f2ff22f2fffffffd99f9f401f",
  "0ff11fff404f4f622f2f500f0ff01f0f400f0fffffff580f4f511fff400fffffffff604f8fffffffc9cf8f",
  "405f4f7a6f2fff6f2f4f4f0f515f1fffffff515fff404f4f6f7fffd8cf8f405f0f5f5f1fffffff5f4f4f55",
  "5f5f4f5f0f404f0ff11f9ff93f1ff99f9ff11f5ffb3f3ffbbfbff11f1ff33f3ff55f5ff33fffff7f7ff33f",
  "3fff1ffff11f1ff11f1ffffffff91f5ff11f1ff1ff1fff1f1f68ff8f482f8fc88f9f4f0fcf7e6feffb3fbf",
  "6a2faf5d5fdf481f8f5f1fff595fff7b3fbfffffff481fff6a2fffffffff580fcf5f1f9f480f8f481f8f70",
  "1f8f583f0fd89f8f501f4f7a3f2ff23f2f50ff0f511f1f511f0f511fff515fff723f2f501f0f501f0f501f",
  "0fffffff581f4f511f1fffffff501fffffffffcfefcfffffffcccfcffeefeffeefefcccfcfdddfdfdddfdf",
  "dfdfffcccfcfeeefeffccfcfccdfcfccdfcfffffffdccfcfdddfdfcccfcfffffff6c6fcf482f0fc8af8f6a",
  "2f6f7f3f3ffa2f2f482f0fffffff4f2f0f59ffff487f4f6a2f3f582f0ff83f1f4c6f4fffffff582f4f5d7f",
  "5f482fff4f2f0g13/c88fff401f6f7a2f3ff2ff2f511f3fd99fbfc88faf511fff404f6f622f2f510f2f40f",
  "f2f5f1f3g13/511f3f400f2f400fffefcfcfcfefcfcfcfdfcfcfcfffefefffffffcfcfcfdfdfdfefffefff",
  "ffffcfcfcfefefefffffffdfdfdfdfdfdfffffffffefefdfdfdfcfcfcfcfcfcff00f8ff82f0ff88f8ff00f",
  "4ffa3f2ff22f2ff00f0ff55f5ff00f0ff33ffff44f4ff32f2fff0f0ff01f0ff00f0ffffffff88fcff11f1f",
  "f0ff0fffffff60ff8fc8af8fffffff400f5ffaaffff22f2f4f0f0fff1f1f400f0f511fff405f5ff32f2f72",
  "2f2f411f0g13/d88fcf5f1f1f400f0fcf8f8fe88f8fc8af8fc98f8fc88fcffbffbfffffffc8ff8fd99f9fd",
  "99f9fd99fffeaffefeaafag13/eaafffffffffdccfcfd99f9fc98f8fc88f8f600f9f482fffc88f9f410f5f",
  "faafbff33f3f400fff733f3f400f1fd99fff404f5f622f3f50ff1f401f1f400f1fffffff580f5f511f1f40",
  "0f1fffffffffbfbfdfbf9fdf9f9fdfffdfffbfbfffffffdf9f9fdf9f9fdf9f9fffffffdfdfdfffbfbfffff",
  "bfdfff9fdf9f9fffffffdf9fffdf9f9fdf9f9fffffff68ff8f48ff8fffff8f48ffcffaffaffaffaf4fff8f",
  "59ff9f6affff59ffff5dffdf6affaf58ff8f48ff8f48ff8fffffff7affef5dffdf4fff8f48ff8ff88fcff8",
  "2f4ff88fcff00f4ffa2ffff23f6ffffffff11f5ff00f4ff11ffff0ff4ff22f6ff00f4fff1f4ff88fcfffff",
  "fff80f4ff11f5ff00f4ff00f4f700f8f582f0ffaafaf5f4f4ffaafffff3f3fd88f8f5f1f1fffffff511fff",
  "504f5f732f2fd98f8fd89fff500f1fffffff580f4f555f5f500f0f5f0f0f791fff7f7fffffffff591fff7b",
  "3ffffb3fff5dffff591fff5f1fff7b3fff595fff7f3fff591fff59ffff591fffffffff591fff5d5fff591f",
  "ff5f1fff681fcf483f4ff99fcf6aff6f7a3f6ffaff6f481f4f591fff481f4f591fff485f5f6a3f6f581f4f",
  "cf9fcf481f4fffffff581fffd99fdf481f4f591f5ff22faffa2f2ffaafaff22f6ffa2f2ff66f6ff22f2fff",
  "fffff22f2ff33g10/22f2ff32f2ffffffff22f3ffffffffa3f6ff33f3ff22f2ff3ff3f602f8ff82f0fc8af",
  "8g17/2f402f0f51ff1f4f2f0f5f3fffc8efcf666fff502f0f403f0f446f4fffffff582fff733f3f4f2f0f4",
  "02f1f713f9f7b3f3fd9bf9fffffff7b3f3ff33f3f5f3f1fffffff513f1f513fffdfffff777f7f733f3ff13",
  "f1f513f1fffffff593f5f513f1f513f1f513f1f626faf48ff1fffffffd9dfdf7a6f2ff2ff2f404f0f51ff1",
  "f515f1f515fffffffff626f2f504f0f62ff2fc8cf8g13/7f7f3fffffff404f0f600f8f482f0fc98f8f400f",
  "4ffaafafffffff400f0ff11f1fc88f8f51ffff404fff733f3f511f1fffffff444f4fffffff580f4f55g10/",
  "400f1ff00f8f482f0fffffff400f4g19/511f1f444f5f511fff414f4feaafbff44f4fffffff40ff0ffffff",
  "f580f4f511f1f40ffff410f0f6affaf6fff2fc8ff8f48ff4f7bff2ffaff2fffffff59ff1f48ff0f59ffff5",
  "9ff5f6aff2f59ff0f59ff1f4cff4fffffff59ff4f59ff1f48ff0f59ffff600f8f482f8fc98f8f5f1fdf7a2",
  "ffff2ffaf400f8f511f9f40ff8f777fff404fcf733fff5f0f8f401f8f410f8fffffff580fcf511f9fcf8f8",
  "f444fff600f8ff82f0fc88f8f401f4g13/400f0ff11f1f401f0f511fff41ff4f622f2fffffff401f0f622f",
  "2fffffff580f4f5f1fff40ff0f400f0fff0ffffcfffff88ffff22ffffa2ffff22ffff00ffff11ffff00fff",
  "f11ffff04ffff22ffff00ffff01ffff00g10/8fffff11ffff22ffff22fff"]

/-- Packed bitset 15 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask15 : Nat := sunMask% [
  "fffffffdffdffffffff4ffdfffffeffffffff6ffffddffdff7g17/effffffffdfddffcff4ffefffffffdcf",
  "fffddffdg31/e76fffff6ffffeg16/e7ffffff7fffe7fffff76fffff7ffff7g24/7g27/dfffdfddffdg19/",
  "d5ffdffffffffdfffff7g10/dfffffd5ffdfffffdg11/dfd5ffdg146/eefffffdfdffeefeffffffffeefef",
  "fddfdfffffcfffdg28/eg11/ecfcfffffdffffffffedg133/dg21/efeffeefefdddfdfffffffdfffffefff",
  "dfeeefefffdfdfefffeffcffcg13/ddffdg20/dffffffeg17/efffffeg16/dfffffdffffffeg16/dg11/de",
  "ffffdg12/eg28/eeffffeffeff77g23/efeffeefefff7g28/7g18/dg11/efffcfffdfffefefffffffffcff",
  "fffffffeg11/efffcfffefefffffffdfffffffffdg13/dfffdg265/dfffdg37/dddg39/dddfdfddffdg15/",
  "7fffffffffdfcfdff77g11/7g10/77fffe56fdfdfdfffe56fffe6g10/effffff5ffdg41/dfdfdg27/dffff",
  "fffffdg11/dg13/dg19/dfffdfffdg29/efecffdffefffffeffefffffffddffdfefffffdffffffdffdg11/",
  "dfcfffcffcg16/dg12/effffffdffffdffdfffcffff74fffffefffff7g10/7g11/d5g10/76g13/dffdffdf",
  "ffffffffeffff5ffdfffffffff6g23/7g23/7g11/7ffff77g22/7g17/7g35/dg24/7fffff7g10/d7fffff7",
  "fffff5ffffdg17/d5fffff7g11/dg10/dffdfffffeffefffffeffefffffefffffcffffffffdfffffdfffff",
  "fffdffeffefffffdffffffffcg11/cffffddg29/eefeff6fffffe6ffffeffefff6fefffffffff7g16/6ffe",
  "fff7g10/eg17/77g22/dffdg23/eff6efffd5ffdfef6fffdf7g17/7fdfdd7fcffcffcfffffffdc7ffff77g",
  "142/dffdfffffffdddg10/effeffeefefdffffffdffdfdddg11/efefdfdfdffffffffcffeg26/ecg125/7f",
  "fffdg34/d75fdfe76fdfdd5ffff57fdfffffffff5fdg11/efffffffdf4fcfd77fdfffffffff6g130/dffdf",
  "ffffdffffffffeeffffeffefff4fcff55fdfffffffff7ffffdefeff77fffff5fffff7feffdffcfffffffff",
  "4fcffd7fdffffffffe4g16/eefefeeg29/77feffffffff7ffefff6fffffffffefffeff6ffeffffffffeeg1",
  "7/6g123/"]

/-- Packed bitset 16 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask16 : Nat := sunMask% [
  "g138/ef6fffff6ffffeg100/dfffdfddffdg19/d5g28/dffffff7g174/eg10/eefeffffffffeg14/eg62/e",
  "g134/dg21/efeffeefeffddg15/effffffeffffffdfdfefffeg44/dffffffeg17/efffffeg77/eg28/efff",
  "ffeffeff77g28/effffff7g59/eg23/dg21/eg311/dg126/77g11/7g10/77ffff5ffdfffffffe77ffff7g1",
  "0/eg51/dfdfdg27/dfffffffffdg85/ecffdffefffffeffefffffffddg32/dfefffeg51/eg11/efffff7g8",
  "3/7g23/7g23/7g94/dg24/7g17/7g53/dg19/eg11/eg11/dffffffffdg26/dg56/eeffff6ffffff6ffffef",
  "fffff6g88/dg26/eff7efffd5g36/7feg164/dffdfffffffdddg10/effeffeffefdffffffdffdg19/dfdfd",
  "g39/dg130/dg34/d75ffff7g11/7g12/5g41/7g133/dfffffdfffffffffeffffeffefff4fcff75g22/7fff",
  "fff5g58/eefeffeg32/effffffff7g20/eg33/6g123/"]

/-- Packed bitset 17 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask17 : Nat := sunMask% [
  "g19/effffffffeffffffffeg29/eg14/effeffeffffffffeg40/ef6fffff6ffffeg17/7ffffff7g22/7g52",
  "/dfffdfddffdg20/5g11/dg16/dffffff5ffdfffffdg11/dg152/eeg10/eefeffffffffeeg13/eg44/eefe",
  "g14/eg134/dg21/efeffffffffddfffffffffdfffffefffffeeffffffdfdfefffeffcffcg38/dffffffeg1",
  "7/efffffeg16/dg41/deg17/eg28/efffffeffeff77g28/effffff7g59/efffcfffdfffeg11/dg21/eg17/",
  "dg293/dg41/dddg39/dfdg40/77g11/7g10/77ffff5ffdfdfdfffe76g15/eg51/dfdfdg37/dg25/dg19/dg",
  "37/effcffdffefffffeffeg19/dg21/dfdfffdffdg44/dffffffff7g12/7g10/7g11/d7g10/7g14/dffdff",
  "dg27/7g23/7g23/7g11/7g142/dg56/effeg14/efffffcg35/dffffffffeg11/eg35/eeffff6ffffff6fff",
  "feffffff6g46/eg68/eff6effff7g12/7g25/effeffeffffffffeg149/dffdfffffffdddg10/effeffeffe",
  "ffffffffdffdg19/dfffdffffffffcffeg27/dg130/dg35/75ffff7ffffdd5ffff77g11/5g21/df5g17/7g",
  "139/dfffffffffeffffeffefff4fcff75g11/7g17/5fffff7fffffffefffffffff4feg14/e4g17/efefeg3",
  "3/effffffff7g16/efffeff7ffefffffffffeg17/6g123/"]

/-- Packed bitset 18 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask18 : Nat := sunMask% [
  "ffffcf7dffdffffffff7ffffffff6fffff6f77g10/d5ffff5g11/77ff7f7dff4f55ff4f55ff6fffffff5df",
  "f7f55ff5ff7ffff5dff6ffceg10/dfffffeeffffeefffffeg16/5fffffdg11/7effffdeffff4fffffceg10",
  "/cfffffdfffffcg10/6cffcfffffffcdffdfceffff7eff6fffff6f4fffcg19/e6ffff6fffffdcffff44ff4",
  "f5fff5g11/4f55ff5f4fffff44ff6g121/6cg10/eeefff5fcfff7eefeffffffffeefeg11/cfffdfff7ddff",
  "f7g11/4cffff7eefffffffff5eefcf5fffdf4dffff4cdfeg127/dfffdg14/effefffefeg19/dfdfffecffd",
  "fefefeffccfcfceffcfdcffcffffffffeefefddffdfeeg10/7cefcffffffffeefeffeefff7fffffffefef7",
  "eefcfffffffffef4f7ffffffcff6f7fef7ffffffffeff5f7cef4fffffff7cef4f7dff5ffcffff7fef6g13/",
  "ccffffcedfff7eefffffff6f57ff7g14/ddffffccfef6fef6ffdef6g25/ddffff56g12/cfcfffffffcfcff",
  "fcfdfffffffefffffffcfcfcg19/efefcfffefffffffffdfffffdg13/eg15/dfcfefffffdffdff5g17/7ff",
  "fff7ff7ff5ffffffff5ff5ffffffff5ff5ff7ff7fffffdffdff5ff7ff5g11/dffdffdff5g10/6cffdg13/4",
  "6cg13/7f7fff7ffffffff7ef6ffddffff7dfdff7efef7eff6f55ff4g13/dcffef5fff5fc4ffffcfcfefecd",
  "fcfffffffcdefcfcecg15/cfffcg13/dddfffeeffeg31/dcefcfddffffcdffffeccfefefefdfffffffdfcf",
  "df7fefffffefffffff7f4g11/ddefdfdfdfff6def7f6fefffffffffcdg16/7fef7ffffffffdg16/dfffdfd",
  "fdfffdg29/dfffdfffffffffdfdg13/dfffffdfffdfffffffdfffffdfffdfdg12/effefddffdfffffcffff",
  "ffffeffffffffefdg17/ddfffffdffdffffffffcffcfdfffdffdffdg13/ddffffdfffffdcg11/dff5ffcff",
  "cff6effffeefffffff6g20/dg11/7ff6ffeef4fffff4ffcffcffffffffcff4ff5fffff4fffff6ef6g11/7g",
  "23/7g19/7g30/7ff7g11/7fffff7f77ffff7ffffffdg16/5fffff7g11/7g17/7ffffffdg10/5dffff5dfff",
  "f5g11/7fffff5dfffffdffffdfffffeedfcfffffdfffffef6effff7effffffff6fffdf4fffffffdfffcf5f",
  "ffff6edf5fefffeffedf4fcfffcf5eff4fffffff5effffdfffff4effff5fdf7ffeffeffffffffeefeffeef",
  "fffeefefffff6ff6ef6g33/ef6ffffffffeeg10/efffff7fffff6fffff7ff7feeefefffff7g23/efe6ef6f",
  "ffffffffef7ffffffffeefefe7effffeef6ffeffeffeefeffffffffefffff7ffffefffffefef7g122/effe",
  "ffdffdfffffffdfdfffffffefffffefcecfcfffffffddffdfdddg11/efefdfffcfeeffefdcffcg25/cecfe",
  "g122/ccfcfddg10/eecg27/d7ff5f5ddfff6fefffeg17/56ff6fffffff5eef4f55ff5ffffffff5ef6g121/",
  "eecfcf5dfffffdffdf5fffff7eefffffffeff6cfcg13/7fffff75ffdfffffff5fefef45ffcf55efeffffff",
  "f5eefff5dffdfffffff64cfffedcfcffdff5fcdcfcfeg29/d5ffcf7ddffff5ffcf7fef6ffffffff5ff4f77",
  "ef7fffffffddefcf5fffff6ffffff5cf6g121/"]

/-- Packed bitset 19 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask19 : Nat := sunMask% [
  "g28/effffffff7g29/7g11/7ffeff7ffeg56/eg23/7g17/7g11/6g44/dfffffffdfffdg44/7g10/dffffff",
  "5ffdfffffdg11/dfd5ffdfffffffd5g137/eeg10/eefeffffffffeefeg11/efffdfffffdg16/efffffeeg1",
  "0/eefcfffffdffffffffeg134/dg17/efffefeg19/dfffffefffdfefffefffdfdfeeffcffcffcg13/ddffd",
  "g15/eg11/eg17/efffffeg22/dg24/eg10/dfffffdg12/eg15/deg11/eefffffffefd7g17/ddffffdcfefe",
  "fffeg32/dg20/dfffffffffeg13/efffffffdfdg21/efffcg13/dg19/eg141/eg77/dg17/dfffffdg11/cf",
  "efffffffdfffffffdfffdg19/dg17/dddg39/dfffdfddg16/efefdfffffffdfdfdg19/cg12/defdfdfdfff",
  "edeg15/eg51/dfdfdg37/dfffffffffdfdg13/dg17/dfffffdg33/effffffffeffffffffefdg17/dffffff",
  "dffdg11/dfdfffdffdg16/dg12/cg14/dg44/dg11/7g14/dffdffdg14/5g11/7eg88/7g106/dfffffddg22",
  "/ddg10/dg21/eg17/efffffeg29/eg14/eg11/eg35/eefeffffffffeefffffffefffefeg44/eeg16/7g11/",
  "7g42/eg11/eg11/eg16/efffffeeg10/efffff7g10/efeg130/dffdg23/efeeefeffffffffdffdg17/efdf",
  "ffdffffffffcffeg25/cg127/dfdffdg41/7ffdfdddg39/dfffdfd7ffdffffffff5g128/dffdffffffffdf",
  "fffffffeefffffffeff7cfcg20/5ffdg20/5ffefffffffffeffffdg11/4cfffefeg11/efeg35/effffffff",
  "7ffefffffeg11/eff7eg11/efeg14/7eg123/"]

/-- Packed bitset 20 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask20 : Nat := sunMask% [
  "ffffff7g29/77g11/7ffff7g11/77g10/77ffff77g17/7fffff7g35/eg23/5fffffdg11/7fffffdfffff4f",
  "ffffdg11/cfffffdfffffdg10/7fffdfffffffcfffdffffffffeg10/4fffdg19/e6ffff6fffffdcfffff5f",
  "fdf5g15/dfddffdg146/eg11/effeg50/dfffffeg11/effffffffdffffffffcg130/dfffdg14/effefffef",
  "eg19/dfffffecffdfefffeffccfcfceffcfdcg16/ddffdg26/eeg17/efffffeg11/efff7ffffffcffff7g1",
  "7/7eefffffffff7cffff7dg12/eg15/ceg11/eefffffffff57g17/ddfffffffffeffffffdeg27/ddfffff7",
  "g12/dfdfffffffcfcg21/cfcfdg19/efffcg13/dfffffdg13/eg15/dfcg159/7g12/7g11/7fffff7ffff7f",
  "ffff55g22/5ffffffdffffffdfffffdfdfffffffdg41/dddg39/dfffdfddfffffdfffffddg129/dfffffdg",
  "49/dfdg13/dfffffdg11/dfffffdg23/ddffdfffffcffffffffeffffffffefdg17/ddg20/cfdfffdffdg16",
  "/ddg11/cg14/dfffffeg17/eg20/dg11/7ffeffeefcfffffcffcg11/dffdff5g11/7eg177/7ffffffdg10/",
  "5fffffdfffff7g11/7fffff5ffffffdg26/eg17/eg19/7fffff7effffffffeffeffefffffff7eg10/7eg35",
  "/eg12/efefffffeff7eg35/eg10/eeg10/efffff7fffff7fffff7g42/eg11/eg10/eeg10/eeffffeg17/ef",
  "ffff7g12/eg159/dfdg16/ddg15/dfffffeeffffdcg28/cecg129/ddg46/5ddfff6fefffeg17/5eg10/5fe",
  "fcf5dg11/deg129/7dffffffffdg17/eff7efdg13/7fffff75ffdg13/45ffcf55g10/5eefff5dg10/e5eff",
  "fffffdffdffdfcfefcg32/5ffff7g11/7fffeffffffff5ffcf77efffffffffdfeg141/"]

/-- Packed bitset 21 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask21 : Nat := sunMask% [
  "g120/24ef4b216201746ec5a8aa8b2022016ce64faaaa89212f01e4ff5560e2f9f5f75f66f66f20a601302",
  "20f313359ffffff6476c5202201f9b3f1a0221151ff17ffffff51fbdd9bfb9f11f39519f31577f75d11fb9",
  "dffffff91f3f5f5f75d33f73791ff1ff1f71d19ff5dfffffff5f7dd91f315f5f3f591f397444f476456454",
  "46ecd666e674446554f465546464d454e45c566454fc6f567666f66f6e7444645c4664d4c474dffffff465",
  "6cdc44655f7dff5c44655f00f5fff4221f22af3f80a03f00281f80281f22209f11a01f47645f182f1ff464",
  "df3f333f222f3f5f75df102f9fffffff4664ff01281f3f7f3f0821100ff0fa05201000acff0ff03888fe94",
  "cc64522222b898b8bd577552282f1edfecfffffff800261002a09010ff9ffffff464645400203f99bf1f44",
  "655223f23afce89ff2fe3000e430006011f0601220609232e63ffffff0ff6f167c64d22f6230c060f20260",
  "9900649g12/444645f197f3800651202ff33042f1200af1ffffff3113f1b8caf92302f923faf3e476fd288",
  "2f16546fd22faf3ffffff24f2f92226fbffffff6446f56446f5f193f5a003f1f4ff07f24205000ac5888af",
  "f0082454c46c557575d898a8dc4f64f0086f5edcecd22fa2701060f51ff9dg12/444645004f05f1b3f5fff",
  "fff44ff476fcf47cceecd465e474446c5cccecd57575dffffffcfeedd44f6f565f74df6f767fcfecd4f664",
  "d4546fdffffff666667444f45f7f7ffd44655g120/222ffb2f4ff92f0ff9230afbaa8af9ffffff2222fb23",
  "0afbfeeeff22c2f9ffdffd22f2fb2242fd62f2f92202ffffffff66cefd2202f9f3f3f9f646fd44ffc7ffff",
  "ff444fc7444ec75557d74f46c74746g14/4cc6f76546df66f6ef4446cfffffff44c6cfffffff4446cf4446",
  "e7ffd7f7c446d7800f07a8ca8d999bdd222aa7ffffff4c5e45020a0d232a27c46e450f8af5654e4dffffff",
  "222a27a22a6f000a4dffffff44ce452f2af7g12/480f03624201511bf1400a0f40022ffff6454a02f9412e",
  "01c46e4540f2f165465deafaab4002014822095113fbffffff4f4645c002f1f5f7f5c2f31f084f23284203",
  "088ac1082a030816014c4e4fce464d09fa11cf66454cc7f57d575d2af22308830348261ff80a59ffffff5f",
  "5755080225ff93f1f812914c6f47aa6201096be1086a03ffffff096241g18/88e2f16df64faaf22308f201",
  "08630908f249ffffff5d7755096221fdf7f5aa6f3344ff6f2272a3263af380fa03001221f81201ca9af901",
  "1af1d4764d0092ff67d64d62f223f232230032f900125fffffff44564540f201ffffff9513f9446ff72072",
  "05ff2fc50f2a07022205c8aafd22f20d113b95d577f566e6f7ff664d22f32700230df2262d456f4dffffff",
  "4c66f5f022f5f1b3f5c02215804f03a2622f236ee3024f0301424108c203824209ffffffddfffd00c2ff65",
  "6f4d62f3230f4201ffffff02c259ffffff44464588caf9f1d3f5c44655f46f4ff17319f0eacff02f0bf12f",
  "8df82209f22209f56e4df4f65ff0a2f9f5775df2f22bff2309ff2f2bf0224dfffffff566fdf02209f1b3f9",
  "f2f21d000f23204ae3000ae344cef7040a2b081f2ff20a2b010a23c46e770fdaf3edceefffffff000af354",
  "6e6f040a6bffffff444f77000a63ffffffc40a33200f03204201248ac1a1fa0331f311288a01621229214a",
  "01f466452292f16546fdffffffa8fa89ffffff204249fffffff446fd200281f3bbf3a002fd8c8f8facca99",
  "8c9ac98c8a8b9f9bd98c8aad8e8ac98dce89cceecd8c8af9fddfddfefaab8c8ea98cae8b8c8ac9ffffffcf",
  "fecd8caa8dfd9ff98c8e99g120/100fffb04301100ac19f8a8b50f20f5e4645120249554e45d466451082f",
  "f75664dbafaaf100285ffffff100269ffffff544645100201f1b3f19022f1ffffff226a63400ac1898adb4",
  "00a41ffffff034a49031a4fd57f55088af9674e4d22faf3400e41102a49004a49ffffff555f55111b55f19",
  "bf1880a55eccfcf75d775755fd5555f576c4645cccecdc646ff454e45ffffff44c6f575d75d66f66755466",
  "544664f44c66fffffff4446655c46f7f5d7ffc4465544ef57646745446fc5447e47ffffffcfeecdffffff4",
  "7eef5cc76c545e6f5f566cd6ef667f4674f44664d446f4dffffffcceecd466645f5f7f5e76e77g120/"]

/-- Packed bitset 22 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask22 : Nat := sunMask% [
  "g120/202f03206201646ec5a8aa8b2022016c664faaaa89212f01e4ff4520a2f175f75f66f66f202201202",
  "20f313359ffffff646645202201f1b3f1a0221111ff17ffffff11fbd599fb9f11f31519f31557f75d11fb1",
  "5ffffff11f3f575f75d33f33711ff1ff1f31d11ff5dfffffff5f75511f315f1f3f591f315444f476446454",
  "44ec5666e674446454f464546464d454e45c466454fc6f567666f66f66744464544664d44464dffffff444",
  "645444655f5d7f5c44655f00f0fff4201f22af3f00a03f00201f80201f20209f10a01f46645f082f1ff464",
  "df3f333f222f3f5775df002f9fffffff4464ff00201f3b3f3f0021100ff0f204201000acff0ff03888f894",
  "c464522222b898a89d577550082f1edfecfffffff000201002209000ff9ffffff444645000201f193f1f44",
  "655222f23afce89ff2fe3000e030006010f0601020609232e23ffffff0ff6f165464d22f62300060f00260",
  "9000649g12/444645f197f1800611200ff32042f1200af1ffffff3113f1a88af92202f921faf1e466f5208",
  "2f16546fd22f2f3ffffff20f2f92222fbffffff6446f56446f5f193f1a002f1f0ff07f04205000ac5888af",
  "f0002054c464557575d898a8dc4f64f0082f5edcecd22f22700020f11ff1dg12/444645000f05f193f5fff",
  "fff44ff476f4f45cccecd444e47444645cccecd57575dffffffcfeecd44c6f565f64df6f667fcfecd4f664",
  "d4446fdffffff666667444645f7f7ffc44655g120/220ffb2f4ff92f0ff9220afbaa8af9ffffff2202f923",
  "0af9eeeeff2282f9ffdffd22f2fb2202f922f2f92202ffffffff6646fd2202f9f3f3f9f646fd44ffc7ffff",
  "ff444fc7444ec75557d74f46c74646g14/44c6f76546df66f6e74446c7ffffff4446cfffffff4446cf4446",
  "c7ffd7f7c446d7000f07a8ca8d999bdd222a27ffffff4c4e45020a0d232a27c46e450f8af5654e4dffffff",
  "222a27222a2f000a4dffffff444e452f2af7g12/400f03604201511bf1400a0f40020ffff6454202f9410a",
  "01c4664540f2f165465deafaab4002014022095113f9ffffff4f46454002f1f5d7f5c0f21f080f03284201",
  "080ac1080a030802014c464f4e464d09fa01cf66454cc6f57d575d2af22308020108221ff80259ffffff5f",
  "5755080201ff93f1f802114c6f47286201086ac1086a03ffffff086201g18/08e2f16df64f2af22308f201",
  "08620908f249ffffff5d7755086201fdf7f5aa6f3344ff4f227223223af300fa03001201f812018a9af901",
  "1af1c476450092ff65564d22f223f232230032f900125fffffff44564500f201ffffff9113f1446ff72062",
  "05ff2fc50f2a0700220588aafd02f20d113b15d577f566e6f7ff664d22f227002205f0220d446f4dffffff",
  "4466f5f022f5f1b3f5802215004f0322622f226ae3004f03004201084201024209ffffffddfffd00c2ff65",
  "4f4d22f2230f4201ffffff004259ffffff44464588caf9f1d3f1c44655f46f4ff17319f02acff02f0bf02f",
  "09f82209f22209f56e4df4f65df0a2f9f5775df2f22bff2209ff2f2bf02249fffffff466fdf02209f1b3f9",
  "f0f219000f23204a23000ae3444ef7000a23080f2ff20a2b010a23c46e770f8af3edceefffffff000af344",
  "6e6f000a6bffffff444f77000a23ffffff800a33200f03204201200ac120fa0331f311280201220209210a",
  "01e466452082f16546fdffffffa8fa89ffffff200249fffffff446f5200201f3b3f3a002f18c8f8bacca89",
  "8c8ac98c8a8b9d9b998c8a898e8a898d8a89cceecd8c8af9fddfddfefaab8c8a898caa898c8ac9ffffffcf",
  "fecd8c8a89fd9ff98c8a99g120/100fff304201100ac19f8a8b10f20f5c4645120209554e45d466451082f",
  "f75464dbafaab100201ffffff100249ffffff544645100201f193f19002f1ffffff226a63000ac1888acb0",
  "00a41ffffff020a49010a4fd57f55008af1654e4d22faf3000a41002a49000a49ffffff555f55111b51f19",
  "bf1800a51cccfcf755755555fd5555f57444645cccecd4646fd454e45ffffff44c6f575575d66f66744464",
  "544664d44464dffffff4446454446f5f5d7ffc44655446f47646645446fc5446e47ffffffcfeecdffffff4",
  "56ef5c4664544e6f5f5664d66f667f4664f44664d446f4dffffffcceecd446645f5f7f5e66677g120/"]

/-- Packed bitset 23 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask23 : Nat := sunMask% [
  "g120/eeg11/ceeffeeefff6e76ffffffffeeeefffd7fffe5fffffdf7fff5ffff67f6ffecf6ff747efffdg1",
  "0/6cffff75f7fffdf7ffe66effddffdfffffffddffdfffffff7ff7ffffffff7fffdff5g13/7fff7fffffff",
  "7ffddfffff5ffdf5fffdffffffffdffdfd5f7dff5f7g129/d6fdfff7fffffeeffff4effff67efff7fffff6",
  "6effddeffff76efffd7ffff4fcffff7ffff66fffdfffffdf6fffffffffdffcffff7dffff7fffdcedg121/e",
  "effffffdfdfffefefeeeffffeg28/dfffffefffdfefffefeccfcffcffcfdcdfcg13/ddffdg13/6c6g21/7f",
  "7fffffffff6f4g10/d7fff7fffffedcfff6g17/7e6fffffffff6cffff7dfffffdffffef4g15/eeeeefeece",
  "ff6ee6efff7fff5777dffdcefffffffffdd7ffedcfcf6ffeef4d46cg32/5g14/dfffdfffcfeefffedeg14/",
  "dfdfdfffffffcfefdfddfffffdffcfffffefffffffdffecfdddg10/eeg15/dcdedg121/6eefff7f5fffffd",
  "fff67cg15/7f77ffff4fffffeg16/7f7ff6ef7ff76g16/eedg10/7f7ffffcfff4cffcfffffffccefcf77ff",
  "ff7ff7ffffffffc7f6g14/5dd7ff654fdfe7f6ef5d77dg19/4e4fcf55fffffff7ffe46edffd6fdfffffffd",
  "ddfdf776g11/7fff474effff6effc5eedf5fdfff674g16/77fffdddfdfffffff4dcfdg19/dfffffffffdfd",
  "fdfffffdg33/dfffffffdfdfffffffdfdfdfdfffffffdfffffffffdfdfffdg17/7e6fff7d5fdffccfcf7e6",
  "ffffe7fffff7fffde5ffffdffffdf6fcf5ddfff7d5fdfffffff5ccfdf5f7fdffddfdfffffff5f5fdf5dg11",
  "/c5fdg11/dfcdefefff6g11/7g21/ddg14/efefffef5fffcfddffcfffffff5d7fdfddfffffdffffef6fff4",
  "cffefff7ffffeffffe7feffeeffefff7fffdffffff77effdf7fcf5dfffff7ffff67feefffffefdcfefff57",
  "fdfffffffdc7fefdfffdfffffffd57fff5g15/df7fffff7ff7g11/7dfffffffdff7ff7ff7ffffffdf7ff7f",
  "f5ff7dfffffff5fffdfffffff7ffffffff7ffffffffdfffdffe7feg11/ef767fff7fffeg25/7ff7ff77ffe",
  "fffffef7f76efffffff76f6fffffffffe7g10/7f7fff77ffffeffcfff7ffffcfeeff66fffff6feffffffff",
  "666cff5effffff6dffdf7g16/67cffffffff467cffffffffd6ffff5f7fff5f7fff6fedfee6fffff7ffffee",
  "efff7g12/7fffff6efff7ffffe76eg10/eg10/e6efffefeg14/ee6ffff7g10/e66effeeefeg13/e7ffff7f",
  "f7ffffffff6f76fff76effff66ef7ff7ff67efffffffffeefeefffffff7f66efffffffff7fff77fffff7ff",
  "fff67fffecffcffdffdfccffcfeeceg14/dfdfdffdfeffddffdffffffffddfdffffeefcffeeffcffcfdcce",
  "cfffffffdfffdfddffdffdffffcffedg121/de6ffffd5fdfdecfcfffcg11/7g10/74fffd5ffcf5ddfff756",
  "fffffffef5f4fcfffffff544fefffffff5c4fcf57ffdffffffff46g123/edefff7fdffffddfff7f5fff6e6",
  "6ffffffffc646fff54effffffff7ff7ff75ffffeffeff5f4fff557eff54d6ffffffff4c4fff5df7fff5fff",
  "fe44effcdefdffd7fdfcdefcfeg24/7efffcd77cf7df7fff56fcf6ff7effd67ef55ffcf756fffffffffdde",
  "fcffffffff5f7ffe76g123/"]

/-- Packed bitset 24 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask24 : Nat := sunMask% [
  "g133/dg11/ef6g11/efffffffff5fffffdf7fffffffff7fefffffeff74fefffdg10/7cffff7dfffffdf7g1",
  "2/dfffffffddg22/7g24/7g10/dffffff5ffdg14/dffdfddffdg134/dg13/eg10/e7efffffffffe7g11/7e",
  "ffff7g11/7ffffeefffdg17/dffcffff7dffff7fffdeg177/dfffffefffdfffffffffdfdffdffcffddg15/",
  "ddffdg49/6fcg21/edcfff6g18/eefffffffff7cffff7dfffffdffffefcg15/eefefffffffffefefffffff",
  "fdg18/ddffffddfffeffeffcffeg33/7g22/cfeeg20/dfdfdfffffffffeg13/eg13/dfffdfffdg11/eg15/",
  "dfdfdg121/7g35/7ff7g27/7f7ff7fffff77g36/dffffdffdfffffffcdefcg22/eg14/dddfffedffffeffe",
  "eg26/effcfddg10/ecefdg13/dfdfdg19/47dg10/5ffdfdfdfff67g17/7g16/7g35/dg49/dg15/dfffffff",
  "dfffffffffdfffffdg27/dffeffcffffffffeg10/dg15/efdg21/dfdfffdg19/dg12/effdg11/dffdffeg3",
  "8/dg20/ef7fffcffdg10/7dffdffdg12/effffdg23/effefffffffdg29/effeefffffefdcfffff5g10/dcf",
  "feg13/dfffff7g26/7g23/7ff7ff7g14/7g23/7ffffffff7g30/eg37/7ff7ffffffefffffef7fffeffffff",
  "ffeg11/eg13/7g12/dffffffffcfeefffffffffefeffffffff6efdg11/dg21/efcffffffff4eg10/dfffff",
  "5fffff7fffff7ffdg39/eg10/7eg11/eg10/eeefffeg17/efffff7g10/efeg30/7ffffffff7ff7g11/7g50",
  "/7g24/dffffceg22/dfdg30/effcffefffefffffccg22/dffffcg132/dg41/dffdffddfff7feg22/dcffff",
  "fffff7dffdg14/deg129/7ffffffdg13/7ffffffffd6e7g17/7ff75g16/5ffffff4g10/5eefff5df7fffff",
  "fffe5effffdffdfffffdfcdefcg32/dffcf7df7fff5efcf7fffefffefeff5ffcff5efffffffffdfefcg10/",
  "7ffe7eg123/"]

/-- Packed bitset 25 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask25 : Nat := sunMask% [
  "g145/e7g22/7g29/67g51/dfffdg26/5g17/7g10/dffffff5ffdfffffdg11/dfd5ffdg147/efffff5fffff",
  "6fffff7fffff6ffffddg11/dg22/dg17/dg17/ddg133/dg14/eg28/dfffffefffffefffeffffffffeffeff",
  "cdfcg13/ddffdg51/eg21/eg25/eg10/dfffffdg12/eg16/eefffffdffffeeg10/77ffffdcg10/ddfffffe",
  "fffefffefff7g59/eg83/eg160/7dg17/7fffff4g22/7g11/7g18/dg17/cg15/dfefcg19/dg17/dddfffef",
  "ffffefffeg26/ecfcfddg11/cefdg13/dfdfdff77g11/7g11/6ffff5ffdfdfdfffe76g16/77ffffddfdg43",
  "/dfffffffdg57/dfffffffdfffffffffdfdfffdg27/dfffffeffffffffeg10/deg14/efdg21/dfdfffdfff",
  "ffdg13/dg12/effdg11/dfffffeg15/7g22/dg14/eg11/cffdffcffffffffd7fdffdg12/7g35/7g11/7g41",
  "/7g169/eg53/efff7g10/eg11/e7g17/7g16/efffff7ffffff6g11/6ffff7eg29/7g10/66g11/6ffff7g48",
  "/7fffff6ffff7g18/eg40/7g12/6g130/dffdfdeffcfffdg22/dfffffdffdg17/efdg12/cdfeg29/dg128/",
  "dg12/dg23/5fffffffefdddfffff7g11/5g11/4fefffffffde4fefdg12/d6g159/d74ffff75g16/7g10/df",
  "5fffdf7ffff7dfffffffffdf4fffdg12/64g10/dffffffefcg27/effffdffcffdfffff7ffffffffeffffff",
  "ffdffcff56g10/defcg14/76g123/"]

/-- Packed bitset 26 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask26 : Nat := sunMask% [
  "g120/eg23/eff7g11/effff7g12/7g11/eg10/7eg50/dfffdg10/7g60/dg11/dg141/6g11/eeffff5effff",
  "f7ffff7fffff67ffffdffffff7ffffd7g11/7ffff7g41/dg177/dfffffefffffefffeg11/efffdfcg172/e",
  "ffeff6g10/77dg16/7ffffffffeffeffdfffdg55/efeeg82/eg18/eg136/dfffffcg17/77g29/7g28/dg17",
  "/cfffefffefffffffcfffcg10/7g11/6g14/dff7ffefffffeff6efdfffdg23/cg16/edfff7fffffffffdfd",
  "fdfff7g11/7g11/7fffffffdfdfdfffef7g17/7fffffdfdg43/dfdg39/dg31/dfffffffffdfdg73/efdg21",
  "/dg11/dfffffffdfffdg17/dg33/7g49/efffffdfffffffff7fdg15/7g24/eg10/7g11/7fffffffeg17/eg",
  "15/7g157/eg11/eg40/7g100/6fffffeg29/7g11/7g11/6g21/ef6g35/6g23/eg33/ef6g17/6fffffeg24/",
  "7g11/6g11/7fffff7g28/6fefffffffff7g17/7fffffffefffffffcfffcfffdg31/dg16/eg12/efffcfcg1",
  "1/dg16/edg123/6g17/cg23/5fffffffefffdg13/efff5g11/4fefffffffff5g17/6g123/efeg11/dg23/4",
  "6ffff5g12/7g14/df5fffff7effffdfffffffffef4g17/4eg18/cg27/eg12/7ffff6fefffffffff7g11/6g",
  "11/efcg15/6g123/"]

/-- Packed bitset 27 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask27 : Nat := sunMask% [
  "g134/eeg11/6g11/eg17/7ffffffffeffefffffeff7f7eg20/7ff7fffff7ffff6fffdfffdfffffffdg69/d",
  "g17/dfdfffdg135/7g24/7ffff7fffff66g11/7ffffd7g11/7ffff6eg29/7fffff7ffffdg137/efeg37/df",
  "ffffffffdg17/cfffdg15/dfffdg51/4g21/efcfffeg19/efffffffff7fffff7g13/6g30/eg11/7dg16/7f",
  "fefffdfeffefffffedg283/7g13/dg23/77g29/7ffffffff7g19/dg12/7ffffcfff5fffdfffffffcfefcg1",
  "0/7g11/eg14/5fd7ff6f7fffeff6efff7fdg21/5fcf5g13/6fdg13/dfdfdg21/5g13/dfdfdg23/7fffffdf",
  "ffffffff7g23/dg11/dg41/dfffffffdg11/dg11/dg15/dg17/7f7g11/cfdg15/7fffff5g13/cf5fdg17/c",
  "fdf5f7fdfffdg11/7fff5g13/5fdg55/dg23/5fffcg13/5f7fdfdg13/7fff5g31/7g19/cg13/6fffefffff",
  "efdfffffff7g15/dg13/7fff7g53/7g41/7g77/7ff7ffffffeg11/eg34/7g46/6g12/7g22/6g11/6g11/6f",
  "fffff7g16/7g11/eg23/7g23/eg11/effffffeg34/eg30/7g10/77ffffefffffffefffffff7g14/eeg25/7",
  "g13/7g15/cg49/dffffffeg16/cg15/dg145/dfffffcfeg15/7g11/eg11/dfff7f6fffffffefffefefffff",
  "ffff4fffffffff7f5g17/eg129/7g20/7g10/67g17/7ff7ffffffffeffffffff5ffeg14/5f6fff5ff7g10/",
  "efffffffdfffffffdfffcg27/efffffffff7ff7ffff6fcf7ff7ffff6fefffffcfff6fffffffffdfefcg10/",
  "7ffff6g123/"]

/-- Packed bitset 28 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask28 : Nat := sunMask% [
  "g134/7ff7eeefffee66ffeef6fffffffff77ff7f7fff7fff7fff7g11/7fff7f67efff77g10/7fff7g30/dd",
  "ffdg10/7fffff7ffffffffd5g10/ddg13/7ffdffffff7ffffffffdg11/dg14/dffdg132/7fe6ef7ff5efff",
  "e66ffff7ff7fe6ffffddefffff6f7ffd7f7fffffffff7f7ff7ff7ffffffffeg10/ceeg15/cdeg132/dg21/",
  "eeeffeefefffeeffffffffdfffffefffffeefeffffffffeeffeffcdfcg38/dfffffdeeg16/eeffffeg12/e",
  "fffdffffefeg23/efffffffffedeg17/eg15/df5fc7ffffffeefeffeefee7f77fdffddefffffffffddff7f",
  "fffffe6fef7f75fdg57/eeg10/eeg10/dg12/effdg41/efeg17/ceg136/7ffff77g16/66ffff76g22/6f6f",
  "ffffffff7fffffe6fffffffffe7feg16/eeg14/dcffcg10/7ffeff6eg19/ddf7ffe7ffffe6f6g27/4fecg1",
  "4/dffdg20/77g11/7g11/6efff5fedfdfdfffe76g15/effefff77g43/dfdfdfffffffffeffefffffeefffc",
  "fffdffeffffffdfdfffffeg17/effeefffdfffffffffcfcecg26/dffd7ffffffecfffffeffefeeffeffeff",
  "ffddfff7ffffe7dffff7g11/7ffffd7effffffcffdfffffffdffff7g16/d7g11/7fd7ff7g14/7g22/dg15/",
  "7g13/dffdfffffffff7ff7g14/7g47/7ff7g26/7ff7ffffffff7g44/7ffffffffefffffeffffeeffffefff",
  "fff7ffffffff7fffff7ff6ffffffff7ff7ffffe7fffffeg11/7ff7g14/eg19/e7feffffffffeffff6effff",
  "fcffffffffdfffffdf7g18/d7fffffffeg11/cfef7g13/dffdg14/eeffff6ffffff6ffffeefffff6ffff7e",
  "g35/7ffff77g10/76eg15/eg11/dg18/7fffef7feff76fefd5fffff5ffffdfffffffeg17/7feffdefeffff",
  "fffc76g148/dffdfdcffcffddfffffffffeeefeffeffefdffffffdffdg14/effffdfdfffeffffffcdfeg29",
  "/dg128/dg17/ef7eg13/df5ff7fdf6e7ddd7ffff7ffffefeffdf5ff7ffffffff4fefffffffdc4ee7g13/d6",
  "eg136/7fdg13/eefeeff74fffd75g11/d7ffffffffeefeffd75fffef7effffcfefffffffef4feg14/e4eff",
  "fffffffdffdffdefcffdfeg22/effffdf6c7fdf7fff7fffffffff7fffffffffefff56feffffffffdefcg15",
  "/6eg122/"]

/-- Packed bitset 29 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask29 : Nat := sunMask% [
  "g134/7fffefeffffe6g22/7g11/7g17/6g52/dfffdg26/5g10/ddg16/dffffff7ffffffffdg11/dg17/dg1",
  "34/e6fffff5ffffe6fffff7fffff6ffffddg11/dg29/eg10/eeg16/edg133/dg33/efffffffffdfffffeff",
  "fffeeg11/effefffdfcg38/dffffffeg23/eg16/dffffeg25/eg10/dg18/eg15/df7g10/eg11/77fdffddg",
  "10/ddfffffffffeeffffff7fdg57/eg11/eg11/dg59/eg273/dfffcg37/ddffffefffffeeg29/effcg17/d",
  "g20/77g11/7g11/6ffff7ffffdfdfffe76g22/77g43/dfdfdg71/dfffffffffdfdg28/dffdfffffffecfff",
  "ffeg11/efffffdffffffffefdg21/dffffffffdg32/dg15/7g17/7g22/dg32/dg27/7g47/7g41/7g169/ef",
  "feg20/cffffffffdfffffdg20/dffffffffeg11/cg20/dg14/efffff6ffffff6g11/6ffff7eg40/77g11/e",
  "g28/dg24/7fffff6ffff5g10/dg25/7ffffdefffffffffdg150/dffdfdeffcffddg28/dffdg14/effffdg1",
  "2/cdfeg29/dg128/dg36/5fffffffefdddfffff7ffffeffffff5g11/4fefffffffde4feg15/6g137/7fdg2",
  "0/74ffff75g29/5fffff7fffffcfefffffffff4feg14/e4g10/dffdfffefcffdg24/effffdffcffffffff7",
  "g23/76feffffffffdeg17/6g123/"]

/-- Packed bitset 30 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask30 : Nat := sunMask% [
  "g134/7g11/effffeg47/eg52/dfffdg25/d5g11/dg16/dffffff7g527/dffffffeg17/eg27/eg55/eg28/e",
  "fffffeffefffffdffddg10/ddfffffffffeeffffffffdg57/eg23/dg333/deffeg17/eg20/dffffe7fffff",
  "6g71/77g11/7g11/6ffff7ffffffdfffe76g15/eg51/dfdfdg23/efffdfffffffffdfffffffeg17/eg48/d",
  "ffdg14/efffffeffeffeffffddffffffffeg23/dfeg55/7g17/7g22/dg60/7g47/7g106/efffffeffffff7",
  "g17/7g73/effeffffffffefffffefffffdffffffffdfffffdg20/dg56/eeffff6ffffffeffffeffffff6ff",
  "ff7eg35/7g46/dg24/7feff7ffffd5g36/7feg164/dffdffeffcffddg10/effeffeffefdffffffdffdg14/",
  "effffdfdg207/df5fffffffefffdg17/5g41/6g137/7fdg14/effefff4ffff75g29/5g59/efeg27/efffff",
  "ffeffffffff7g54/6g123/"]

/-- Packed bitset 31 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask31 : Nat := sunMask% [
  "g134/7fffffffffefefffeg13/7g35/7g51/dg42/dg798/eg11/eg345/deffcg13/eg24/dffffefffffeeg",
  "50/dg21/7g11/7g11/6g11/dfffef6g67/dfdfdg45/eg66/dffdg14/effffeeffeffeg38/dg57/7g17/7g2",
  "2/dg60/7g47/7g95/eg10/eeffffeffffff7g17/7g17/7g35/eg19/eg11/eg47/dg41/dg14/efffffeffff",
  "ffeffffeefffff6fffffeg35/7g46/dg24/7g47/7g169/dffeffcffddfffffffffefefeg32/eg200/eg15/",
  "5g11/dg17/5g41/7g137/7g15/eeffffff4fffff5g11/dfffffffffeeffffdf5g52/dffffffefcffdg24/e",
  "g71/6g123/"]

/-- Packed bitset 32 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask32 : Nat := sunMask% [
  "g144/eff7fffff7g10/7g12/7g22/7eg50/ddg13/7fffff7g21/dg23/7g174/eeffff5efffff7ffff7ffff",
  "f6fffffdffffff7ffffdg12/7ffff7g40/ddg379/efffffffeffefffffffff77fdg14/dg10/eefeffff7fd",
  "g57/eeg11/eg89/eg141/7g18/7fffffeg22/ef7g46/eg15/dcffcg10/7g27/df7ffe7ffffe6f6g45/dffd",
  "g20/77g11/7g11/7ffff7ffffffdfffe77g67/dfdfdg115/dffffffffefffffeffeffffffffeg14/eg23/d",
  "g41/dg14/dg18/7g22/dg60/7g47/7g211/effeffffffffeffff7g15/dfffffdf7g18/dg38/dffdg14/eff",
  "fff6g18/6fffffeg35/7g34/eg11/dg24/7ffff76g10/5g30/7g166/dffdffcffcfffdg28/dffdg14/eg21",
  "6/5ffffdffefffdg10/effffff5g40/d7g161/4fffff5g11/d7ffffffffeffeffdf5g52/dfffffdffcg27/",
  "effffdf7dffdf7fff7g54/6g123/"]

/-- Packed bitset 33 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask33 : Nat := sunMask% [
  "g122/eg11/efeffffeffeff7ffefe6efffffefef7feg10/7fffff7ffeffeg10/66eg33/66g14/dg11/dff7",
  "dddff7fffff7g41/7g642/eg11/effffeffcff6efdf76efff77ffffffeg10/7ffeffeefeffeffdf7g285/e",
  "f6fffffffffefefffff6ffffffeg10/67ffeg13/e7g11/6ffff7g41/efffefffefffffffcfffcfffffffdf",
  "f7dfcff6dffff7g20/eff6ffeff6ffdfffdg40/7dfff7feg15/7fffffffffdf5fddffffdfef7feffffffff",
  "fdfffef7feg16/eeg37/efeffffffffddfdffdfffeffeffeeg13/efffeg13/eg59/ef6g17/6fffcfffffcf",
  "6fffff7ffdcffffdg14/7fffffffffdfffffff7g35/7ffdff6feg12/dfffeg10/66g23/7g11/6g10/6feg3",
  "3/7g24/efffffefdffdecfffdffdff5g18/eg10/7g41/5fffefeg17/efffffffffefeg11/7g11/efffff7f",
  "ffeg13/6g35/6fffffffeg10/eefffffffdffecddff6cffff7ddg15/7g59/6dfff6g26/dff67fdff67fdff",
  "6ffdffffffffeg23/6g38/dff7g17/dfffcg13/4fffcg13/dfffffeg17/6g35/4fffffeg11/dffdfffffff",
  "ff7fdffffffffd7edff6fefffffffffd7ffffe6g52/56ffffefefffffffefdfcfffdfffdfffdfcfcffffff",
  "fffcfcfeg195/6g17/cefffff7efff4fefff47efff5g11/c7fffff7fffffeffff5g41/77g122/efeffffff",
  "7ffffdg15/cfdfffff47ffff5g11/c7ffffffffeffeffdf5g41/46ffffeg18/eg10/eeg10/eg17/6efffff",
  "effff7ffffffeg34/6eg122/"]

/-- Packed bitset 34 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask34 : Nat := sunMask% [
  "g144/eff7fffff7g23/7fffff7g16/66g65/7ffdff7fffff7g41/7g662/eff6efdff7ffff77g17/7ffeffe",
  "ffeffeffdg289/7g17/7g17/77g29/7g46/eg30/7ffdfffdffff7g20/effeffefffffdfffdg41/dfff7feg",
  "15/7fffffffffdf5fdfffffffff7g11/dfffef7g18/eeg181/efffffdg41/dg49/6feg27/7g47/efeg33/7",
  "g24/eg22/7g18/eg10/7g41/7g127/eg22/eefffffdg22/7g60/dg39/6g41/6g41/7g35/6g23/eg17/6g35",
  "/6fffffeg24/7g11/7eg16/7ffffe6g52/7fffffffeg15/dfffffffffdfdg11/cg197/6g25/efff5fffff4",
  "fefff5g11/dg17/5g41/7g125/effffff7g20/dfffffff47ffff5g11/d7ffffffffeffeffdf5g47/eg41/e",
  "g17/6g53/6g123/"]

/-- Packed bitset 35 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask35 : Nat := sunMask% [
  "g134/efffffffffeg19/7g12/7fffff7g16/76g50/dg17/dg50/7g1040/eg26/6g62/dfffcg13/dfffdg25",
  "/eff6ffeff6g48/dg21/7fffffffffdf7fdfffffffef7feg15/7g18/eeg49/dfdffffffeffeffeeg13/eff",
  "feg13/eg83/efffffdg11/cg98/eg10/7g36/eg46/7g24/eg22/7g18/eg10/7g41/7g23/eg23/7g11/efff",
  "ff7g17/7g35/eg19/eg11/efdfffdg22/7g60/dg39/6fffffeg11/eg23/7g77/6fffcg37/7g175/cfffdff",
  "fffffffdfdfffffffffcfcfeg221/efff5fffff4fefff5g11/cffffff7fffffeffff5g41/7g132/7g20/df",
  "ffffff4fffff5g11/c7ffffffffeffeffdf5g89/eg18/eg17/eg34/6eg122/"]

/-- Packed bitset 36 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask36 : Nat := sunMask% [
  "g122/eg21/eg32/7fffff7g16/76g34/77g30/ddg51/7g1000/7g17/7ffffffeg10/7fffeg14/7g11/6g78",
  "/dg37/efffffdg44/7dfff7g17/7g11/7fddffffffef7feg15/7g18/eeg39/effffffffdfffffffffeffef",
  "feeg13/efffeg75/6g17/6fffeg13/7ffdcg19/7fffffffffdfffffff7g35/7fffff6g18/eg10/7g36/eg4",
  "6/7g24/eg16/dfffff7g18/eg52/7fffffeg41/7g11/efffff7g17/7g35/7g30/edfffffdfffffdg16/7g6",
  "0/dfff6g26/dffffffff6ffdg14/eg23/7g41/7g35/4fffcg13/dfffffeg17/7g41/eg26/dffffffffdfed",
  "ff7g11/d7ffffe6g58/efeg15/dfffffffdfffdfffffffffcfcfeg195/7g25/efff5fffff4fefff5g11/quadGeo6R05PosY_c7",
  "fffff7g10/5g41/77g124/eg35/4fffff5g11/c7ffffffffeffeffdf5g47/eg41/eg17/6efffffeg11/eg3",
  "4/7g123/"]

/-- Packed bitset 37 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask37 : Nat := sunMask% [
  "g141/effeff7fffff7ffffffffeg14/7g22/66g34/66g29/7fffff7g47/7g1000/7g17/7g17/77g29/7g46",
  "/efffeg26/7fffff7fffff7g23/effefffffdfffdg40/7dfff7feg15/7g11/7fddffffdfef7feg15/7g18/",
  "eeg48/dg108/ef7g17/6fffefffffff7fffff7fffcg19/7fffffffffdfffffff7g35/7fffff6feg16/eg10",
  "/77g23/7g11/6g10/efeg33/7g24/efffffeffffdfdfffdfffff7g18/eg52/7fffeg43/7g17/7fffeg13/7",
  "g35/7fffffffeg22/effffffdg22/7g59/edfff6g30/7ffff67g82/7g21/eg13/4fffcg19/eg17/6g35/4f",
  "ffffeg24/7g12/efff6feg10/7ffffe6g52/76ffffffeg27/dfffffffffcfcfeg213/eg11/5fffff4fffff",
  "5g11/eg17/dg41/7g287/eg17/6g53/6g123/"]

/-- Packed bitset 38 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask38 : Nat := sunMask% [
  "g120/6fff7ffffag13/baff23f7fffffffbaffffaffbffff7ffff3ffffffffeffeefeff66f3f226fbffbfb",
  "ffffffef7fef6ffe6fffffffff223bffffbg16/bff9ff39f1ffffffff7g14/bff3g23/71fbg15/dd9ffb5d",
  "g14/7f7f7g31/5ffffffffdffff7fdfdffdffffff7fffff5f5f7dffffffdg11/5f5fffdf5ffdffffffff5f",
  "7fff2fffffc2g10/2efffff3ffff3fffff62ffffbffffff7ffff9g12/3ffff66g11/ag16/5eg10/d7g122/",
  "ef3f7bg14/2effcffffbg14/afffffffffdff7f9efce4fefff6fffffffff2f0fdf8efbg12/df5f5dffffff",
  "ff46g143/affcff65f5fffdffff7dg11/cffff7ffeffecfeffaef4ff64fdg17/4fff4g259/3f7ffb3ffff9",
  "ffffffff6ffbbffbg10/77fffffffbg21/3fbfffffdfff7ffbfdg11/cffdbfcbf9ffffffffcfff6fffeg19",
  "/dff7df5fffdfff66g14/5ff7ff6f6fdf6fffef5f77dfffffffdg13/6fcf4f6fefffffffff66dfff3f2fef",
  "fag10/3affffffff7f7fffff5b9fffbfffffffcd5f9bfd6f5f6g15/3a6fcf9bffffffff6fff6g19/7fbffb",
  "ffdff9g15/b3g23/7f5ffbfb7fdf5ffffbfb5fdfddffffffff9bfbg14/9bf9g10/5f6f7ffbfffffbffffff",
  "ff2affcfff3b5f5f7fff4ffffffff9ffff4fffffff7f5f5ffffb7b4fcf5f5f6e5fff9ffbffffff5f5fdd4f",
  "4a6dffffffff1a9bffffffaff2f9ffffffff6afbffffff1f7ff9g18/9ff3fb6fff6ffff2fbffffff1fef0f",
  "8ffafbffffff5f7ffd0ffbf9ffffffff7f3bfffffffff6g11/effcff6ffff7f5g17/cdfffffffff6ff6ff7",
  "6fff766f5f7g24/e7dffffffff77ff6fffff3g47/7g11/6fff6f7fff6fffff2feg11/7g21/7fbfff2bg17/",
  "bdff65fffff9bg17/d3ff3ff7fffcffff3fbdff64dffffff9ffag12/dd9ffaf9fffffffff65fffeg17/ag1",
  "1/3ff9ff23fffffffdfff7ffffbff9fff7fffffbfbff67g10/aag10/6ffdff2afdg12/6f6fff2feafbffff",
  "ffffefffeffeg10/3bg14/3ffbfbefeeg14/7f6effafeafbffffff6f6fff2f3ag10/6eff6f6f7g22/77f7f",
  "ff7fff76efffefffffffef7ff7fffff6ffffffffeffeefffffffefeeg10/6fff6fffefffffffff66ffffbf",
  "afefcbfdffffffffaaffdffbdfdf9fbfffbfffffefffffffddfffbffffdfdffffag10/bfdfcfceg12/cdcf",
  "afcdg134/efffffcffdffffffffefffffff7f7f5f7dff4fffffeffdffff7fffdfff7f7fffffffef7feg11/",
  "cfffffffff7f5f7d7f6f6fffffffff7g123/efefff7ff7g20/dfdfffff46g17/7ff7fd7ffeffeff5f57ff5",
  "ff6ffdfdeffffffff4f4fff5fceg10/46ff7fffffffeg21/dfffdfffffffffefffffffff7fffffff6fcfff",
  "ffffff6fef5fefdfffefffffffffdfefcfff6fefffffffff6g123/"]

/-- Packed bitset 39 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask39 : Nat := sunMask% [
  "g297/7g42/dg141/6g29/7fffff66g11/7g17/7ffff6eg11/eg17/eg178/eg14/dg22/cg23/ddg159/eg11",
  "/7dg16/7ffffffdffffefffffedg23/dg297/77g29/7fffffffdg46/eg29/dfff66g17/7ffff6fffffffef",
  "ff7fdg21/7fcfffffeg51/5g13/ddfffffdg20/7fffffdg41/dffdg50/dg11/dffdffffffffdg35/7g29/5",
  "fffff4g13/cg21/cfdfff6fdfffdg11/5fdfffffeg24/dg23/dg44/efcg15/7ffdfffffdg44/7fdg17/cdg",
  "22/eg30/dg88/efffffeg64/eg29/7ffffffeffff7g17/eg17/eg49/dff6ffffffffdfff7fffffffdfff7g",
  "10/6g11/eg11/6ffffffefdg14/7g35/7g23/eg17/eeg16/6ffffffeg16/eg35/77ffffefffffffeffff7f",
  "ffff7g11/eeg10/eg18/eg24/dg41/dg15/eg17/eg13/dfffffdg134/efffffdffdg20/5ffdff6fffffeff",
  "dg14/7fffffffefffeg11/cg11/5ffdg292/dfffffffffeg17/6fcfffffffff6fefffffdfffeg11/efcg13",
  "9/"]

/-- Packed bitset 40 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask40 : Nat := sunMask% [
  "g144/eff7g11/effffeg12/7ffffffffeffeg10/6eg34/6eg29/7ffdg69/dg141/6fffffdg11/6efffff7f",
  "fff7fffff66g11/7ffffdg12/7ffff7g41/dg384/effeff6ffdffffffff7g17/7ffeffeefeffeefdg23/cf",
  "ffeg261/7g17/6g17/77g29/7g16/dg11/cg17/cfffefffeg22/7ffdfffdffff6g17/7ffefffffefffefdf",
  "ffdg23/cg16/edfff7feg15/7g19/dg11/efffdfffef7feg15/7fefffdfffffffffefffeg105/dg33/ef7g",
  "17/6effefffffdf7fffff7g13/eg19/dfffdfff7eg14/df7fdg15/7edg33/7g47/efeg33/7g24/eg12/dg1",
  "7/eg10/effffffeg45/7fffeg146/eg29/7g11/7g70/eg17/67g11/7g22/7g23/6g23/7g21/eg13/7g23/e",
  "g17/efffffefffffffffef6g17/6fffffeg24/7g11/7ffffeg12/7fffff6g22/eg11/6g17/7fffffffefff",
  "dg11/eeffffffffdfdg11/efffffffdg16/eg16/cg13/dg141/efffffdg11/eg11/5fffff6g17/dg13/eg1",
  "5/cg11/5g17/7g123/efeg27/dfdfffff46g17/7ffffffffeffeffdf5ffffffeffffdfffffffffef4g17/4",
  "eg46/eg17/6fefffffffff7g11/eg11/efcg15/6g123/"]

/-- Packed bitset 41 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask41 : Nat := sunMask% [
  "g264/dff7dfdg50/7g18/ddg380/7g17/6g23/eg12/7ffffefffffffefffffffff7feg181/eg35/efffefe",
  "fffeg25/efffeg261/7g17/7g17/77g29/7g74/dff7dfdfffdffff6g20/efffffefffefdfffdg23/cg16/7",
  "dfff7feg15/7g11/7fffffffdg19/ef7feg15/7eeg13/efffeg30/dg110/7g17/6fffcfffffdf7fffff7ff",
  "ffffffdg14/7fffffffffcfffdfff7g15/df7fddg14/7fdg22/eg35/7g11/6g10/efeg33/7g12/7g11/eff",
  "fff6ffffffdg28/6ffffffeffffeefff7g35/77g68/eg57/eg19/dffedfffffdg22/7g60/dfffeg17/eg14",
  "/dff67fffffffdg26/eg23/6g23/7g21/eg13/7g21/efeg17/6g15/ef6g17/7fffff6g36/7efffeg12/7ff",
  "fff6g52/77ffffffefffdg12/effffffdfdfdg11/eg24/eg30/ddg146/dffdffffffffeg11/5ffdff4ffff",
  "feg17/7fffffffefffeg23/dg17/7g287/eg17/6feg11/eg21/efcg15/7g123/"]

/-- Packed bitset 42 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask42 : Nat := sunMask% [
  "g244/bg23/9g28/7g42/ddg56/7ffffffffdg29/dg20/5g17/5fffff2ffffffeg22/3fffff66ffffbg30/6",
  "g11/eg17/eg10/d7g124/bffbg38/eg17/ceg16/ag521/7g35/77g64/eg43/dfffffdfff66g35/7dg21/6f",
  "dfffeg11/77dg39/7fbg39/3fffffbg38/bfffffbg59/bg17/bg32/7g25/bfff5fffff4g23/5fdg11/dfff",
  "6fffffbg11/5fdfffeg11/5fdg10/ef9g59/bffffffffefbffffefbg17/bg10/bbfffffffffeg17/efffff",
  "fdg40/6ffff7g35/77g84/bg41/bbg21/effffffbbg21/7g29/eg17/efbg14/eg29/bff9ff2ffffffffdg1",
  "5/7fffffffbffe7g10/ag11/6ffffffeg16/7fffffeefbg15/eg10/3g23/eeg16/eeg16/6fffffbeg10/7f",
  "ffff6g35/77ffffeg12/7fffff7g11/eg11/eg28/77g13/dg89/dg146/cg23/5fffff4fffffeg17/7g11/e",
  "g11/eg11/5g305/eg17/6fdfffffffffeg23/efdfffeg11/7g123/"]

/-- Packed bitset 43 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask43 : Nat := sunMask% [
  "d9bfff400cff432cffffffffe32eff401fff402cff41acff404dff51fdff508dff40fcffc98cff480cff40",
  "2dffe4ccff544cff440cffc1fcffe22eff57ff55f014f0f44444ffffffe89406400f5f40041f54f4f4f0f5",
  "0cf9f511ffffffc0f400cff401580c0f5995f9e226fa54f44f4444f440f40fc44c465f3ffff00df04085ff",
  "ffffffc005f2fffffff00dff40f5f04045f451f5f14807f04ff5f06327f2400fff600ff0e227f25445ffc0",
  "07f040f5f0ffffff513f11fffffff13d11ffffffff1df3600f91600c1f4facf1444f455ffd11ffffff44fd",
  "81410c11f00c0f444df5ff8f89544c6f400f01c8fe89f00c03513f395106f8d11428fffffff1052f512f38",
  "f3263f51b6f853452cd1f5395105f851f5395104f8590cff7327fad5446c55446c5f14a877f66ed1042aff",
  "ffff73b7f37b3733g12/777f7773373ffbb7f3737737fbffbbf33f3373f73ff33773733f3ff37ff3f33f3f",
  "777777737733fbffbbf33737d9bfdbc98cf8c98c88ffffffc99cfaefbfbfc9fc9febbefbffffffd9fdb9c9",
  "8d89dbfdd9c98c88c98c8fddcdfcf98c8cfddcfccdccccffffffc98ccf513f715f04f0e23662fffffff006",
  "42ffffff40055f40f4f854454fffffffc88df848fc5f6f2f62ffffff4085f0c44464ffffff44544444ff60",
  "cf0442ffffffd555f5444455ffffffc44c56444f5444455f44f4f4ffffff55f55544c555ccfcde45c45544",
  "4c5f5f55f5d7d555766676ffffff44f4d5c446f65f7f1141e4f1ccec89g12/c06ff1c8ec9f40e4f1406505",
  "51f511f86f2140f50141640140fc0f4065f1c464215464556266f340f401c46447g120/733f33ffffffd11",
  "511ffffffd11513ffffff5f151ffbfffb555517ffffffd9fd9951f511d9fd9d515d1ffffffff1151155575",
  "5511511d9fd99f1151b59ff11ffffff400402ffffffc0168a51ff11400cff51fff1404f0651f53140fff04",
  "0f40951351940fc0f4005f0c84408545644404f00c0f420e44446f9bf9d511ff5d11d15ffffffd31d17fff",
  "fffd11d3f51bff5f17d9551fd15531d3557fd55ffffff519d1fd99dfdffffff5f5d55511f1551fd15df1d1",
  "751bff15197f151b7f3ffffffd397f3ffffff7bbfff53f7f573fff759f7f95f97f5f1f7f9519ff5519fff5",
  "f97f3df97f955d7f555d7f571f7f1ffffff513fffd04fff700f0ffffffff00f0f504f1f504f5ff2afff584",
  "f0f5fff1ffffffff0ff0f5f8f1f50ff4f519fffd00f0f555f5f504f0f50ff4ff44f4fffffff5ff5f078f50",
  "0ffffffdf050650ff10f0051f50e5f0f0450c51f513fffffff2f520d98d885f0d0fd88df8d00588555d55d",
  "405f050ff00d2052af1bf11f626f24f2410ffffffc0f402422f10c4af1f40a4f0407584g12/41f400c1240",
  "0402e0ff135f1c024015464644026f044f400c024025d7f7f490ff0580500ffffffcf4ff6480ff4c88dff4",
  "8a5f048470459f7114c45f048ff104f05005ffd3f484ff0c805007e6f66ca05f048fd20c8050f7fff3372f",
  "6fa72f622fffffffff622f2ff32fffffff6f6f6f2ffa67ff733f2f72272f62a73f62372fe2f72f7f2fefee",
  "ef6f6767ff63272f6affaf622f57f55ff26f2f0f45ffffffff11753f08f50f00f5ff0a5f0f44544fffd71f",
  "91551ffffffff0440fffffff005f2f04f40f44744f006f0f4f440f00546f33f377227f2722622g18/6f26f",
  "f73b7f366672efbffbbefafaaf2f623632faf622e2fffffffe62622766676e2262262f622ffffff7fbf736",
  "f2ef2ff3773ffffffef26e26fff726f36ffffa6f2efefee7ff7737f3773effeeaefaeeaffffff6ff7f6ef2",
  "eeaffffff6f26e26ff662ef266e513f3fc88efd420607ffffffcf060740ff15511f1f51f7f54f6705f1f71",
  "548070560f6156ff627400e1f4007f5f88e8fffffff40061540f6f5e00f07593f194004ff608404ffffffd",
  "11517400fb46af63fffffff6ff50451f511ffffff42f400ffffffc88c8f4005f0e5444455444c40840fc8f",
  "400c0f402ffffff7805f07a0400fffffffc4446780f10f8049f7ce4f4786514f9f511786508f8f4407fa40",
  "07c5c4ffffffff80c007c4444g13/88442g120/ddbfd94424f0452461ffffffcc2642442f505424ff44a4f",
  "044654477f77344f540cefcc8ffffff44ac5f4425f0c62f405464444c64f645f441e5a44ff53f1fff05ffc",
  "d8d8g13/4f0f1fcd8d9f47a5ffcddd8f55f51f4d050f45f54f45070f650f0f650fffc5f52f55454fcf8d8f",
  "45f50fc5050f517f194544fcf1440affffffe5454e515f5fe3663f45e4fc41c70c51f51941454841f428ff",
  "ffff414c0f4145ffd9440855544c41540841f408c1441a"]

/-- Packed bitset 44 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask44 : Nat := sunMask% [
  "d9bfff400cff400cffffffffe22eff400fff400cff40acff404dff51fdff400dff40fcffc98cff400cff40",
  "0dffc44cff544cff400cff40fcffe22eff557f55f004f0f44444ffffffc00402400f1f40041f44e4f4f0f5",
  "04f1f511ffffff40f4004ff400400c0f5115f1e226f254f44f4444f440f40fc444465f3ffff005f04005ff",
  "ffffffc005f2fffffff005ff40f5f04045f451f5f14005f04ff5f06327f2400fff400ff0e227f25445ff40",
  "05f040f5f0ffffff513f11fffffff11d11ffffffff0cf3400f11400c1f4facf1444d455ffd11ffffff40fc",
  "01410c01f00c0f444df5ff8f89544c4f400f01c8fc89f00c03513f395104f8510428ffffffd1042f510f38",
  "73263f51a4f851452c51f5395105f851f5395104f8510cff7327fad5446c55446c5f042877f66ed1042aff",
  "ffff7337f3733733g12/777f7773373f73b7f3737737fbffbb73373373f73f733733733f3f733ff3f3373f",
  "777777733733fbffbbf33733d9bf99c98cf8c98c88ffffffc98cfaebafbfc9fc9febaefaffffffd9fd99c9",
  "8d88d9fd99c98c88c98c8fcdcdfcf98c88ddccfccdccccffffffc98c8f513f514f04f0622662fffffff004",
  "42ffffff40045f40f4f040454fffffffc88df840f44f6f2f62ffffff4005f0c44444ffffff44444440ff40",
  "cf0442ffffff5555f5444454ffffffc44456444f5444445f44e4f4ffffff55f555444554ccfcdc45445444",
  "4c5f5f55f5d55555766676ffffff44f454c444f65f7f114064f1c8ec89g12/406ff1c8ec9f40e4f1406505",
  "51f511f06f0140f40141640140fc0f4065f1c064015464456266f340f401c46447g120/733f33ffffff511",
  "511ffffffd11513ffffff5f151ffbbffb515515ffffffd9fd9951f511d9fd99511d1fffffffd1151155555",
  "5511511d9fd99d1151351ff11ffffff400400ffffffc0040251ff114004ff51bff140450451f51140fff04",
  "0f40051151140fc0f4005f0c00400544444400f0040f400c44446d9bf9d511df5511d15ffffffd11d17fff",
  "fff511d1f51bff5f15d1551fd15511d1555fd55ffffff511d1fd99dfdffffff5f5d55511d1551fd15df1d1",
  "751bff15197f15197f1ffffffd197f3ffffff73b7ff51b7f173fff751f7f15f97f1f1f7f15197f1519fff5",
  "f97f1df97f155d7f555d7f551f7f1ffffff513fff500fff500f0fffffffd00f0f500f1f500f1ff0afff504",
  "f0f5fff1ffffffff0ff0f5f0f0f50ff0f511fffd00f0f555f5f500f0f50ff0fd44f4fffffff5ff5f050f50",
  "0ffffffdf050250ff10f0051f50a5f0f0450451f511fffffff0f500d98d885f0d0fd88df8d005005555555",
  "005f050ff00d00502f13f11f226f24f2400ffffffc0f402402f10402f1f40a4f0406504g12/40f40041240",
  "0402c0ff135f1c024005464444024f040f400c024025d7f5f480ff0480500ffffffcf0ff2480ff0c88dff4",
  "8a5f048450459f5114805f048ff004f05004ffd0f480ff0c805007e6f664805f048f500c8050f7fff3372f",
  "6f272f622fffffffff62272ff32ffffff76f6f672f7267ff73372f72272f62273f62272fe2f72f7f2fefee",
  "e76f6667ff62272f62ff2f622f57f55ff26f2f0f44ffffffff11553f00f50f00f5ff0a4f0f04544fff551f",
  "11551ffffffff0440fffffff005f0f00f40f44444f004f0f0f440f00442733f336226f2622622g18/6f26f",
  "f73b7f3626726fbffbbefafaaf2f62263262f622e2fffffffe2262276666662262262f622ffffff7f3f736",
  "f26f27f3773ffffffef26626fff726f26ffffa6f2efefee7ff7737f3773effeeaefaeeaffffff6ff7f6ef2",
  "662ffffff6f26626ff662ef2662513f1fc88efd400605ffffffcf060740ff1551171f51b7f54f4705f1f71",
  "540070540f6056ff627400e0f4007f5f88e8fffffff40060540f6f5c00f07513f114004ff400400ffffffd",
  "11513400f1062f63fffffff4ff50451f511ffffff40f400ffffffc88c8f4005f0c4444454444440040f40f",
  "400c0f402ffffff7804f0780400fffffffc4446780f1078041f7ce4f478450479f51178050078f4007f040",
  "07c4c4ffffffff804007c4444g13/80402g120/ddbfd94424f0442440ffffffc42442442f504424ff44a4f",
  "044654477f77344f540ccfcc8ffffff442c4f4425f0c42f405464444464f444f440c4244ff53f1fff05ffc",
  "d8d8g13/4f0f1fcd8d9f45a5ffcdcd8f55f51f45050f45f54f45050f450f0f450fffc5f50f55454fcd8d8f",
  "45f50fc5050f517f194544fcf14408ffffffc5444e515f1f63663f45e4fc41450c51f51941450841f408ff",
  "ffff414c0f4145ffc1440855444c41440841f408c1440a"]

/-- Packed bitset 45 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask45 : Nat := sunMask% [
  "ffbg23/ag23/cg11/9g11/9ffffffdffffefffffddg17/dg12/dg46/5fffffdbg11/1bfff67bfffd7fffbf",
  "fbffb6fafff45g10/63fffffffffbfffffdffeg17/eg20/cg11/bffffffff6g20/bff6ffcg14/7g63/dddg",
  "10/cdfffefffffdefffeffdffffffffdceg28/eg18/eg22/7fffff5g12/7ffff6fffffcfffff7fffff47ff",
  "ff66g10/66g72/bffff3fffb7fbffff7ffffff3ffbf3ffff777g10/bbg10/dfffdcg47/dfdffffddffffdd",
  "fffeefffffefffeffcfffeeeffdcfeg44/aff3g20/cg11/9ff9ffffdg15/a7f2fff674g16/70g35/6g27/5",
  "d5ffdfffffffdefff75dfffffffff7ffffddddffef76g11/5g11/1fffcfdg38/effffff7bbg11/9g22/21f",
  "fe4f5fffffffff405g218/ddg17/dg139/dg14/bfb7g27/d9dg10/55g10/7fffbg11/df7dfffffffffd15g",
  "14/dg62/bg20/9fffffd7f7fffffffff7f3ffffffffbfffffcg17/efffffff3g15/cfffffff9g15/9f1fff",
  "ff7fffbfffff9f1fffff7g11/5g16/dfdg14/bfb7g21/7g18/33ffbfbbfffd3fffbff9fff5b9fffd7g21/b",
  "ff1fffefeg17/2fffffbg15/5g29/effffbff1ffb4f3fffff6fffffffff4f0g10/7ffffffdg14/eff6g20/",
  "e7fffff7d1fffff9ffffffffb748ffff7ffffff0ffb540ffff66fffffffffdeg11/37fffefeg22/3g22/7g",
  "12/aeffff3fffff3g28/7bg11/5ffffeg16/bg24/5g10/9fdfffffffffbf4fffffffffb7ffffdfcfffdf4g",
  "10/c4fffffffffbff7g44/eg14/bffffffffbg17/b6f2fffefefffffffff6f6g10/73g20/efe2fffffbg28",
  "/7fffffeag17/7fffffag51/eg22/e7fffff7f5ff9ffdfffff7fffffffffeg10/9eg17/6f5g14/ddg41/5g",
  "18/54g10/efffeffcfff666ffd44g10/cfcg14/cffeg22/3g15/e7fffff7b3ffff3bffff73g20/de3fffc6",
  "77g260/bfffffcg41/dffffff7g16/97g17/7ffffc7g11/7g16/eg41/eg30/effffe7fffff7g26/"]

/-- Packed bitset 46 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask46 : Nat := sunMask% [
  "g26/ag35/bg23/effffffdg17/dg65/dg17/eg10/bfffffbeg37/eg50/bffffffffeg23/6ffeg14/7g81/e",
  "ffffffefffeg42/eg18/eg28/dg12/7g10/eg12/7fffff7g11/6g89/7ffffff7ffbf3g17/bg16/dg54/ddf",
  "fffddfffeefffffefffeffcg11/eg44/ag38/dffffdg15/aff2ffff74g16/70g65/7g11/effff7g16/dfdf",
  "fef76g11/5g11/7fffcfdg46/bg12/9g22/21g15/d05g219/dg17/dg139/dg14/bfbg41/55g14/bg13/7g1",
  "1/15g98/bg53/eg49/9g35/dg16/dfdg16/bg41/33g10/7fffbff9ffffb9ffff7g28/eg79/9fffcfbg15/d",
  "g34/eg62/2ffbdfafffff6g27/efeg22/7g35/afffff3g52/eg52/bg13/4fffffffffbg13/5g10/dcg12/7",
  "g59/bg47/7g32/eg44/eg17/7g57/eg31/7g11/7fffffffffeg31/dg95/dffff77ffff5g10/dg16/eg61/7",
  "g22/ebfffef7g357/eg141/"]

/-- Packed bitset 47 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask47 : Nat := sunMask% [
  "ffbg23/ag23/eg23/bg11/eg24/dg59/dfffffdg17/efffffdg10/beg17/eg10/bffffffffeg59/6g23/6f",
  "feg14/7g135/eg18/eg28/dg12/7ffffefffffcg12/7fffff7g10/e7g77/3fffbfffffff7ffffff7ffbf3f",
  "ffff77g10/bg64/dffffffddffffddfffeefffffefffeffcg56/aff7g20/eg14/dffffdg15/aff2ffff76g",
  "16/70g35/6g29/7g11/effff7dg20/ef76g11/5g11/1fffcfdg59/9g22/23ffeff5g10/17g237/dg139/dg",
  "14/bfb7g41/5g14/bg13/7g11/55g98/bg35/eg17/efffffff3g15/eg25/1fffff7g11/3fffff7g11/5g16",
  "/dfdg14/bff7g40/33ffbffbfffd3fffbff9fffffbffff7g21/bff9fffeg19/ag51/effffbff9ffbefbfff",
  "ffefffffffffcg19/dg17/6g35/dg11/cg11/4fffff7fffff6fffffffffdg12/bg29/3g35/aeffff3fffff",
  "3g46/eg16/bg24/dg22/bf4fffffffffbg13/5g10/cdfffffffffbff7g44/eg23/bg26/eg11/6g32/efeeg",
  "34/7fffffeeg17/7g57/eg22/effffffff7g11/7g20/beg17/efdg76/55g17/dffff77ffff5g10/dg16/eg",
  "25/7g24/3g10/73g22/bfffef77g260/bfffffeg65/bg23/eg141/"]

/-- Packed bitset 48 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask48 : Nat := sunMask% [
  "ffbg47/dg11/9g11/9g11/eg24/dg59/5fffffdg17/6fffffdg11/eg17/7g257/eg41/7fffff5g12/7ffff",
  "6fffffdg11/effffff7g10/67g72/bffff3fffb7ffffff7fffffffffbf3fffff7g11/bbg63/dfdfffffdff",
  "ffddg14/effdfffeg76/dg11/9ff9g20/affbg23/9g63/5ffffdfffffffdffff75dg22/7g12/dg15/cfdg4",
  "5/7fbg11/9g22/bbfffffdg10/9g238/dg139/dg16/bg30/dg10/5dg10/7fffbg11/df7g10/d5dg14/dg62",
  "/bg20/bg18/7fbffffffffbfffffcg25/7g15/dg23/9f1fffff7fffbfffffbf3fffff7g11/5g16/dfdg58/",
  "3bffbfbffffd7fffbff9ffffbbffff7g28/eg41/dg34/bff9ffbefbg15/cf9g10/7ffffffdg39/7fffff7f",
  "dfffffdfffffffff75fffff7ffffffdg10/7g10/dg12/3g29/7g22/7g18/3g34/7bg11/7ffffeg41/5g10/",
  "9g11/bf7fffffffffb7g10/df7g10/cg10/bg62/bffffffffbg17/bffbg15/6g12/7g59/7g82/eg23/7fff",
  "ff7fdfffffdg27/eg19/dg134/cg61/7g23/bfffdf7g261/bg71/b7g22/eg12/7g128/"]

/-- Packed bitset 49 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask49 : Nat := sunMask% [
  "g62/bg11/bg11/eg24/dg65/dg17/eg10/bfffffbffffffcg82/bffffffff7g26/eg96/eg23/eg29/eg47/",
  "dg12/7ffffefffffeg17/eg11/e7g81/bfffffff7ffffff7ffbf3g17/bbg76/ddg14/effdg56/ag43/dg15",
  "/aff3ffff7dg16/71g63/df7g16/5g17/ddfffff7g11/5g15/cfdg59/9g22/35g15/c95g237/dg154/bfbg",
  "41/55g14/bg25/d5g98/bg35/eg17/efffffff7g39/bf1fffff7fffffffffbf1g17/5g16/dfdg58/33ffbf",
  "bfffff7fffbff9ffffbbfffdg25/3fffeg79/1fffff3fffff7fffffffffcf1g95/7g11/7g22/7ffffeg24/",
  "7g41/7g52/eg66/7fffffffffbg24/cg82/bg17/bffbfffeg11/ef7g10/77g20/eg37/7g24/7g57/eg31/7",
  "g11/7g39/efdg76/77g22/77fffdg11/cfdg14/eg55/3fffff7g23/bg363/eg102/effffeg33/"]

/-- Packed bitset 50 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask50 : Nat := sunMask% [
  "dfbfff77beffdfeefffffffffbaeff7bbfff7faeffffffff51dfff55fffff5cfff51fefff98eff5dfeff51",
  "affff7g17/5feffffag16/cfefdffffffeabeff7bbfffff96fffffffff0f7fdf9f7f9ffffffc5fefdfff6f",
  "b58feffdddff9f2b6fb7cg11/0f6ffc4dfff5ffffff0ffffccg10/eag29/3ffffefffff6ffffffbffffd0f",
  "fff78ffffe2fffffcg142/59bfff73aefffddefdfffffffbaf6ffbffffffe67fffffff7ff77ff1f77b57c7",
  "fd51f779fd86f95dffff73f7fbf7f66f5dff6ffffffff7f6ffd18f7bffffff73bffbg18/7fff7g20/bffbb",
  "ffffff7bf73ffbbf7b7fff7ff3fffff3bf3f7fff7ffffffffbfffbffff7fddbfdbffffffefcecdffffffef",
  "bffbffbfbfdffeg14/dfffb9fdffcddfffd9fd8e89fdff8fddcffdffbeag19/ed8fcg27/affbg18/74cfff",
  "ffffffeccffd69ffffffafffffffff72affbe6g17/4fff9ef8ffbfffffff5dffdeffeffffffffeffe7f7ff",
  "fff4fd75g14/5f75dcddfddcdfedfffd65dg13/7f77f7fff7ffffffff7fffdg11/bcffef9cfefcdg18/dff",
  "f9fffffff50ef1d7bf77bfcef6f41f7f9ffffff5ffe8f51f7f9e6ff2b7eef7ffffffff0fffbd4ef4g121/7",
  "bbffbg30/5f97ffffffff77f7ffffffffddfffd77f7fbfbffff51g11/3b7fbdddffdfffffff9fff9f79ffb",
  "5dffdfffffffddffdg13/7fffffdg17/55f7ff55ffffd7f7dffdf7dfd7ffdg10/7ff5fdfdg14/ddfdfffff",
  "ff519ffddddfddfffffffbbf3fffffffdfdf3ffffffff1ffddddff9dffffff5ffffdffffff51ff1fd99ffd",
  "ffffff5fdf5dfffffff5fffdff9f5f5fbffb539ff9ddg11/bbg21/73ffff5df7f9dfd7fdf1f7f9f99ffd5d",
  "ffffdf9ffbffbfff5ddffdfffffffff7ffffffff7bbfffd8cffffccfcffffffffaefff7fff7f5fcfffffff",
  "ff5fcf1f5fff5ffffffff9ff9fff8f1f5fff5ff99fffffbf2fffff7g14/eef6fffffff5ffff9fdffcdg12/",
  "7fff3bffag15/d9ff9ffffffffbff29fbaf895fff0fd8fff9faffab5dff5dg12/daaf2bf9ff1ff6befffff",
  "efdffffffeaff2fffbfffcfbg13/9dg12/71ff9df9fe0d50fe8ff1bffde6be2ffeff6ffffffff4feffd3ff",
  "1f5fff7f49fffdffffcdffffffeffffffbffffeg11/d8f71d59f71dccfffdfffffffff70d5fff3f58fffde",
  "af72f7eff6ffffffff8ffffc8ff1fffff3ffffffffeffeg14/bff3bg16/bf7ff73ffef76ffbfefbfbff2b7",
  "afe2f7af7fbg10/7ffffffffaf6fffaff2ffdff5fffeefbfcfefffffffffbbf7ffbbf7bff8f5g10/75dfff",
  "ff9fdd7g10/8f4dfffffff087fffaffebfccf5dfffffff4fef9f2ff4ffbbfff76affbfeeeg20/6fa6fffff",
  "fff76e7fffbfffbffeg10/bafff76feffffffffefbffbfeg11/2f7fbg12/6feeg14/efeeef7fff7f6ff7g1",
  "0/efff7ff77ffff77feffeeffffeefffffff7ff7fffffeeg16/effffefff79bffff88ffdceceffffffffef",
  "beff7fffff5f9fffffffffdfe7fdf1f7fd4cc7fdf9f6fdfff6ff72g11/abeg15/8fefde28g130/88ff9fec",
  "fddg12/7bbf3bff8f9fffffff78ff1ff9ff1f7ceffdf9ff4dfffffffcff4ffffffffabfab7fcf4dg13/88g",
  "124/dffff55fffffdg10/eeeeffffffff5fe7g14/77f7ff55f7ffdffeffffffff55feff54f7ffe7ffff5ce",
  "g10/5ffffe5effffdbf9fffafffcdefcg13/7fbfbg13/ddff9f55f79ffdefcf4df7cffda7aff5ff8f75aff",
  "fe7ffffdfefcffffffff7f7ffd5ffdg121/"]

/-- Packed bitset 51 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask51 : Nat := sunMask% [
  "ffffff7ffeg16/eeff7fffffffeeffffffffdfffff5fffffffdfff5fffffffdfff5ffeffffeg24/eg38/7f",
  "fffffffeg11/7fffff7fdg15/6ff5fffffdffffdfff6g17/6ffffffff7g23/eg41/6g23/eg155/7ffeg29/",
  "67g10/7fffff7ff7fffffffff7ffff6ff5fffff7ff7fffff67f5fff7g10/6g14/7g59/7fff7fffffff7fff",
  "7g11/7f7fff7g73/dffffdffffdddfffddffdfffffffdfdffffdg56/eg23/eg11/dffdeg17/7fefffeg22/",
  "dg17/dg12/efffff7fffff4ff77g16/7fdffffffcffffffff77dg15/77g18/dg12/cffefdg24/dfffdffff",
  "fffdfffff7ff7ffffff7fcffffdffffffdffeffffffffefff7f7feg177/7g28/d7g11/5g17/dffffdg149/",
  "dg24/dfdf7g13/dfffddffffff5ffffdffffff5fff5g17/7g12/dg12/5g71/5fffffdg11/5g14/7g14/dfc",
  "g17/efffffff7fdfcfffffffffdfefffdfffdg15/df5fdfff5g11/7fffff7g25/5ffffdg42/dg15/7fffff",
  "fd5fff7fdffffdffffff5fff7g23/dg19/eg11/cg39/dddffedffffffdeffeg17/eg12/7f5ffffdg42/5ff",
  "7ddfffffdfffffffff75d5fff7f5ffffdfff77f7fff7g23/7g29/7g19/7ff7ffffff7g11/7f7fff7ffff7g",
  "12/7g23/5ffffeg41/7g10/dg13/5g10/7g12/5g10/eg14/7feg27/7g13/eg27/7g47/7g17/efeeff7ffff",
  "f7ff7g24/7feffffffffeffffffff7ff7fffffeg26/7g23/effeffffffff5fdfffffffffdfe7fffff7fd7g",
  "17/7g14/eg19/dg134/cg21/7fff7g25/7fffffffff7g11/7g13/7fef7g145/5g29/5ff7g44/5ff7ffefff",
  "ff7feg29/eg39/dfffff5ff7dg16/7ffffffdfffefffffffffdfefdg10/7g128/"]

/-- Packed bitset 52 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask52 : Nat := sunMask% [
  "ffffff7g20/effffffff7ffeffffffffd5ffff5ffffff5ffff77g10/5dfeff5g24/5feg33/efeg11/6ffff",
  "fffff5f7fdfdf7fffffffff7fefffff6ff7cfefffffffdffffff7cg13/6fff4ffff7g24/eg34/efffff6g1",
  "2/4ffff7g12/cg142/7dffff7g21/eg10/6g11/7fffff7fffffffd77f7fffff6ff5dffff7ff7ffffffff5d",
  "ffeffffffff7f6ffd5g178/dffffdfdffddfffffffddfdffdffcfdffffdg79/defffffffffeccffd6g17/7",
  "feg22/dffffefcg10/dfffdg24/5ff7g17/7fdffffffeffffffff7g33/7fffdg12/dffffdg24/dfffdffff",
  "fffddfffdfffffffdefeg13/dfffffdffffdffffffffeg10/dffffddeg159/7g28/d77g10/77g21/dg14/d",
  "ffffdffdg49/ddfffffdg34/dfffdg14/ddg39/dfdg10/5fffddffffdg19/7g16/7g12/5fffdg12/dffffd",
  "g50/dffdffffffffdffddfffffdg11/dffffdg24/ddg17/eg10/dfcfffffffffdfefffdg19/cfdfdfffdg3",
  "2/eg10/dg47/ddg18/efcd5fffcfdffffdffffff5dffddg13/eeffffdffdg20/effefffffffdg29/77ffff",
  "ffffefdcfefffffffdfffffffeffeffffffff5feffd7ffff7fffffddfffdg36/ddfffd5dfffdfffffdg10/",
  "ddffffff5ffffdffffff7g12/dg64/7ff7fffeffeffffeffffffef7efeef7ff7g23/eg12/dg35/dg10/7ff",
  "fffffdfdg14/cdfffffffff7fffffffffcfffdfffffff7fefff6g53/7eg11/eg11/efff76g17/eg28/7g29",
  "/7ff7g44/7ff7g59/effffffffdfdfffffffffdffffdfdfffdeeeffffffefffffefffeg29/dfffdeecg130",
  "/ddffdg37/dfffffdffff7feffdffffeffffffffcffcg13/7fffddg13/ceg124/dffff7dg28/dfe7g39/5f",
  "fff5ff7ffffffff5ceg15/e5effffdffdg43/ddffff7df7ffffffff7ff7effde7eff5ffcf7fefffffffffd",
  "fefcg10/7g128/"]

/-- Packed bitset 53 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask53 : Nat := sunMask% [
  "g135/efdfffffffffeg11/eg11/7fdfff7g17/6fffffeg29/7g286/e6g11/7fffff7g16/e6g11/7g23/7g1",
  "42/cfddg21/eg19/dfffffdg16/dfffcg83/eg11/cg23/eg26/dg33/eg11/7dg16/7ffffffdg10/6dg322/",
  "7g25/dg32/dffdg22/dg11/dg40/7g17/7dg21/dfdg27/dffdffdfddg20/dg13/ddfffffdg26/dg92/dffd",
  "ffdffffffffdffdffffffffdg47/cfdg21/cg11/efdg21/cfdfffffdfffdg44/dfffffdg58/ddffffdg54/",
  "dg34/ddg77/dffffddg34/ddfffffdfffffdg10/dg100/7g23/efffff7g23/7g46/eg12/7fffffffdfff7g",
  "10/eg11/e7g13/dg32/eeg34/eg11/eg11/effffffeg77/7g23/7g11/eg11/7g43/dfffeg37/dg11/dg47/",
  "dg134/dffdffcfddg20/eg13/dfffffffffeffdg16/dg15/dfdg177/e7g17/7fffff7g17/efffff7g10/eg",
  "25/dg11/dg35/dfffffffffefdfffffffffe7ffffffdfffeg11/efdg10/7g128/"]

/-- Packed bitset 54 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask54 : Nat := sunMask% [
  "g158/d6g11/7fdg17/dfff6fffffeffffdffdfff6g17/7g257/eg29/6g11/7fffff7g12/7ffff6g11/7fff",
  "ff6ffffff7g10/7g78/3fffbf7fffff7g17/7g12/bg11/bg33/eg19/9fffffdffffd9ffbfbfffff9fffcff",
  "dfffeg76/cg11/dg23/affbg23/9g17/dg27/7dg16/7g12/dfffd75dg22/7g12/dg344/dg152/dg16/bfff",
  "ffffffdfbg12/dfffffdg11/dg10/5fff9ffdffffffffdf7g21/bffbffdg53/dffffffffbg14/9ffbg21/7",
  "g10/bg31/7fffcg11/cg23/9f1fffff5fff9fffffff7g36/dg58/3bffff9dffff1ffffff9g10/7g23/7fff",
  "feg28/bg14/dg16/dffffe5dfffedfffbffdfffe7fffff7g23/7ffffffdg41/dfffffdfffffdg10/1fffff",
  "3ffffffdffff7fffff7g23/3g29/7g22/7g18/3ffffe7ffff7g12/7g10/7g12/7g46/7g10/dg11/9f5ffff",
  "fffff97g10/dg23/bg35/b7g10/eg23/bffffffeg77/7g17/7ffffff7g10/eg11/7g43/dg15/eg23/7fdff",
  "f7fdfffffdg27/eg19/dg134/cg25/7fff8g31/7g11/7g15/df7g334/7g22/eg12/7g128/"]

/-- Packed bitset 55 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask55 : Nat := sunMask% [
  "g251/dg35/dfffffdg17/dg50/7g29/5ffdff7f7ffffffdff5f7ffffffdg11/dff7f7dg20/5ffffffffdg2",
  "1/6g22/3fffff66ffffbeffff777ffff7g12/7fff26ffffdffffff7fffff6ffffff7fff9eg136/bffbg34/",
  "9fffbg14/9ff8fb9ffffddffffffff8f9fffcffffffedfffffffffdfddg14/3fffff0g29/0g11/4g11/8g1",
  "1/2g11/ag17/dg42/e5g10/75ffffeg11/7ffffff5fffffdffff65g16/75fffff7g261/7g35/77g10/dg42",
  "/7g10/dg43/dfffffdfff5g13/dffff7g12/dfff77dfffffffffd7ffffffdfff5fdfffdg43/1fffffffff5",
  "f3ffffffdffffddfffffdg10/5dffffffff9f5fff9g11/7f7fff9ffdg14/bffbff97fbg45/7f9ff9ffdfff",
  "ff9ffdffdffffffff97fbg14/dffdg14/7g25/3fff5f7fff4g11/4f5g21/8f1fffff5fff9fffffff5fff5f",
  "dfffcfdg22/7f9g35/dffd75g18/9ffff9dff9f1ffffffbffffdfffdf7ffffff9g20/66g17/e5fff7ffdg1",
  "1/dff7fddg16/5dff667fff6f5fff7ffffffedfffff7fffeg19/7ffffffdg23/dg11/dfffffdfffffdffff",
  "fdfffffdffff1fffff3g11/dfffff7ffffffdg16/3bg21/e7fffffbbg21/7ffffff7bfffffffff73ffffef",
  "ffff7g12/7ffffefbg44/bff9ff2fffffaff9fff7fffffffdffb7f9ffffffff27g10/27g10/6ffdffaef9g",
  "14/3fffff2ffbg26/37g10/6ffffffffbffaffbfffffbffafffffaeg11/6ffffefffffbeg18/7fff6eg24/",
  "7fff77ffffeeg11/7fffff7g11/eg11/7g43/dg41/dg17/dg21/eg13/dg140/0g19/5fff5f5fff0fffffef",
  "ffffff5fffffffff6fffffff5fffaf9fffff5g11/5fff5f5g261/7fffff77g22/7fdfffffffffefffffffd",
  "fffffffff67dfffffffff67ffffefdg10/7ffffefdfffeg135/"]

/-- Packed bitset 56 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask56 : Nat := sunMask% [
  "g489/eg47/7g12/7ffff6ffffdg12/6ffffff7g141/bffbg53/9ffffb9ffffddffffffff8fbfffcffffffe",
  "dg27/bg47/cg11/9g11/bg11/ag60/e5g35/5fffffdffff65g17/dfffff7g407/dfffffdg35/dg23/dfffd",
  "fdg47/1g23/ddfffffdg10/5dffffffff9f7fff9g13/7g21/bffbff9ffbg47/bff9ffffffffbg14/9ffbg5",
  "8/3fffdf7g15/cf5g21/9f1fffff7fff9fffffff5fffdfdg30/9g59/bffff9dffbf7ffffffbg10/7g28/eg",
  "17/efffffffdg17/dg21/eg17/eg30/7ffffffdg23/dg17/dfffffdfffffdg10/1fffff3g11/dfffff7g23",
  "/7g52/7g18/3ffffefffff7g12/7g54/dg15/7g10/bff9ffffffffbg11/bg14/dg20/bfffffbffbg38/eg1",
  "1/bffbffffffffbg49/7fffeeg24/7g22/7g17/eg11/7g43/dg41/dg39/eg154/8g23/df5g17/5g17/5g11",
  "/7g11/5fffdf5g334/7ffffeg17/eg141/"]

/-- Packed bitset 57 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask57 : Nat := sunMask% [
  "g489/eg28/e6ffffbffffff7fffff7g16/e6g11/7fffff6g10/dg137/bffbg38/bg14/9fffffdffffddfff",
  "fffffaf9fffcffffffedfffffffffdfdg15/bg35/8g11/eg11/cg23/ag60/e7g10/7dg16/7ffffffdg10/6",
  "5g16/77fffff7g298/7g53/7g10/dg49/dg22/7g12/dffff7dg17/dfffdfdfffdg53/dfbg11/ddfffffdg2",
  "0/bf7fff9g13/7fffbg17/bffbffdffbg45/7f9ffdffdfffffdffdffdffffffff9ffbg14/dg43/3fffdf7f",
  "ffcg11/cf5g21/cf5fffff5fff9fffffff5fffdfdfffcg26/9g59/9ffffddffff1ffffffbffffdg34/eg42",
  "/ddg16/dffffe7g16/edfffff7g30/dg23/dg17/dg11/dg10/5fffff3g11/dfffff7g23/3bg51/7ffffff7",
  "g22/7g67/dffaffffffffdfff7fffffffdfff7fdffffffffe7g10/a7g10/effdffag23/effbg26/bg11/ef",
  "fffffffbffeg11/efffffeeg16/efffffbg19/7fffeeg24/7ffff7ffffeg12/7fffff7g11/eg11/7g43/dg",
  "41/dg17/dg21/eg154/cg23/df5fffafffffefffffff5fffffffffefffffff5fffefffffff5g11/dfffdf5",
  "g293/dfffffffffeg17/e7dfffffffffe7ffffefdg15/efdfffeg135/"]

/-- Packed bitset 58 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask58 : Nat := sunMask% [
  "g251/dg155/dg28/7dg20/5g30/6g22/7g11/bg30/6g17/6g10/9eg136/bffbg56/8fbbffffdfffffffffa",
  "fdg10/edg27/bfffffdg53/9g23/bg17/dg43/7g35/7g11/7g17/7fffff7g261/7g90/7g54/dfffffdg35/",
  "dg23/dfff7fdg99/bf7fffbg13/7g21/bffbffd7fbg50/9ffffffffbg14/97fbg14/dg17/7g25/3fff5f7g",
  "17/5g23/5fffff5fff9fffffff5fff5fdfffcg26/dg64/ddffff5g24/dg21/6g17/eg25/dg16/5ffff67ff",
  "f7fffff7ffffffedfffff7g30/dg23/dg11/dfffffdg22/5fffff3g11/dfffff7ffffffdg16/7g22/e7g28",
  "/7g29/7g12/7ffffeg49/dg11/dfff7g10/b7fbffffffffe7g10/2g11/6ffffffef9g14/7ffffffffbg50/",
  "affbfffffbffeg23/efffffbeg18/7fffeg25/7fffffffffeg12/7fffff7g11/eg55/dg41/dg39/eg13/dg",
  "140/cg19/5fff5f5fffffffffefffffff5fffffffff6fffffff5fffefffffff5g11/5fff7f5g291/7g11/e",
  "g17/67g10/e7ffffeg12/7ffffefffffeg135/"]

/-- Packed bitset 59 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask59 : Nat := sunMask% [
  "g251/dg41/dg113/dffdg47/dg30/6g60/7ffff6ffffdg12/6ffffff7g144/bg58/bbffffdfffffffff8g1",
  "2/edg33/dg41/7g11/9g11/7g11/bg60/e5g35/5g10/67g23/7g352/7g54/dfffffdg17/dg17/dfff7g11/",
  "dfffffffdfff5fdg47/3g41/7fffffffffbf7fffbg13/7g24/bffdffbg50/9ffffffffbg14/9ffbg58/3ff",
  "fdf7g15/4f5g21/df5fffff7fff9fffffff5fff5fdg28/7fdg35/dffd75g23/ddffdf7g15/dg30/6g17/eg",
  "22/7ffdg20/76ffff7g12/eg30/7ffffffdg35/dfffffdg22/5fffff3g11/dfffff7g23/7g52/7g18/7fff",
  "fefffff7g67/dg11/dfff7g13/bfffffffff7g25/dg29/bg38/6g11/affbfffffbg21/eg30/7fffeg25/7g",
  "22/7g17/eg55/dg41/dg39/eg154/cg19/5fffdf5g17/5fffffffff6fffffff5g11/7g11/dfff7f5g268/7",
  "g52/6g11/77ffffeg12/7ffffeg141/"]

/-- Packed bitset 60 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask60 : Nat := sunMask% [
  "g251/dg41/dg17/dg17/dg64/ddg11/dffdfddfffdfdg10/99ffbebg10/dfdffffffffddg29/6g17/d3fff",
  "ff7g10/7fffffdbffff5g12/3ffff6fffffdg11/6fffffe7g144/bg51/df9ffffb9ffffd9ffbfbfff8fbff",
  "fcdfdffdcddg32/cff9g14/3g20/dff5g11/9ff9ffffffff3g11/affbff5ffdg153/5g25/dfffffffff5fd",
  "fff71dfff5f9ffff7dfffffdg15/5f9fffcfdffff5dg164/7d5g22/dg12/9fffff1fffffbg15/5d5g171/3",
  "d1g18/dff7dddfffffdg10/5dffffffff9f7fff9ffdffffffffdd5g24/bff9ffbg33/7fdg11/9ff9ffdfff",
  "ff9g14/9ffbffdffdg32/cg17/6f3fffff7g15/5f1g21/9f1fffff7fff9fffff5f5fffdf5g28/5f9g35/df",
  "fd51g17/3bfffd9fff9d7fff9df9ffffffffdd7g28/6g17/efffffffdfffffffff5fdfff5fdg20/76fdff3",
  "ffffff5f9ff74g30/7ffffffdg35/dfffffdfffffdfffffdg10/5dffff3ffffffdffffddffff7g23/7ffff",
  "6g24/7g10/7g11/7g18/7g10/7g36/7g21/3f7ffffffdg11/dfff77fffffffff1f79ffffffff167dffffff",
  "ff1ffbffff7fffdf7dg22/3fffb7fbg38/7f3fffffffffbfbbffffffff3g17/767g29/7fffeeg16/6fffff",
  "ff7g10/7g11/7ffff7f7g10/eg11/7ffff7g38/dg15/eg23/7fdfff7g35/eg34/d5g16/7d5ffffffdg15/7",
  "ddg16/5dffffffffcg11/767fffd75g27/8g17/6f7g21/7f3fffffffff7fffffff7g21/5fffffdf7g268/7",
  "g35/7g28/77ffffeg12/7ffffeg29/eg17/7g18/7g34/eeffff67ffff76fffffeg20/"]

/-- Packed bitset 61 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask61 : Nat := sunMask% [
  "g435/eg53/6g47/5g12/7ffff6g23/eg145/bg58/bfffffd9ffbfbfffafbfffefffffffddg50/bg35/bg23",
  "/affbfffffdg153/5g41/7g454/bfbg41/5dffffffffbf7fffbffdg89/bg11/bg56/eg17/efffffff7g39/",
  "bf1fffff7fffbfffffff5g34/5fdg58/3bffffbfffff7g16/dg29/6g17/efffffffdg15/7g35/df9g34/7g",
  "71/5fffff3g11/dg29/7ffff6g24/7g22/7g18/7g119/7fffffffffbg37/3ffff7g84/7g29/7g21/efffff",
  "ff7g29/7g82/eg23/7fffff7g97/dg15/7g18/7g23/7g33/eg61/7g298/7g65/7ffffeg17/eg101/eeffff",
  "e7g32/"]

/-- Packed bitset 62 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask62 : Nat := sunMask% [
  "g394/ddg14/dfdffffffdg10/ddfffeg22/dg30/6g24/7g22/7g12/7ffff6g17/6ffffff7g144/bg53/9ff",
  "ffb9ffffddffbfbfff8fbfffeffffffedg75/dg11/9g23/ag661/9g23/dffffffdg10/5dffffffff9f7fff",
  "9g11/df7g27/9ffbg47/bg11/bg14/dg61/bfffff7g15/df5g21/9f1fffff7fff9fffffff5fffdfdg28/7f",
  "9g58/3bffffbfffff7fffbffbg10/7g28/6g17/efffffffdg15/7g23/effffbffffff7fbfff6g30/7fffff",
  "fdg47/dfffffdg10/5fffff3g11/dfffff7g23/7g52/7g18/7g10/7g36/7g46/77fffffffff9g11/9f7fff",
  "ffffff9g11/df7g27/b7fbg50/bffbffffffffbg18/6g30/7g29/7g29/7g66/dg15/eg23/7fffff7g35/eg",
  "154/cg43/7g17/7g27/df7g268/7g65/7ffffeg12/7ffffeg141/"]

/-- Packed bitset 63 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask63 : Nat := sunMask% [
  "g251/dg41/dg101/dg11/dffdffdfffffdg11/bg26/dg30/6g18/7fffff7g10/7g11/7g12/7ffff6g17/6f",
  "ffffeg145/bg53/9ffffbbffffdfffffffff8g13/dg33/dg41/5g11/dg11/7g673/1g18/dffffddg16/5ff",
  "fffffff9f7fff9g38/bff9ffbg33/7g13/9ff9ffffffffbg14/9g61/3fffff7g15/5f5g21/9f1fffff7fff",
  "dfffffff5fffdg30/7f9g35/dffd75g18/bffff9fff9f7fff9ffbffffffffdg30/6g17/efffffffdffffff",
  "fff7fdfff7fdg21/6g13/bfffeg30/7ffffffdg35/dfffffdg22/5fffff3g11/dg29/7g40/7g11/7g18/7g",
  "10/7g67/dg11/dfff7g13/bfffffffff7g13/bg11/dg26/bffbg38/7g11/bffbg27/eg30/7g29/7g10/7g1",
  "1/7ffff7f7g10/eg55/dg41/dg39/eg154/8g19/7g23/7fffffffff7fffffff7g27/dg270/7g64/77ffffe",
  "g12/7ffffeg66/7g40/67fffff6fffffeg20/"]

/-- Packed bitset 64 in the quad geo6r05pos y certificate. -/
noncomputable def certificateQuadGeo6R05PosYMask64 : Nat := sunMask% [
  "g251/dg59/dg82/dg15/dffffffffdg10/bbfffeg22/dg49/bg41/bg174/bg58/bfffffddffbfffff9ffff",
  "feg83/5g11/dg11/7g11/eg162/7g41/7g252/bfffffbg197/9g21/7g19/ddffffffff9fffff9g11/dg29/",
  "9ffbg47/9g11/9g14/dg61/bg21/5g23/9fdfffffffffdg11/dg30/7f9g38/d7g18/bbffffffffdg48/6g1",
  "7/efffffffdg15/7g23/eg13/bg106/dfffffbg46/6g47/7g151/bg11/dg26/b7fbg38/7g11/bfbg117/7g",
  "108/7fffff7g190/cg53/7g306/7g64/77ffffeg17/eg107/67g11/eg20/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R05PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R05PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R05PosYMask2
private noncomputable def m5 : Nat := certificateQuadGeo6R05PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo6R05PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo6R05PosYMask5
private noncomputable def m8 : Nat := certificateQuadGeo6R05PosYMask6
private noncomputable def m9 : Nat := certificateQuadGeo6R05PosYMask7
private noncomputable def m9c0 : Nat := certificateQuadGeo6R05PosYMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R05PosYMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R05PosYMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R05PosYMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R05PosYMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R05PosYMask13
private noncomputable def m14c0 : Nat := certificateQuadGeo6R05PosYMask14
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R05PosYMask15
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R05PosYMask16
private noncomputable def m21 : Nat := certificateQuadGeo6R05PosYMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R05PosYMask18
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := certificateQuadGeo6R05PosYMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R05PosYMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R05PosYMask21
private noncomputable def m27c0 : Nat := certificateQuadGeo6R05PosYMask22
private noncomputable def m28 : Nat := certificateQuadGeo6R05PosYMask23
private noncomputable def m29 : Nat := certificateQuadGeo6R05PosYMask24
private noncomputable def m30 : Nat := certificateQuadGeo6R05PosYMask25
private noncomputable def m31 : Nat := certificateQuadGeo6R05PosYMask26
private noncomputable def m32 : Nat := certificateQuadGeo6R05PosYMask27
private noncomputable def m33 : Nat := certificateQuadGeo6R05PosYMask28
private noncomputable def m34 : Nat := certificateQuadGeo6R05PosYMask29
private noncomputable def m35 : Nat := certificateQuadGeo6R05PosYMask30
private noncomputable def m36 : Nat := certificateQuadGeo6R05PosYMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R05PosYMask32
private noncomputable def m38 : Nat := certificateQuadGeo6R05PosYMask33
private noncomputable def m39 : Nat := certificateQuadGeo6R05PosYMask34
private noncomputable def m40 : Nat := certificateQuadGeo6R05PosYMask35
private noncomputable def m41 : Nat := certificateQuadGeo6R05PosYMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R05PosYMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R05PosYMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R05PosYMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R05PosYMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R05PosYMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R05PosYMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R05PosYMask43
private noncomputable def m48c0 : Nat := certificateQuadGeo6R05PosYMask44
private noncomputable def m49 : Nat := certificateQuadGeo6R05PosYMask45
private noncomputable def m50 : Nat := certificateQuadGeo6R05PosYMask46
private noncomputable def m51 : Nat := certificateQuadGeo6R05PosYMask47
private noncomputable def m52 : Nat := certificateQuadGeo6R05PosYMask48
private noncomputable def m53 : Nat := certificateQuadGeo6R05PosYMask49
private noncomputable def m54 : Nat := certificateQuadGeo6R05PosYMask50
private noncomputable def m55 : Nat := certificateQuadGeo6R05PosYMask51
private noncomputable def m56 : Nat := certificateQuadGeo6R05PosYMask52
private noncomputable def m57 : Nat := certificateQuadGeo6R05PosYMask53
private noncomputable def m58 : Nat := certificateQuadGeo6R05PosYMask54
private noncomputable def m59 : Nat := certificateQuadGeo6R05PosYMask55
private noncomputable def m60 : Nat := certificateQuadGeo6R05PosYMask56
private noncomputable def m61 : Nat := certificateQuadGeo6R05PosYMask57
private noncomputable def m62 : Nat := certificateQuadGeo6R05PosYMask58
private noncomputable def m63 : Nat := certificateQuadGeo6R05PosYMask59
private noncomputable def m64 : Nat := certificateQuadGeo6R05PosYMask60
private noncomputable def m65 : Nat := certificateQuadGeo6R05PosYMask61
private noncomputable def m66 : Nat := certificateQuadGeo6R05PosYMask62
private noncomputable def m67 : Nat := certificateQuadGeo6R05PosYMask63
private noncomputable def m68 : Nat := certificateQuadGeo6R05PosYMask64

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [88363, 29808, 35264, 219429, 134813, 242777, 104099, 30043, 9337, 172815, 29889, 22578, 22848,
    113775, 167, 54884, 127269, 22535, 219414, 48234, 9232, 249169, 48168, 104124, 50230, 33640,
    54983, 104146, 22749, 131707, 63335, 37660, 48278, 53969, 27635, 348, 275251, 164393, 83160,
    98476, 83283, 256884, 146731, 100940, 86799, 154024, 276157, 23011, 144390, 170027, 214994,
    246964, 270196, 219503, 302058, 158938, 297199, 271072, 31226, 9585, 9785, 242694, 111275,
    196772, 91631, 317404, 63498, 154044, 120181, 89092, 279291, 64341, 29936, 51134, 48459,
    89438, 219695, 1351, 321724, 24275, 51323, 243013, 111904, 129504, 183842, 41182, 170210,
    164537, 22904, 35609, 50276, 91054, 144856, 104242, 926, 27891, 76159, 265270, 64091, 146860,
    260724, 55728, 37622, 10668, 75981, 243042, 103966, 64138, 211740, 263200, 31524, 83615, 1155,
    23260, 37587, 1616, 64376, 76284, 114123, 64049, 340962, 155062, 175571, 99920, 101104, 63957,
    111126, 76383, 31598, 23267, 104402, 279012, 320521, 56197, 10276, 80306, 48388, 23834,
    104375, 111582, 183529, 23388, 114161, 219573, 82382, 76554, 134921, 91654, 103988, 10467,
    31338, 103449, 1613, 1113, 92648, 131892, 185248, 266349, 90024, 163326, 65120, 155231,
    248762, 200867, 80840, 215293, 65262, 314651, 176760, 236572, 215623, 11568, 3396, 2424,
    308654, 145865, 66526, 267355, 299543, 144900, 209193, 252718, 53329, 340990, 166219, 258554,
    51886, 11124, 104785, 238016, 78006, 166028, 101497, 249443, 39185, 146588, 93615, 165311,
    327379, 181415, 166108, 185518, 42108, 220043, 28488, 1972, 120803, 101038, 24497, 207150,
    317092, 191641, 112274, 112163, 278019, 262673, 222288, 223645, 165551, 191356, 53420, 24551,
    92853, 92872, 48709, 261809, 65140, 226256, 203654, 3302, 12230, 195410, 176487, 215686,
    147341, 130338, 77420, 121952, 147761, 314804, 38875, 210036, 12471, 297695, 78244, 58763,
    109999, 13184, 135160, 207256, 279297, 135036, 93693, 93050, 241299, 196224, 4428, 93085,
    243577, 147608, 58279, 253037, 37417, 138597, 15444, 24595, 67915, 173854, 132064, 210705,
    29182, 165685, 203368, 36451, 248721, 270310, 29306, 190324, 176679, 316394, 123209, 67282,
    41936, 114863, 101830, 145730, 14083, 3172, 136657, 30563, 30121, 14146, 103015, 25044,
    196240, 159076, 209237, 191692, 38859, 42396, 241619, 102931, 105917, 25431, 144969, 267443,
    112552, 147805, 92911, 188999, 222392, 147384, 105247, 105262, 189083, 13273, 164071, 81406,
    164061, 137853, 295127, 226879, 156169, 258772, 57324, 3568, 93705, 191367, 101737, 100408,
    186240, 143379, 147960, 145963, 192367, 247575, 67747, 58365, 34585, 58842, 58389, 67808,
    240426, 106234, 192181, 3838, 258825, 58938, 90282, 58969, 328075, 216048, 121720, 42607,
    243907, 3947, 15486, 41864, 290696, 38900, 226480, 138971, 279871, 300628, 166445, 87606,
    122540, 105644, 173906, 115402, 192031, 43660, 211829, 170891, 84337, 165062, 336168, 176697,
    68294, 105721, 305923, 118414, 285232, 24154, 136334, 43734, 68889, 183553, 122824, 165097,
    81602, 39731, 24971, 67471, 78795, 165965, 113053, 163662, 66453, 82300, 25067, 173313,
    101846, 99091, 247178, 319139, 102985, 122908, 138460, 128271, 176862, 132394, 12629, 81411,
    14504, 122278, 3684, 58312, 311084, 88524, 295092, 220184, 198272, 171357, 191958, 41790,
    33773, 243898, 105530, 68721, 289211, 78430, 192200, 257930, 253264, 253280, 106364, 123027,
    106419, 146028, 290959, 159614, 275130, 4135, 4153, 232182, 137875, 200403, 266121, 52089]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [122498, 230010, 86377, 290962, 51605, 275308, 166487, 243735, 320267, 123259, 110299, 105734,
    50028, 200973, 85511, 162545, 4760, 160676, 181845, 302608, 39118, 90428, 14112, 93446,
    118486, 12971, 188839, 209381, 262737, 318251, 102282, 238331, 275862, 336189, 344301, 183905,
    69091, 319206, 148427, 285319, 328180, 321849, 320500, 154525, 274521, 341064, 287386, 323565,
    4975, 204000, 287405, 156957, 271364, 207781, 344317, 346780, 15891, 116068, 139444, 69540,
    285530, 301706, 340307, 148653, 148656, 327639, 314904, 16153, 192744, 224123, 69812, 258244,
    85757, 266333, 107250, 69907, 90623, 116290, 198559, 16255, 265530, 195590, 111750, 54690,
    294786, 302240, 280042, 348286, 212227, 276684, 210331, 149006, 167342, 257467, 355528,
    359907, 161398, 223914, 257170, 16570, 208075, 182096, 252482, 16738, 202831, 280174, 253952,
    309828, 167567, 244541, 354133, 282914, 342903, 149279, 99203, 220566, 220592, 5775, 16963,
    5790, 186673, 341165, 247786, 259340, 107740, 157290, 341182, 186741, 352121, 17197, 59210,
    327396, 345014, 29458, 276743, 352892, 326014, 305088, 186817, 17272, 264078, 295488, 341207,
    128728, 340879, 359925, 84682, 274583, 313967, 236369, 268145, 211185, 359948, 359964, 307853,
    182361, 354341, 309541, 178879, 359980, 209882, 351916, 270652, 274640, 347277, 145415, 17539,
    26343, 329222, 144621, 258131, 309078, 17642, 17658, 301012, 341272, 59991, 347769, 268451,
    264269, 265840, 341291, 225351, 224245, 225360, 300559, 322361, 134695, 196422, 359989, 7103,
    318800, 17847, 71794, 348762, 160231, 146220, 358807, 334895, 232244, 167959, 261089, 140474,
    140481, 204683, 341297, 280561, 71994, 217498, 275469, 95581, 302813, 87993, 134409, 140567,
    285872, 348783, 140658, 157912, 244984, 157931, 193838, 30677, 307991, 153689, 302122, 239246,
    157980, 95722, 270062, 99330, 239269, 266522, 158042, 356081, 306036, 133897, 306055, 133913,
    314089, 45952, 254522, 39843, 245136, 7487, 124384, 103239, 46132, 341346, 263125, 303720,
    262449, 297597, 179182, 60164, 168446, 79410, 145227, 18362, 217820, 251638, 270798, 273867,
    60227, 206245, 223975, 334160, 133220, 230459, 292696, 117117, 136499, 327980, 316297, 345344,
    330112, 327840, 235396, 304770, 218854, 33361, 201148, 194590, 334177, 330248, 314948, 308427,
    242199, 113409, 108256, 360010, 20808, 241566, 208796, 255390, 111427, 288684, 74392, 281242,
    21149, 324116, 108596, 47559, 224763, 307132, 142366, 269714, 229657, 175159, 30835, 288780,
    286661, 299288, 229796, 75009, 40701, 142643, 209948, 208997, 334275, 360023, 181165, 109208,
    229857, 321624, 341469, 27353, 75178, 360038, 182948, 195155, 336096, 272798, 98276, 117719,
    342026, 113701, 176269, 98331, 48134, 270939, 246878, 297175, 219361, 49445, 343720, 118876,
    311524, 210738, 98370]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9068]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9068]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [80203, 75400, 27442, 257023, 54813, 48201, 27551, 144823, 158888, 224047, 85349, 63218, 232009,
    269, 82090, 22550, 53946, 164312, 50810, 75651, 91518, 246954, 235967, 33598, 127199, 29866,
    143043, 22598, 35351, 111866, 235654, 235924, 102368, 203200, 282384, 89271, 188637, 596,
    40305, 127207, 55198, 207006, 196952, 226070, 35281, 38414, 88414, 89413, 137228, 271071,
    77178, 63767, 24271, 159020, 83341, 109669, 203603, 191294, 91830, 235737, 119972, 10014,
    37902, 31306, 215145, 1046, 111953, 10836, 100821, 226038, 109686, 86933, 197666, 104397,
    64026, 35628, 30065, 692, 173083, 226108, 28036, 135069, 170292, 248714, 170514, 338666,
    214252, 329750, 137344, 52807, 121115, 83299, 103916, 222017, 111559, 55996, 56001, 32178,
    232145, 10981, 55670, 50413, 111935, 86702, 215633, 134168, 164209, 236275, 163124, 83662,
    50993, 49577, 76359, 160509, 219932, 257070, 56036, 88680, 302523, 143072, 65019, 297392,
    159052, 37344, 197716, 326509, 100994, 185217, 307391, 224860, 57739, 171163, 131737, 162529,
    177240, 289240, 147855, 297708, 222557, 281802, 162418, 190341, 252374, 99035, 59133, 67589,
    34449, 104939, 56153, 89396, 197346, 247057, 23465, 23398, 170397, 112110, 165193, 219952,
    275338, 147202, 51194, 112258, 89491, 173714, 101155, 146915, 220014, 211045, 171111, 172849,
    41612, 128025, 87208, 252346, 128146, 247152, 31761, 43217, 143161, 303852, 220145, 243868,
    162757, 275840, 58726, 92912, 106013, 185959, 13359, 88510, 185687, 216159, 122215, 235099,
    243611, 215832, 221826, 203437, 267622, 58958, 68023, 102263, 192012, 301692, 52063, 111326,
    77636, 243720, 39066, 266752, 81532, 185406, 123246, 102553, 93420, 43756, 313025, 324892,
    48373, 235665, 161268, 211973, 236108, 64991, 65509, 104690, 104756, 121601, 105123, 15295,
    39015, 13245, 12601, 29130, 226413, 13367, 43289, 51966, 105328, 202613, 181772, 13531,
    119187, 226449, 128480, 176966, 14737, 37449, 58546, 12682, 87321, 68047, 147650, 48829,
    121800, 127667, 131229, 278605, 122552, 101353, 32534, 247634, 134678, 67336, 288982, 25859,
    42957, 271221, 192070, 190364, 171708, 132580, 119294, 106824, 3134, 84405, 135349, 94140,
    24195, 210152, 207352, 32137, 349306, 336373, 68992, 216239, 291088, 335519, 69390, 285459,
    224938, 178085, 16367, 70135, 184397, 206737, 347244, 167277, 5518, 139712, 113208, 227542,
    287614, 273326, 287741, 248839, 300389, 293642, 79153, 258444, 59300, 204401, 336945, 356662,
    264121, 154754, 206234, 289401, 308718, 71287, 59590, 214516, 123562, 178848, 273509, 45028,
    193370, 258029, 268331, 341549, 59761, 283321, 341768, 320036, 140429, 273645, 356525, 244928,
    134421, 179011, 228493, 288051, 268504, 338784, 285920, 187162, 268512, 72396, 150234, 262825,
    332900, 150275, 349574, 341364, 46165, 298574, 79436, 20319, 337380, 107840, 250620, 151138,
    130855, 308348, 130883, 231094, 196023, 188231, 97640, 264824, 342984, 194643, 169424, 62621,
    255460, 102107, 288743, 129109, 239972, 308489, 252526, 316097, 286687, 50155, 109152, 30906,
    195122, 219313, 197237, 301610, 301997, 333673, 85239, 248895, 98305, 143004, 310512, 113729]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [71, 83082, 126991, 75500, 52741, 146652, 163214, 222143, 22813, 83117, 104168, 136891, 27688,
    22687, 83531, 63197, 219463, 27948, 37316, 229958, 119884, 250, 75665, 31083, 91563, 224845,
    23031, 146658, 170082, 40795, 127245, 86818, 83211, 52947, 34841, 38346, 48307, 48270, 224021,
    31213, 76563, 104354, 9422, 91529, 41089, 1286, 117996, 89307, 131375, 120161, 321448, 104141,
    109629, 136968, 1030, 221786, 1208, 76610, 82339, 127701, 64227, 303367, 64266, 185842,
    232970, 65780, 173464, 31788, 225695, 9428, 226007, 131670, 129450, 51696, 55906, 101400,
    39139, 127426, 55831, 10231, 99966, 219602, 64775, 81118, 265355, 87145, 159193, 171142,
    185276, 153300, 77315, 105036, 28274, 57908, 260817, 65559, 121186, 147791, 58270, 58302,
    161759, 202700, 220391, 111885, 63317, 402, 52917, 80323, 236702, 38759, 56065, 258520, 98640,
    42092, 238210, 92710, 78083, 196755, 65005, 48556, 42277, 114379, 340147, 136601, 206615,
    269942, 186167, 135171, 276215, 238085, 237324, 295161, 251686, 215784, 133745, 114588,
    196846, 14730, 110217, 225047, 144767, 112871, 214438, 24713, 156600, 211946, 111357, 253105,
    43668, 230139, 114824, 84361, 115449, 171663, 12853, 272932, 127931, 58621, 145591, 318902,
    278898, 178021, 204130, 271398, 360048, 257713, 257145, 164120, 216689, 198659, 110640, 85773,
    238725, 356037, 341518, 123507, 212504, 283300, 280333, 342493, 315615, 72027, 26572, 228512,
    86166, 88811, 187243, 314106, 60242, 313537, 260454, 188437, 129286, 40737, 129840, 49845,
    355302, 310765]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22, 75386, 82037, 80341, 37266, 126991, 37824, 146652, 22713, 75500, 164245, 27948, 172734,
    27688, 91563, 83531, 75665, 31083, 50883, 127245, 224845, 99538, 52947, 85371, 38346, 89240,
    91529, 41089, 224021, 104923, 10231, 64301, 215110, 252462, 104141, 48315, 1017, 27844, 34261,
    76610, 41376, 10704, 303367, 31788, 131572, 225695, 226007, 86323, 100926, 1208, 230679,
    82339, 1286, 76842, 219602, 104270, 64775, 242231, 189923, 257356, 42094, 54075, 232970,
    78083, 185276, 11247, 105036, 58270, 249323, 230139, 224313, 11050, 131670, 236702, 127426,
    160542, 38759, 120548, 56065, 262529, 215121, 77220, 80600, 162398, 238210, 236219, 81212,
    48556, 42277, 147791, 243592, 133745, 225047, 24713, 342084, 253105, 13822, 156411, 24781,
    114824, 85972, 171663, 115489, 138819, 138321, 113910, 127931, 198663, 85773, 210364, 95445,
    54735, 281974, 124151, 228512, 312366, 335739, 289759, 314106, 18444, 40737, 324813, 49845,
    360076]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R05.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R05PosY_c7` for the quad geo6r05pos y case. -/
noncomputable def quadGeo6R05PosY_c7 : List Nat :=
  [22, 75386, 127065, 22337, 71, 80341, 126991, 100776, 37824, 22381, 52741, 164245, 131572,
    75454, 31083, 278686, 224845, 75665, 104141, 50883, 242950, 249192, 250, 215, 9559, 49514,
    38346, 256863, 89240, 164371, 120114, 54363, 104923, 111999, 252462, 31417, 1017, 64301,
    23087, 284635, 225695, 39139, 230679, 41376, 104270, 104611, 242231, 189923, 257356, 166711,
    243592, 230139, 34272, 86323, 252662, 38511, 160542, 232131, 50328, 80600, 81082, 81118,
    282528, 92598, 11529, 65695, 98640, 162398, 92710, 48556, 42277, 28274, 43208, 39315, 130038,
    197009, 251686, 106088, 148259, 101307, 58808, 77584, 166402, 24713, 342084, 215933, 42897,
    341882, 67279, 77691, 85972, 166611, 138819, 53516, 67372, 138321, 78777, 162573, 155989,
    105824, 253574, 263551, 321650, 322228, 308728, 95445, 167852, 319479, 124151, 312366, 326750,
    124409, 314106, 18444, 205408, 342065, 111497, 143992, 188520, 248653, 279708, 117739, 102509]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, 1) (1, 0, 1) quadGeo6R05PosY_c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [80217, 22337, 71, 37824, 52741, 163214, 100776, 214852, 164245, 146652, 75454, 222143, 9202,
    215, 249192, 131572, 34841, 40795, 237, 31083, 9422, 129924, 48262, 9559, 38346, 146658,
    242950, 202447, 119884, 145406, 114071, 229958, 129450, 50756, 23031, 83215, 10231, 76563,
    154051, 63317, 9428, 54363, 41089, 31618, 64301, 120161, 127600, 111885, 104141, 224021,
    136968, 252662, 76610, 41376, 81044, 242214, 31445, 185842, 81118, 35917, 320534, 31788,
    186032, 34272, 89240, 109629, 76783, 86323, 51696, 101400, 39139, 1030, 222230, 38511, 152017,
    23472, 127701, 1286, 250439, 111999, 131778, 265355, 189923, 284168, 81194, 127822, 186167,
    243592, 258672, 294891, 68456, 3137, 220391, 226007, 155262, 28357, 236702, 1208, 84065,
    38758, 129461, 258524, 219602, 303367, 118005, 98805, 98640, 56243, 238210, 171073, 170620,
    92710, 76986, 136601, 127834, 121554, 147791, 251772, 90099, 238085, 176556, 153341, 58302,
    148259, 58808, 271197, 77584, 48752, 114588, 156213, 253041, 225047, 211946, 111357, 253097,
    215935, 138748, 341882, 114824, 67279, 77691, 272486, 166611, 138819, 138321, 68435, 105824,
    145589, 278898, 251206, 178021, 204130, 271398, 257713, 360092, 107496, 70498, 81798, 341518,
    193288, 308732, 204469, 342201, 280333, 6615, 323090, 319479, 283466, 26572, 323132, 225483,
    312366, 95731, 314106, 218669, 351311, 315949, 313537, 360106, 339710, 188520, 314938]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [75400, 27442, 257023, 54813, 71, 75508, 48201, 52741, 27551, 40795, 163214, 214852, 164245,
    222143, 146652, 37849, 52947, 265, 144823, 119884, 158916, 83531, 50810, 235967, 34841, 48262,
    53946, 80249, 9422, 146658, 38346, 23031, 50267, 235654, 35351, 31083, 229958, 143043, 104141,
    119703, 170082, 83215, 246954, 63749, 203200, 50756, 91518, 160902, 9705, 596, 77948, 145406,
    188637, 224021, 109629, 155262, 86818, 129450, 196952, 10231, 226038, 137228, 24271, 83341,
    249203, 38414, 120723, 64149, 127407, 81044, 203603, 303592, 86702, 170253, 9428, 226007,
    104397, 215145, 111953, 55831, 127701, 191294, 30065, 338666, 55439, 263244, 63317, 131670,
    252662, 109719, 100821, 56036, 117996, 250428, 64227, 120275, 64102, 219602, 303367, 321448,
    56563, 52807, 320534, 121115, 34449, 103916, 101400, 1030, 49577, 129461, 232145, 1286, 56065,
    31618, 50413, 50429, 111998, 117825, 196600, 241053, 64326, 131778, 302523, 50338, 133636,
    65559, 258647, 41089, 76783, 28357, 51696, 55906, 77195, 37902, 111559, 170292, 1208, 99618,
    76610, 86840, 152017, 257070, 55670, 112110, 86933, 35628, 155297, 55569, 332918, 185842,
    81118, 226250, 197716, 98640, 265355, 207377, 128025, 256267, 171163, 83648, 57046, 252841,
    195340, 80931, 109944, 241243, 121554, 147791, 144990, 186167, 112732, 14730, 190341, 284608,
    122804, 236339, 83299, 197346, 236702, 222230, 104421, 76359, 215094, 160505, 235665, 88682,
    258520, 297392, 159389, 87145, 219997, 56243, 284168, 238210, 326509, 220014, 171111, 256249,
    256908, 224860, 57739, 207234, 162529, 144252, 185296, 247152, 278833, 39315, 43217, 303852,
    269942, 39356, 128180, 58726, 284322, 15214, 283026, 238085, 39410, 153341, 58270, 186032,
    192312, 166314, 253041, 162418, 58958, 262339, 176966, 278009, 253105, 93258, 220333, 341882,
    191760, 170910, 247634, 67336, 252374, 166621, 137911, 183692, 3137, 105824, 93420, 43756,
    100095, 59133, 220391, 51001, 136968, 63786, 104490, 247057, 84065, 48373, 104542, 23398,
    1313, 98639, 165193, 243244, 161268, 52819, 98805, 42092, 173714, 80668, 100994, 236108,
    172849, 92710, 290472, 87208, 185569, 11310, 28274, 76986, 114379, 340147, 136601, 247472,
    122028, 77464, 121601, 105118, 105121, 144520, 135144, 15259, 15268, 57234, 13245, 13367,
    93724, 185687, 222557, 31788, 216159, 215784, 181594, 58288, 177321, 133745, 148259, 202613,
    271197, 52010, 106198, 256337, 114588, 267620, 58492, 132468, 102261, 37449, 112835, 68771,
    173546, 48829, 30482, 192012, 112871, 111326, 68788, 232926, 213820, 207517, 67166, 122552,
    266977, 101345, 111357, 253097, 123171, 166954, 215935, 43668, 230139, 114824, 77691, 84361,
    272486, 67306, 32552, 172745, 152277, 171708, 248749, 119294, 110347, 106826, 68435, 281501,
    68456, 3155, 128624, 58621, 262731, 145589, 247657, 100001, 24195, 4297, 224490, 210152,
    32139, 349306, 192433, 360117, 327581, 258121, 303889, 216239, 300428, 278898, 148432, 184716,
    163173, 107097, 285459, 178021, 341640, 204130, 271398, 16165, 178085, 257713, 343106, 253808,
    216627, 164120, 347234, 318768, 107496, 26106, 278487, 333859, 287614, 70498, 332600, 248839,
    134355, 339377, 257488, 59308, 204401, 341518, 26297, 273509, 45028, 341549, 290584, 6759,
    323090, 182385, 140382, 259564, 232236, 360134, 320975, 244928, 212694, 134421, 343259,
    288079, 323122, 290457, 338784, 285920, 182456, 91311, 72362, 86166, 143684, 230233, 248055,
    348161, 273825, 332900, 7598, 349574, 152815, 60242, 218669, 351311, 151138, 315949, 326226,
    20401]
private theorem eq9c0 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) c9c0 =
  m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [189811, 188231, 286552, 326968, 313537, 260422, 360106, 264824, 342984, 328127, 117328, 260454,
    255460, 102107, 288743, 352686, 356231, 325470, 277835, 74880, 286673, 176206, 50155, 360158,
    296353, 277908, 188437, 344763, 345459, 30898, 219313, 126758, 197237, 304915, 175336, 355302,
    314938, 342231, 143004, 22234, 310512, 113729]
private theorem eq9c450 : m9c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) (c9c0 ++
  c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [37177, 219406, 110, 9074, 104168, 75500, 100653, 50718, 75694, 37316, 22813, 63197, 256856,
    235925, 9958, 10396, 219463, 129925, 22550, 104558, 164622, 37340, 111114, 127245, 281735,
    265792, 76805, 34362, 22687, 111885, 75907, 419, 9519, 77178, 154156, 101095, 159020, 38759,
    266021, 294834, 65596, 195437, 161759, 48307, 136684, 104943, 28036, 222017, 98514, 91012,
    51115, 135069, 91772, 64026, 56030, 64301, 243255, 98771, 219975, 49695, 121218, 176503,
    12543, 92978, 240832, 153787, 110217, 37467, 78587, 172839, 105682, 106666, 171663, 177471,
    93430, 24248, 14181, 251214, 338184, 184397, 335234, 315396, 20656, 62443, 310838, 200023,
    111811, 200043, 182933, 129297, 49845, 310736]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [126991, 83082, 9074, 110, 104168, 75500, 75694, 83117, 136891, 37316, 22687, 63197, 22813,
    85349, 27688, 63218, 75651, 22598, 22550, 158888, 219463, 40305, 235924, 35281, 10836, 131375,
    207006, 265792, 120607, 10924, 120161, 127245, 29866, 48307, 154156, 222017, 159020, 221786,
    64736, 109669, 109686, 197666, 173083, 64266, 34362, 146915, 232970, 127822, 75907, 34272,
    52917, 77178, 63767, 101095, 135069, 1046, 64026, 38759, 10981, 294834, 120262, 214252, 692,
    226108, 143072, 185276, 163124, 77315, 65780, 65596, 195437, 161759, 324888, 111885, 104943,
    98514, 23814, 23040, 249244, 56001, 41355, 111935, 219975, 206734, 185217, 41612, 134168,
    307391, 153300, 1939, 31761, 104756, 330892, 289240, 92912, 185959, 276215, 153787, 267558,
    159472, 77584, 198010, 166368, 191723, 110217, 58546, 42703, 24086, 214438, 303639, 266752,
    172839, 185406, 134678, 106666, 171663, 136786, 24248, 67589, 338184, 320720, 257145, 184397,
    360160, 315396, 206234, 338741, 273645, 187162, 88810, 341338, 262825, 79436, 250620, 196023,
    21131, 255440, 252526, 316097, 109152, 282798, 129297, 49845, 310736]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [80217, 219406, 22337, 9074, 110, 249192, 85349, 237, 63218, 75651, 10141, 9202, 129924, 76845,
    232009, 54363, 31417, 114071, 35281, 281735, 77178, 31306, 64026, 104558, 31445, 197666,
    226108, 55362, 63767, 159010, 64737, 250439, 164622, 64301, 163124, 111885, 34272, 86323,
    28036, 222017, 39139, 135069, 23245, 23472, 109669, 109686, 34488, 37344, 81194, 170620,
    134168, 164209, 127822, 195437, 122215, 43455, 324892, 119972, 27612, 104939, 91012, 56001,
    242214, 38758, 170397, 692, 111935, 335229, 243255, 54408, 41612, 307391, 38648, 64991,
    121228, 12033, 104756, 289240, 290850, 114491, 281802, 93095, 77584, 58546, 42729, 326548,
    256948, 185406, 134678, 271221, 115489, 225188, 84405, 121878, 166670, 136786, 128652, 284831,
    14168, 251214, 87742, 320410, 184397, 5518, 335234, 315396, 206234, 193288, 178809, 303310,
    193370, 310783, 319035, 341943, 338741, 319479, 273645, 301144, 280629, 300500, 79369, 72396,
    262825, 79436, 20610, 310838, 333673, 98271, 248895, 98305]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [221768, 102207, 80217, 219406, 75427, 22337, 9074, 57, 50718, 22687, 249192, 237, 129925, 9958,
    235925, 164622, 219463, 100653, 63218, 34882, 41048, 159010, 104558, 250439, 64301, 34272,
    136684, 120607, 135065, 31304, 91772, 76805, 64523, 76845, 181372, 120262, 12539, 195437,
    161759, 86323, 265792, 104939, 98514, 91012, 51115, 101095, 39139, 23245, 89343, 64484, 64737,
    114178, 243255, 98771, 134220, 215980, 38648, 64991, 109849, 162757, 240832, 153787, 145950,
    159472, 281796, 106095, 159236, 77584, 215846, 219900, 171663, 197039, 251214, 87742, 16090,
    216509, 335234, 315396, 190636, 178809, 71515, 20656, 310838]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [22, 75386, 50205, 80203, 49502, 164245, 9163, 127065, 27537, 219431, 27778, 235473, 109526,
    22578, 224047, 50810, 85371, 53969, 235924, 104141, 250, 269, 27707, 75665, 40324, 54916,
    224845, 29866, 75651, 50230, 158888, 225695, 113819, 38346, 53944, 224021, 9737, 145373, 489,
    35556, 100940, 111866, 50883, 98476, 83216, 91631, 270196, 91529, 102368, 279729, 53953, 861,
    104270, 247006, 215110, 1017, 28121, 104393, 103916, 23388, 56001, 86840, 236064, 103966,
    161216, 127384, 175563, 10924, 203624, 215203, 87109, 170210, 50328, 164529, 143072, 252462,
    224974, 10014, 91023, 89396, 203225, 23250, 237903, 1046, 1506, 224313, 127426, 76842, 89701,
    88682, 197666, 91654, 77178, 243013, 23702, 28433, 736, 82143, 27844, 49898, 231687, 82339,
    10276, 1178, 111126, 160542, 32178, 55852, 232147, 219932, 153579, 81057, 104923, 63767,
    111151, 100926, 164645, 23465, 83299, 159020, 31598, 52823, 219952, 34362, 89632, 37344,
    147202, 184664, 176373, 118921, 242231, 42032, 309678, 41569, 211973, 28902, 172849, 146588,
    327379, 236219, 250301, 131737, 2465, 101539, 247121, 128146, 130357, 136993, 28270, 43208,
    57908, 104690, 41746, 215368, 311888, 314804, 38875, 166252, 50655, 189104, 66758, 43289,
    237324, 14403, 279835, 236904, 68093, 237970, 161773, 289283, 253280, 121788, 28325, 24740,
    155981, 77636, 42853, 342084, 39066, 248735, 24755, 24781, 166518, 78680, 123246, 50028,
    190364, 91054, 80600, 65019, 159076, 90966, 114272, 248762, 41497, 12066, 117934, 104631,
    257356, 54075, 136640, 220014, 211045, 93615, 41612, 173735, 128042, 137344, 166709, 81212,
    128077, 146966, 83648, 163326, 1972, 56830, 230907, 76941, 92154, 170702, 77362, 51439, 2583,
    103548, 190203, 320080, 266066, 144177, 177204, 24429, 130469, 57849, 42185, 151973, 225109,
    24450, 275295, 252346, 64991, 42277, 43217, 53143, 241214, 166259, 243357, 51886, 258624,
    58690, 186197, 98927, 261914, 93726, 186226, 36305, 281802, 181755, 4497, 101268, 93095,
    138536, 34585, 156294, 66971, 66205, 249384, 154375, 275130, 110257, 166437, 106507, 24713,
    170477, 106538, 67151, 186289, 243720, 308889, 101353, 175602, 123086, 13822, 84334, 30498,
    123172, 32066, 341882, 242063, 85972, 185406, 28672, 42933, 122712, 243735, 156465, 110299,
    15500, 200973, 86477, 3134, 12893, 324892, 82300, 48373, 77220, 275338, 28847, 118023, 42094,
    12100, 215440, 266349, 98575, 38165, 65780, 234989, 53329, 261853, 81233, 155882, 11646, 3434,
    121019, 32251, 56508, 165452, 101174, 24553, 2746, 234932, 230915, 66863, 200244, 14549,
    198266, 3684, 110129, 243611, 58789, 185777, 223452, 54190, 223713, 66187, 156579, 238155,
    144414, 232182, 128561, 153201, 263474, 52105, 122616, 32481, 156614, 266752, 24848, 316394,
    166539, 225175, 12853, 285232, 15554, 261430, 272952, 100095, 185413, 59101, 251177, 77118,
    135391, 112507, 165230, 137697, 35761, 77397, 166169, 165438, 231775, 251686, 106088, 58279,
    266840, 123048, 138969, 266121, 24815, 166503, 105721, 201411, 105866, 271252, 311981, 267671,
    159889, 279899, 287405, 207769, 207781, 309604, 263551, 36570, 190419, 241792, 357340, 190434,
    342299, 213993, 204053, 325963, 309781, 49057, 211183, 253808, 184397, 206737, 161123, 263771,
    162861, 347234, 352479, 294766, 26086, 249713, 334747, 244435, 116621, 334794, 154661, 342338,
    113208, 360182, 154677, 300853, 298028, 202831, 360207, 294105, 256505, 193061, 355025,
    342363, 242065, 85773, 70427, 309020, 52667, 358415, 342114, 94689, 263969]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [16877, 50487, 342372, 331052, 322228, 70604, 107688, 5869, 90720, 268065, 326669, 6013, 87935,
    17176, 353086, 123457, 360208, 342462, 71287, 90757, 59569, 123489, 186964, 342478, 71334,
    143598, 289440, 345130, 228152, 329487, 341549, 71486, 167852, 220767, 132780, 71730, 318800,
    287960, 340556, 130656, 324258, 217447, 161486, 157800, 347292, 315629, 214558, 281932, 54735,
    275469, 95581, 134413, 349510, 134421, 285858, 45759, 319499, 281974, 124151, 157850, 134720,
    45802, 353788, 258257, 212708, 290519, 30679, 337671, 153689, 242085, 157966, 187162, 277027,
    72193, 220906, 124212, 320984, 189946, 95750, 88000, 124324, 306038, 45952, 88811, 18230,
    262825, 245170, 245190, 124407, 187276, 341364, 217752, 46165, 39879, 303720, 60164, 168446,
    323153, 274656, 7782, 326775, 273867, 60227, 18444, 359119, 356383, 269014, 231272, 310628,
    245561, 257319, 345218, 160291, 343387, 256724, 39896, 284483, 342568, 360233, 352396, 346363,
    230316, 358758, 18955, 86208, 343406, 248326, 280754, 326414, 355163, 306856, 324603, 26784,
    144203, 318508, 307316, 229051, 303042, 168888, 239512, 214343, 260127, 19595, 280928, 164174,
    179851, 128973, 125542, 213120, 125666, 332432, 52359, 288390, 336346, 145458, 245894, 360243,
    333135, 350313, 146394, 286400, 335925, 248441, 150977, 240944, 277497, 287159, 153672, 20100,
    142066, 342621, 326968, 262904, 328573, 40085, 108249, 294649, 264824, 208796, 246360, 188315,
    255408, 49821, 223509, 142398, 267247, 137111, 275623, 265984, 117450, 199759, 80031, 313637,
    180905, 108922, 279242, 47717, 21622, 307214, 360259, 304869, 321366, 329713, 27249, 213610,
    286661, 205560, 80054, 99482, 52469, 200013, 241952, 109151, 176227, 357318, 355881, 318857,
    27355, 256034, 21929, 195122, 281636, 339727, 360076, 325596, 342715, 22067, 129314, 117719,
    129354, 346647, 102509, 219384, 191580, 314483]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9068]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 4, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9068]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 4, -3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [88363, 261388, 40781, 90910, 37838, 22381, 52741, 37311, 75454, 48194, 80341, 22337, 54813,
    37266, 203529, 209081, 127119, 158851, 27522, 89240, 9370, 80282, 251506, 232095, 22713,
    40882, 99538, 214898, 48278, 127199, 235632, 49514, 83142, 172734, 169996, 40898, 267316,
    9959, 256863, 131599, 40305, 29912, 75928, 99577, 127076, 34784, 37241, 643, 63335, 35281,
    153119, 170187, 164206, 164371, 242839, 203200, 88414, 76121, 263231, 318454, 22963, 278672,
    117875, 225905, 158959, 261787, 185207, 34736, 80745, 51134, 55996, 41376, 127463, 111999,
    64064, 89092, 41369, 10453, 30048, 257582, 103829, 76554, 51104, 111953, 230679, 38511,
    104559, 63809, 76159, 164805, 252799, 282528, 261617, 102596, 120754, 83807, 86444, 1005,
    1143, 28156, 37902, 31304, 127999, 76359, 247059, 64624, 85900, 55859, 30205, 104574, 120548,
    165193, 159141, 251124, 215293, 247080, 12215, 288948, 56295, 121282, 281773, 120640, 176471,
    131908, 2513, 261294, 221976, 190239, 316371, 121980, 11369, 173832, 226902, 66835, 195445,
    177314, 243592, 267573, 253227, 106423, 210124, 106442, 220286, 232953, 294997, 67130, 165799,
    211694, 161723, 42897, 92447, 192059, 275360, 64002, 100812, 10202, 136905, 1613, 23689,
    248714, 145522, 10067, 80630, 48484, 185883, 36158, 162398, 161607, 128025, 241263, 236849,
    336660, 57078, 122852, 104680, 252840, 11255, 196759, 35966, 200862, 236176, 325552, 92839,
    48709, 103597, 88511, 197009, 196224, 37643, 201335, 98952, 58365, 129656, 38889, 276400,
    12705, 144728, 238136, 111326, 66990, 211360, 213820, 48834, 48848, 278607, 166467, 201473,
    118933, 115396, 211829, 24842, 84337, 67280, 101380, 132539, 156495, 190168, 154413, 81568,
    323066, 41989, 102553, 155989, 190183, 77836, 302608, 4313, 286938, 309632, 111216, 15868,
    296506, 148593, 99148, 319346, 5538, 291304, 360276, 208102, 193040, 257479, 116819, 216884,
    342862, 214635, 135445, 287169, 310931, 289068, 360301, 189482, 357771, 291813, 273567, 88617,
    343192, 183088, 45717, 283433, 239197, 217633, 280626, 172165, 360306, 174619, 303533, 250226,
    135937, 343632, 130911, 321872, 360332, 339076, 234725, 219118, 199792, 142503, 265051,
    260617, 353262, 175184, 201517, 142617, 47852]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, -3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9068]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, -5) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9068]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, -7) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35275, 27462, 30936, 9093, 214786, 249192, 75509, 40809, 119896, 80541, 114061, 158980, 185077,
    342884, 27425, 30976, 200882, 55890, 384, 56048, 10526, 127915, 164295, 101432, 127681, 56047,
    85545, 64092, 249211, 11016, 146867, 65104, 121322, 147266, 156651, 137142, 22911, 91847,
    38592, 64308, 55464, 175571, 64780, 92065, 36143, 154255, 28302, 287288, 51573, 265413, 42832,
    38124, 51633, 231217, 42966, 238308, 14114, 212030, 342827, 349104, 116569, 191430, 227929,
    151611, 255595, 318437, 255903]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, -7) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35275, 85349, 257565, 249192, 40809, 80541, 119896, 27612, 114061, 100686, 158980, 151918,
    265750, 27425, 30976, 137142, 31015, 55890, 64301, 384, 28036, 37606, 144856, 64092, 175571,
    11016, 252980, 111945, 100821, 85545, 191294, 55464, 146867, 127915, 156651, 76796, 22911,
    64188, 64780, 159052, 92065, 154255, 215633, 236108, 195326, 121322, 52805, 28302, 248921,
    52590, 87493, 289211, 265413, 32048, 42832, 51633, 138780, 203458, 204000, 342827, 139346,
    227588, 360339, 287741, 189333, 208343, 271555, 193370, 315567, 228493, 308037, 213520,
    180788, 151611, 255595, 318437, 255903, 341864]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, -5) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [88363, 29808, 22381, 37824, 75400, 22337, 80341, 37266, 75454, 54813, 127269, 131572, 127119,
    82090, 235654, 63335, 99538, 85349, 49514, 22550, 89240, 31050, 154024, 35281, 164393, 40305,
    256863, 75928, 144390, 64341, 23011, 219503, 170027, 104310, 23087, 158938, 261787, 164371,
    265750, 89092, 127199, 88414, 207006, 190045, 203603, 246964, 41376, 203200, 278672, 76554,
    37902, 64301, 76159, 103988, 23834, 144856, 191294, 27635, 86323, 28036, 111953, 55996,
    170397, 27612, 80745, 31306, 100821, 230679, 117875, 175571, 215145, 38511, 215160, 76359,
    127463, 23267, 120548, 232131, 32214, 222017, 127999, 247059, 83341, 248714, 89413, 219573,
    65120, 215293, 249443, 257582, 163124, 2513, 136690, 316371, 101213, 11369, 101737, 105328,
    85511, 101830, 283042, 24271, 56153, 235665, 76131, 165193, 104809, 302191, 260793, 166024,
    131892, 130410, 215633, 90024, 145865, 103829, 176483, 120803, 136237, 11255, 196755, 52807,
    317092, 173832, 240876, 51892, 325552, 121256, 29097, 37691, 93705, 197009, 243592, 58312,
    58389, 301692, 111326, 86444, 166467, 211829, 315157, 170891, 43699, 93399, 138321, 284635,
    190191, 43746, 136657, 4312, 11050, 48459, 226038, 282528, 203654, 36158, 162398, 120927,
    147467, 144900, 336660, 166219, 121952, 38863, 293965, 262673, 236244, 165537, 104756, 89016,
    43319, 103597, 196224, 191367, 122215, 243577, 247575, 176940, 101307, 110159, 58357, 156200,
    289211, 12705, 303790, 216203, 91120, 146028, 105538, 226480, 137875, 90309, 66257, 32048,
    177405, 67166, 67187, 42897, 84337, 132539, 271221, 305923, 138819, 78764, 160676, 41991,
    102553, 155989, 237339, 122840, 181845, 99792, 302608, 78795, 129717, 25044, 32137, 84431,
    286938, 43931, 113099, 204000, 111216, 15868, 296506, 15938, 78985, 195603, 16349, 157026,
    359728, 330467, 355528, 16570, 139787, 337826, 227588, 287614, 198677, 330538, 220566, 198736,
    81740, 329409, 272412, 135445, 258462, 254279, 287169, 271555, 84703, 6258, 354341, 193370,
    359040, 319479, 348762, 140481, 323694, 333268, 348783, 241844, 280626, 86607, 326750, 214646,
    150234, 79436, 217827, 346964, 74181, 286552, 20707, 360354, 272125, 330248, 142127, 310691,
    108256, 360010, 332311, 229796, 175184, 201517, 341864, 75178, 335159, 21962, 256077, 40737,
    279708, 98305, 63036, 113729, 98370, 337494, 109516]
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 4, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9068]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9068]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 8, -3) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [261388, 40781, 27442, 90910, 158851, 209081, 40882, 52741, 63218, 257565, 235632, 22713,
    214898, 137142, 249192, 35351, 172734, 211009, 203529, 34784, 80282, 164206, 225905, 119972,
    318454, 131585, 242839, 263231, 29912, 37241, 99577, 35628, 111999, 237930, 158959, 1005,
    89316, 28156, 219602, 38512, 154255, 252980, 120640, 64002, 51134, 136905, 145522, 247080,
    12215, 83807, 261294, 52590, 4015, 48848, 258578, 161723, 67336, 192059, 185207, 51104, 37606,
    120608, 64188, 85900, 159141, 119086, 76884, 102596, 80850, 236108, 161607, 56295, 57739,
    57078, 57152, 247563, 251077, 226902, 66835, 243807, 267573, 98952, 68069, 78446, 238136,
    211360, 278605, 282511, 118933, 165799, 211694, 43667, 172832, 285220, 53516, 13984, 203458,
    284649, 148593, 202804, 5538, 208102, 273251, 107561, 189333, 310931, 289068, 273567, 88617,
    239116, 283433, 228493, 239197, 217633, 308037, 187242, 142617, 255903]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [40781, 27442, 48201, 126991, 52741, 100776, 63218, 257565, 167, 34784, 22713, 30043, 214898,
    131707, 40882, 249192, 348, 249169, 54884, 317404, 86799, 242839, 276157, 40976, 242950,
    134921, 35609, 119972, 35351, 37660, 99577, 1113, 55728, 101104, 927, 35628, 41182, 29889,
    89316, 10668, 64049, 111999, 226120, 279012, 203458, 1351, 100812, 104939, 170292, 104490,
    64188, 23398, 159052, 104611, 92648, 39185, 134955, 88510, 222557, 146035, 51104, 39139,
    51134, 56036, 37622, 104402, 119086, 81099, 209984, 80840, 173714, 215623, 209237, 236108,
    56768, 87208, 121115, 130038, 112163, 297695, 247563, 66772, 251077, 243807, 105418, 181772,
    78446, 48829, 166402, 238136, 211360, 263092, 115396, 36451, 29306, 172832, 123209, 67336,
    252374, 53516, 67372, 93420, 165965, 204024, 139444, 182096, 349142, 287741, 348007, 273567,
    95445, 341297, 239122, 326707, 140567, 228493, 212846, 352087, 197237, 269899, 324815]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 8, -1) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [80203, 82031, 40287, 75454, 37824, 52741, 214786, 159, 155138, 129936, 75501, 127065, 49514,
    235473, 160448, 200150, 35308, 40324, 63267, 235632, 131572, 100776, 119884, 249192, 53944,
    34784, 35351, 214898, 89240, 127340, 214423, 164371, 37241, 111843, 261787, 35281, 127176,
    9617, 38410, 234826, 9578, 200186, 9585, 278686, 40305, 231709, 63676, 63709, 318454, 196772,
    40976, 246964, 64188, 85890, 222017, 1258, 242861, 224974, 76554, 91023, 260724, 51104, 64624,
    219588, 243013, 34441, 38364, 23834, 262543, 164529, 215094, 86933, 76478, 89316, 55852,
    23689, 265270, 145705, 249211, 214252, 64138, 232141, 38512, 64443, 303380, 120236, 181395,
    226120, 184881, 265280, 33699, 300127, 83613, 10526, 10163, 37606, 219700, 38511, 247059,
    38737, 226108, 38780, 91864, 118005, 111589, 51134, 55996, 41376, 89415, 175571, 89092,
    197636, 27844, 127999, 10453, 89701, 41309, 86688, 86023, 1341, 272809, 234873, 84061, 23250,
    197917, 51448, 196806, 267430, 258727, 147165, 161645, 293854, 92802, 275281, 122852, 207150,
    278833, 263353, 197464, 176441, 80818, 159052, 165193, 11156, 119086, 261809, 197716, 76884,
    93565, 184144, 154255, 242231, 102596, 77989, 104631, 42032, 215293, 266032, 80850, 206216,
    210106, 211045, 131802, 2412, 250291, 343846, 131852, 101539, 25200, 131932, 2028, 170702,
    48515, 241267, 13054, 261864, 130469, 137715, 230046, 191666, 220071, 54101, 166204, 43208,
    147761, 11369, 114256, 38863, 39338, 311902, 191643, 166254, 121984, 185348, 112205, 200862,
    278017, 341807, 240876, 51892, 35975, 241225, 165537, 81099, 32214, 49610, 41497, 36143,
    313004, 257356, 241658, 152738, 162398, 12215, 191619, 173735, 80900, 103829, 2499, 2513,
    83662, 121322, 209193, 262222, 65808, 249334, 132241, 155762, 87408, 121075, 87197, 104700,
    114379, 293965, 258628, 325552, 109866, 183633, 103608, 251077, 36305, 51513, 43463, 145977,
    48615, 195507, 129538, 52064, 112881, 112903, 122540, 145041, 123155, 270306, 29294, 242063,
    84337, 166503, 138780, 156497, 106741, 159628, 160676, 39697, 284649, 289226, 118479, 293217,
    209383, 81082, 37358, 92598, 104809, 101155, 155237, 215623, 236108, 137344, 82428, 38680,
    132329, 192130, 111195, 222392, 134004, 258759, 13273, 143334, 15297, 135193, 345590, 89016,
    247563, 103597, 203142, 14431, 197009, 211034, 248921, 200783, 66863, 15363, 216159, 106088,
    122262, 43447, 185723, 226927, 242377, 98739, 43829, 258703, 216023, 256337, 102261, 2950,
    223452, 129656, 153819, 88568, 148147, 238136, 131468, 211360, 110257, 226655, 191737, 340126,
    278605, 258578, 25784, 78613, 89843, 173605, 201396, 42980, 225795, 115472, 12870, 118414,
    285232, 53516, 203458, 99034, 40559, 30563, 37472, 67589, 56285, 153003, 135135, 119139,
    66646, 306180, 226804, 121619, 247491, 203241, 93693, 25600, 185968, 105248, 37669, 101664,
    226413, 290880, 105288, 294976, 42454, 78335, 138168, 243807, 312677, 220184, 13531, 262558,
    85680, 32437, 105473, 159549, 165640, 152172, 235836, 121720, 53180, 4655, 3930, 225143,
    253082, 106349, 112828, 303790, 66205, 225052, 138952, 154375, 4087, 232927, 279871, 213820,
    42825, 101353, 203710, 123097, 43667, 172832, 284885, 315183, 41960, 278859, 215940, 122755,
    200980, 90397, 138321, 39720, 102553, 155989, 190183, 237339, 145865, 242325, 275840, 206443,
    135036, 200921, 105155, 176556, 195453, 66143, 3714, 113869, 144543, 152144, 42617, 148104,
    13595, 106442, 265424, 67372, 186314, 139243, 186364, 279899, 113099, 204000, 222727, 311999,
    15868, 227234]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [296506, 115971, 350025, 349836, 360374, 285513, 325963, 113117, 190492, 216438, 210273, 297865,
    49770, 257265, 295284, 302091, 322103, 300725, 259097, 148684, 271394, 118554, 5234, 343095,
    225239, 343106, 52653, 294916, 29432, 340330, 256478, 287558, 224543, 263804, 347234, 5538,
    352479, 325991, 167301, 253874, 297976, 259289, 113185, 334747, 355530, 227458, 118981,
    329914, 313414, 208074, 360276, 216762, 208102, 52256, 253931, 263879, 360339, 101936, 360207,
    113955, 149207, 101964, 113225, 330538, 110684, 336482, 287741, 189333, 282914, 332565, 44537,
    342114, 348007, 50487, 220566, 157149, 211596, 330224, 331052, 5786, 254014, 318791, 356814,
    17085, 197091, 276735, 17140, 319221, 340187, 190619, 94966, 160133, 354325, 326014, 319020,
    289315, 320220, 123418, 336553, 129788, 140109, 146098, 244770, 206792, 271530, 309918,
    285808, 135445, 258462, 208343, 271555, 360208, 291756, 6268, 249793, 59630, 360390, 343127,
    71426, 86525, 310563, 273567, 193370, 157458, 71486, 326696, 167852, 123885, 178931, 360407,
    123920, 236943, 319479, 303151, 7131, 343192, 344530, 354406, 326122, 259703, 352370, 341956,
    346944, 347778, 270708, 285868, 343227, 343259, 72088, 354806, 343277, 317159, 30677, 239197,
    242085, 212733, 204726, 220885, 348032, 289103, 146255, 327331, 285982, 79350, 341854, 308037,
    270062, 187174, 187242, 85777, 79436, 46226, 292026, 301174, 217827, 158146, 163857, 268799,
    359428, 154835, 314927, 323775, 124631, 273887, 136347, 96074, 136841, 295801, 96190, 292206,
    343358, 358378, 235375, 325522, 315765, 125094, 282017, 342570, 296871, 358758, 360419, 86212,
    343406, 201374, 73025, 284952, 283804, 298606, 277212, 280771, 288258, 61290, 284794, 242543,
    312468, 284750, 96638, 172196, 206516, 357205, 299986, 199165, 305617, 278295, 250052, 239430,
    46749, 161209, 307316, 168929, 280897, 360447, 205057, 229059, 317072, 360454, 81959, 260152,
    8764, 288351, 339988, 141487, 302485, 169078, 353957, 194368, 240944, 47138, 284756, 20087,
    221135, 297088, 174924, 331768, 97237, 125959, 317874, 49270, 343483, 279099, 169264, 136434,
    337375, 347352, 237006, 8951, 214752, 73755, 73800, 248462, 300165, 338964, 151126, 334164,
    205314, 300179, 73949, 180268, 73970, 133232, 188016, 343560, 316297, 111761, 108058, 294634,
    246258, 270859, 338460, 20573, 304770, 310336, 342621, 327251, 274335, 343576, 272125, 142127,
    200670, 358913, 241562, 342984, 208798, 266732, 342065, 182828, 199515, 117328, 296230, 85820,
    169424, 281246, 142262, 218916, 131305, 328513, 119459, 327857, 172464, 234642, 324433,
    327054, 142398, 267247, 346176, 137094, 137119, 126580, 224168, 135981, 255595, 250731,
    318437, 343656, 313637, 265033, 130952, 279242, 47717, 260617, 313552, 136054, 74748, 307220,
    142568, 342184, 279257, 292945, 169572, 316322, 229798, 175184, 343665, 27296, 246658, 252526,
    40701, 342003, 313340, 293551, 321949, 255903, 333300, 109208, 169753, 336085, 103725, 246771,
    33465, 40222, 256077, 209017, 129840, 248653, 75218, 279708, 278478, 136104, 142921, 117739,
    129354, 109410, 246860, 346645, 143004, 22189, 229951, 169938, 113729, 109516]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [88363, 88375, 40781, 22296, 54813, 22381, 22337, 49502, 50718, 80341, 164245, 27537, 219429,
    109526, 269, 50810, 27778, 158888, 224047, 85349, 100686, 63218, 127265, 22535, 215, 31050,
    219414, 151918, 104146, 91518, 63335, 22749, 154024, 207006, 100930, 91575, 33598, 256863,
    219503, 164393, 203200, 88414, 111866, 55063, 27612, 50883, 224845, 225695, 83216, 31239,
    215055, 56153, 55198, 77178, 219677, 236064, 111999, 30335, 143072, 23087, 56001, 170397,
    109686, 23567, 50328, 252462, 76359, 861, 154051, 191294, 9202, 119972, 54363, 83211, 104923,
    103916, 64301, 190045, 692, 235654, 84065, 144856, 109669, 100812, 36119, 104939, 37902,
    31304, 159010, 111953, 219932, 56036, 263231, 35736, 104611, 28850, 134921, 215145, 100926,
    23267, 88680, 184664, 102825, 104648, 41663, 121952, 39139, 104490, 232147, 235667, 248714,
    76842, 226038, 287258, 302191, 84104, 314651, 130410, 56295, 128042, 252980, 33750, 38819,
    130357, 52805, 317092, 173832, 78446, 170796, 216203, 166437, 83299, 86323, 63767, 83341,
    127698, 65019, 164793, 65050, 161268, 113852, 48484, 159076, 226256, 11538, 128025, 120927,
    90024, 224860, 57739, 176483, 207234, 120803, 39315, 243357, 53420, 101737, 163601, 243592,
    110159, 132419, 166872, 4015, 130015, 301692, 111326, 226480, 238155, 122495, 67166, 282511,
    186289, 243720, 67187, 192038, 211829, 156423, 315157, 67280, 143406, 122712, 67336, 177177,
    106824, 272952, 92500, 99792, 58661, 77933, 80745, 31445, 282528, 238016, 82560, 215633,
    185518, 131737, 248774, 162529, 166219, 252346, 64991, 258609, 43319, 186226, 231775, 196224,
    281802, 191367, 145961, 247575, 58808, 15435, 112718, 68544, 106169, 253037, 32415, 13459,
    215832, 67868, 33773, 132061, 58958, 67991, 152196, 253056, 122375, 176984, 57510, 12705,
    144728, 290696, 105538, 253436, 166402, 144414, 303823, 266121, 90309, 166939, 263092, 52105,
    131229, 266977, 36438, 156614, 30498, 248721, 24755, 341882, 316394, 325573, 78680, 123246,
    15500, 171685, 85511, 220377, 84405, 24971, 305279, 100087, 105866, 207365, 186114, 24210,
    135391, 324892, 32137, 43929, 190385, 111216, 275176, 53540, 69907, 90609, 271453, 244312,
    139590, 16349, 202804, 184397, 227452, 319378, 257467, 16570, 287614, 202831, 44522, 238797,
    297296, 190518, 103083, 190539, 353046, 5869, 268065, 254039, 143517, 71203, 71287, 308728,
    186964, 45028, 132762, 341549, 312318, 287890, 236715, 140481, 315629, 71994, 283433, 228493,
    18096, 220906, 284303, 343778, 187197, 18190, 72396, 306038, 150234, 160254, 213950, 26618,
    245221, 341364, 321583, 298577, 267298, 213499, 335127, 213520, 130911, 126619, 322713,
    214578, 315021, 224811, 108954, 21642, 307214, 288917, 80054, 52469, 29699, 265154, 322814,
    335159, 301594, 143992, 21962, 339727, 344988, 299400, 339755, 126937, 102509, 63036, 231997,
    293148, 314483]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 4, -1) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29808, 27442, 48201, 75400, 22578, 80282, 131707, 250, 167, 53983, 119859, 163378, 48168,
    314617, 242950, 41292, 64341, 30043, 99577, 279012, 38346, 270196, 131585, 98476, 103988,
    23702, 48262, 158938, 144390, 10668, 28080, 64608, 41182, 31417, 114071, 102368, 224021, 1021,
    203573, 85545, 243042, 170210, 34272, 160915, 55728, 222230, 127463, 54027, 103966, 23167,
    41121, 50920, 165178, 238283, 92648, 36158, 249443, 317404, 24271, 49898, 48459, 1046, 100821,
    23388, 111151, 82374, 104402, 120181, 275338, 34362, 155231, 147202, 41569, 3351, 220014,
    207179, 41612, 87208, 316371, 258554, 52063, 166467, 77636, 39066, 161723, 101830, 165965,
    1351, 91654, 111559, 170292, 91054, 63957, 257070, 28433, 219573, 23281, 35628, 80600, 166024,
    146915, 172849, 146588, 308654, 266349, 166711, 81212, 1972, 207120, 134955, 43217, 130038,
    192284, 37707, 243577, 192323, 58279, 58357, 58389, 24595, 106234, 101784, 66932, 68023,
    289211, 359017, 32048, 146035, 170891, 176679, 123209, 185406, 243735, 288982, 190341, 166611,
    15508, 41991, 121878, 105824, 99054, 207769, 357340, 343056, 258244, 253724, 110523, 302240,
    237662, 182096, 154661, 244461, 198677, 291413, 94689, 341165, 322228, 70604, 329409, 300389,
    342203, 178922, 123664, 318800, 341297, 134421, 140567, 333268, 168243, 86607, 326750, 278324,
    307114, 108596, 47559, 286661, 201517, 276133, 98271, 311023, 85239, 337494]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, -1) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75386, 261388, 27425, 158851, 40809, 9177, 37266, 53983, 158873, 90910, 127119, 127076, 114061,
    232095, 99538, 22578, 242839, 119896, 384, 80282, 203529, 75748, 270196, 41292, 163378,
    111945, 158959, 98538, 23702, 11016, 41182, 131585, 185207, 64092, 134195, 28080, 30976,
    83142, 83185, 1021, 28156, 170508, 64308, 170210, 251609, 214017, 41569, 120640, 98441, 38346,
    102368, 91654, 49898, 54045, 86840, 55859, 111151, 225905, 103966, 175563, 36158, 220014,
    288948, 289211, 249384, 192059, 34272, 203225, 24297, 127426, 100821, 91054, 160542, 1506,
    127463, 28433, 80600, 64780, 159141, 34362, 261617, 147202, 51399, 51211, 172849, 166709,
    120656, 87051, 232029, 57145, 121536, 314804, 176940, 185777, 106538, 232953, 153201, 127913,
    32048, 166467, 165799, 13822, 161723, 166518, 185406, 101380, 86477, 15508, 261430, 41991,
    284635, 290417, 207769, 139346, 309781, 157026, 161123, 162861, 154661, 273251, 360182,
    244461, 154677, 107561, 94689, 322228, 70604, 329409, 310931, 88617, 268318, 318800, 347292,
    341297, 319499, 157850, 280626, 233853, 223509, 201517, 142617]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, -3) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38, 261388, 158851, 53983, 35275, 29850, 158873, 40809, 127053, 75509, 114061, 251506, 119859,
    119896, 232095, 388, 219480, 314617, 90910, 113752, 80282, 232481, 33556, 100735, 75748,
    109587, 163378, 203573, 109579, 48274, 164295, 48307, 114071, 23702, 75651, 224021, 185207,
    10668, 11007, 85545, 164487, 98441, 1021, 251609, 134157, 98538, 170508, 64092, 120181, 64608,
    131204, 127119, 54045, 231687, 55859, 111151, 76056, 144689, 65032, 165178, 34362, 309678,
    4365, 36158, 120640, 232953, 127913, 15508, 1030, 24297, 55610, 160542, 38758, 257070, 117885,
    127463, 10067, 64780, 65065, 159141, 184627, 275338, 261617, 147202, 51399, 51211, 340406,
    66501, 166709, 120656, 232029, 57134, 57145, 121536, 4467, 37707, 192307, 110129, 93193,
    101784, 41838, 68655, 106538, 263475, 3081, 24740, 221646, 41991, 15787, 302497, 309632,
    216348, 177912, 139471, 113122, 313081, 299568, 110523, 257718, 278781, 195585, 116510,
    359783, 291304, 195618, 70596, 329409, 216980, 6013, 88617, 217738, 307114, 223509, 277752,
    274404, 347583]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, -3) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38, 27442, 22392, 48201, 214852, 251506, 80282, 131707, 167, 119896, 35512, 232095, 114061,
    119859, 75748, 113752, 384, 314619, 242950, 109587, 279012, 48168, 100735, 270196, 265236,
    33556, 163378, 109577, 48262, 114071, 40459, 10668, 64092, 120181, 48274, 102368, 54045,
    170292, 232377, 10202, 134157, 203573, 4365, 220014, 249442, 34272, 63453, 10424, 55728,
    222230, 219573, 82374, 109758, 165178, 155231, 154211, 57145, 258554, 57953, 68023, 289211,
    106373, 15508, 101830, 160915, 320521, 32163, 1030, 23821, 48459, 63957, 38758, 31342, 23281,
    64780, 65032, 65065, 51399, 114298, 81194, 120640, 120656, 65486, 41703, 232029, 121115,
    76986, 43217, 136601, 42416, 191385, 4467, 37707, 192323, 103620, 295092, 101784, 307494,
    138703, 68655, 231815, 131204, 127667, 53221, 221646, 105824, 166670, 101846, 357340, 139471,
    343056, 313081, 258244, 317535, 238595, 198496, 195585, 302240, 161123, 116532, 291270,
    359783, 195618, 237662, 248839, 216980, 228095, 123664, 354384, 210496, 17900, 341297, 343867,
    352686, 74602, 308489, 133355, 126407, 180779, 52419, 199704, 180788, 126732, 126758, 311023,
    85239, 297281]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88363, 35275, 88375, 261388, 40781, 27425, 54813, 22337, 22381, 37266, 158851, 80341, 164245,
    90910, 27537, 219429, 40809, 109526, 99538, 83142, 50810, 75509, 127265, 224047, 136883,
    80282, 53983, 119859, 48274, 219480, 219414, 232095, 251506, 151918, 114061, 111945, 203529,
    91518, 163378, 109579, 158980, 91575, 119896, 225687, 384, 77178, 127119, 98441, 38346, 83216,
    214977, 224021, 314617, 170187, 246922, 256863, 158959, 131585, 109587, 88414, 173129, 185207,
    30976, 146674, 215055, 129438, 55198, 111866, 23702, 75748, 55051, 164295, 75651, 50883,
    127463, 54570, 83211, 64308, 127384, 11016, 134203, 250943, 252462, 75647, 56001, 98538,
    160542, 170508, 225905, 50328, 63335, 33598, 104923, 76359, 63809, 117885, 38592, 11007,
    64301, 111999, 41182, 170210, 104141, 1021, 56153, 76796, 104559, 30048, 85545, 263231, 37286,
    175563, 240201, 23567, 63389, 91654, 235667, 1506, 30205, 55890, 164206, 861, 190045, 64092,
    40472, 64608, 203225, 24297, 251609, 49898, 54045, 55859, 76121, 31598, 41121, 159141, 82531,
    315114, 118025, 117934, 171063, 309678, 185883, 77290, 36158, 207178, 252980, 23821, 31304,
    98579, 28406, 10202, 86840, 1613, 88928, 111151, 248714, 76842, 146867, 65019, 213724, 137614,
    184627, 275338, 282528, 89740, 51399, 51211, 28847, 247080, 172849, 120640, 131908, 336660,
    232029, 11255, 190239, 52805, 317092, 127794, 231215, 173832, 214033, 186226, 243592, 224096,
    253227, 249384, 238155, 144414, 232953, 127913, 42832, 165799, 13822, 211694, 161723, 156651,
    192059, 200973, 77747, 15508, 83297, 37902, 22911, 104490, 120608, 226038, 64780, 48484,
    159076, 92065, 261617, 184664, 251124, 4365, 11546, 166709, 303407, 120656, 83807, 147266,
    247121, 25341, 252840, 78219, 130357, 28270, 316371, 28302, 101064, 243357, 121256, 241619,
    132318, 185959, 101645, 105217, 144995, 105277, 12638, 2746, 89776, 226902, 52590, 43350,
    191367, 176940, 93195, 226449, 41838, 132068, 58503, 67991, 215880, 313358, 148066, 253056,
    68655, 176984, 4015, 12705, 144728, 293979, 111326, 115378, 265413, 24713, 106538, 48834,
    67130, 166939, 282511, 166467, 122616, 186289, 243720, 30498, 211829, 24815, 341882, 316394,
    67280, 101380, 132539, 248792, 123246, 172745, 81568, 3134, 29407, 41991, 284635, 272952,
    24971, 305279, 77836, 99796, 105866, 186114, 302497, 209436, 237365, 233247, 154562, 69674,
    178063, 192715, 327639, 343908, 209479, 110531, 278781, 195585, 309781, 16349, 157026, 184397,
    227452, 26086, 201820, 291304, 154661, 273251, 360182, 341100, 107561, 116819, 329409, 321555,
    71203, 310931, 289602, 140481, 347292, 322440, 217633, 72201, 220904, 172165, 360306, 217738,
    213953, 168446, 277644, 62013, 218650, 199300, 208742, 108721, 223509, 275623, 130911, 151611,
    315021, 108958, 237158, 246649, 142617, 80054, 29699]
private theorem eq33 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75386, 22, 50718, 37311, 27612, 269, 100686, 242839, 31239, 153119, 270196, 100940, 119972,
    203200, 144856, 158888, 22578, 102368, 1005, 1143, 232147, 34362, 104611, 100391, 314804,
    88511, 185777, 289211, 230720, 166518, 104445, 63767, 236702, 127426, 41369, 91054, 83341,
    219932, 80600, 113852, 220014, 211973, 56768, 128042, 266349, 104680, 231775, 66835, 247575,
    78446, 263092, 123129, 67336, 94055, 261430, 139346, 162861, 268006, 342862, 94689, 209608,
    315567, 318800, 214558, 319499, 228493, 124151, 280626, 321872, 52469]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [75386, 27462, 30928, 22, 34190, 37311, 75460, 127131, 209081, 224845, 35502, 9486, 75928,
    242839, 237278, 342884, 172734, 200882, 104574, 102368, 153119, 146690, 297192, 1005, 100391,
    66238, 166518, 114872, 203200, 101432, 28156, 236702, 41369, 48373, 232147, 56047, 55464,
    80600, 34362, 87387, 128042, 120916, 176471, 314804, 14453, 177314, 66971, 222486, 51573,
    249323, 232182, 220286, 3081, 36456, 92447, 190168, 261430, 14059, 53535, 212030, 99148,
    342862, 318800, 321872]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75386, 27462, 30928, 22, 80217, 94, 34190, 75460, 29838, 37311, 29850, 127131, 100686, 9486,
    31239, 242839, 242683, 200882, 152991, 119972, 63415, 146690, 232481, 158873, 55063, 153119,
    1030, 84065, 83341, 104611, 66238, 114872, 86263, 41088, 1005, 134921, 101432, 236702, 55610,
    41369, 48373, 55656, 103458, 41416, 80600, 82514, 1762, 11529, 56768, 231502, 226416, 222486,
    51573, 263092, 36456, 177657, 210147, 160985, 99148, 360472, 123664, 268318, 206879]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [27462, 30928, 22296, 50718, 75460, 152991, 29850, 113752, 127131, 269, 100686, 27612, 242683,
    27778, 104146, 200882, 114071, 31239, 154051, 164487, 100735, 164393, 109677, 232481, 158888,
    158873, 119972, 203200, 134921, 101432, 1030, 84065, 232147, 219677, 203573, 104611, 302191,
    100391, 41663, 55063, 41088, 55962, 55610, 41369, 83341, 41292, 120181, 41416, 65032, 121115,
    57134, 67868, 215901, 3081, 263092, 138748, 92447, 78680, 122786, 242404, 90609, 257718,
    139590, 195618, 84573, 209608, 123664, 268318, 354910, 206879, 74529, 126619, 274404, 142490,
    307214, 357821]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [38, 88363, 261388, 40781, 22296, 35275, 27462, 30928, 29838, 54813, 75460, 22337, 22381, 22392,
    34190, 29850, 158851, 80341, 40809, 127053, 90910, 127131, 127265, 113752, 232481, 75509,
    251506, 48274, 232095, 219480, 163378, 91518, 109579, 203529, 384, 176289, 252535, 54570,
    282384, 109587, 100735, 158980, 314617, 27778, 83123, 55063, 164295, 48315, 75651, 224021,
    33556, 103387, 119972, 23567, 55518, 23099, 23702, 203573, 164487, 316190, 75732, 55051,
    31239, 185077, 11007, 85545, 111999, 297608, 213699, 33667, 76056, 103957, 120515, 54983,
    101432, 251609, 38758, 48369, 127463, 38592, 55890, 114091, 64092, 241053, 120181, 41088,
    32173, 24297, 170997, 111953, 83341, 170508, 261617, 176458, 28847, 28854, 144415, 134921,
    55962, 1030, 23821, 55610, 120580, 55859, 127698, 41416, 92061, 51399, 51211, 4365, 92672,
    120943, 183059, 120640, 120656, 247121, 127794, 93133, 148279, 210203, 138639, 144732, 131204,
    86446, 232953, 127913, 263475, 100859, 31304, 22911, 222230, 164678, 55656, 153579, 30048,
    31598, 88928, 31445, 248714, 76842, 226040, 10067, 64780, 213724, 66465, 114298, 102825,
    185883, 166699, 252980, 99998, 41663, 207234, 147266, 87051, 130357, 190239, 52805, 197451,
    317098, 57134, 57145, 28302, 173832, 121256, 102673, 53420, 284523, 132318, 84162, 58017,
    290811, 276214, 147862, 36277, 352707, 192307, 163601, 138554, 110129, 87515, 101784, 93860,
    93887, 119210, 154321, 209330, 41838, 112772, 222486, 293979, 215906, 253315, 115378, 265413,
    220259, 3081, 263092, 84405, 272952, 24971, 58645, 77933, 43082, 302497, 148587, 240496,
    160985, 227283, 113122, 328782, 212068, 263692, 209479, 257718, 195585, 167160, 244312,
    359411, 273188, 110568, 183987, 5492, 227452, 319378, 359783, 208060, 350081, 195618, 298088,
    36693, 216980, 6013, 29475, 251295, 299677, 340340, 95141, 308728, 123664, 297597, 168446,
    168463, 206879, 108721, 332813, 151611, 274404, 322713, 347583, 359666, 237158, 353262]
private theorem eq38 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 4, -3) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50718, 257022, 88375, 219429, 100686, 27612, 53983, 269, 104146, 151918, 258485, 127119, 33598,
    215055, 109669, 164245, 200882, 127384, 215, 1021, 30976, 63335, 76796, 231687, 84065, 76121,
    219677, 64608, 67934, 67166, 158888, 203225, 104490, 98538, 63809, 88680, 65019, 302191,
    171063, 77290, 11330, 53136, 314803, 68544, 138641, 215903, 253056, 24713, 106538, 266977,
    160700, 139566, 69907, 116532, 16570, 214511, 47534, 130911, 277752, 108958]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, -5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27425, 50718, 94, 88375, 37266, 219429, 63291, 136883, 53983, 318938, 127119, 83216, 215055,
    63335, 226063, 200882, 127384, 158959, 1021, 76121, 49898, 76796, 231384, 55489, 253227,
    249384, 30984, 203225, 41369, 104490, 84065, 98538, 219927, 235667, 103458, 164206, 37286,
    65019, 336660, 53136, 224096, 263382, 176984, 24713, 166939, 41991, 332860, 271233, 110531,
    297890, 347292, 250699, 130911, 108958]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, -7) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [50718, 257022, 94, 164231, 184142, 175644, 258485, 9905, 318938, 83216, 226063, 31809, 63335,
    52760, 200882, 77165, 76121, 113774, 80263, 229958, 76796, 1613, 819, 164206, 196600, 231388,
    55489, 67934, 253227, 30984, 27578, 203225, 98538, 219927, 76383, 103458, 37286, 154168,
    173359, 65217, 185513, 127632, 11330, 53136, 314803, 31986, 68522, 34566, 263382, 206467,
    24713, 41902, 271233, 139537, 139566, 84501, 307771, 116532, 316477, 300572, 214563, 47534,
    130911, 108958]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, -7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63105, 50718, 257022, 94, 219429, 269, 104146, 175644, 144819, 109669, 237269, 209107, 215077,
    170072, 113774, 215, 63453, 52760, 229958, 63767, 76796, 104490, 84065, 23398, 219677, 144689,
    67934, 30984, 100821, 231384, 302191, 77290, 340406, 185513, 127632, 53136, 314803, 105347,
    34566, 42568, 138641, 266977, 192605, 177941, 360495, 139566, 5482, 116532, 16570, 16582,
    214511, 316477, 214563, 47534, 267298, 130911, 108958]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, -5) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 257022, 22296, 22381, 22337, 29850, 22392, 50718, 103799, 90910, 48147, 127265, 33556,
    232481, 164245, 100686, 113752, 151918, 27707, 251506, 269, 127053, 33616, 119836, 388,
    127167, 22535, 215, 75748, 232095, 109577, 48274, 27612, 35512, 163378, 144823, 167, 100735,
    85349, 34841, 203529, 119972, 104146, 9202, 55063, 119896, 114061, 232009, 230827, 242950,
    222161, 265236, 109587, 114071, 120158, 143064, 54045, 104542, 203573, 229958, 111889, 23307,
    314636, 64467, 31239, 467, 36119, 32163, 23821, 144854, 219677, 111999, 120468, 63453, 144689,
    64092, 692, 206073, 10964, 170072, 54983, 49540, 80745, 10424, 1030, 104490, 23281, 120181,
    120515, 55518, 23099, 232377, 41088, 31304, 84065, 1093, 170393, 109669, 109758, 196742,
    91830, 316190, 29936, 75732, 31276, 24297, 10202, 127698, 10497, 275118, 134921, 104421,
    38758, 55656, 64047, 31445, 10067, 89148, 89933, 35736, 249442, 290829, 196785, 63767, 55610,
    50278, 222230, 83341, 48369, 88680, 155612, 92061, 282528, 104611, 87150, 81194, 252980,
    43160, 152006, 65982, 78194, 232029, 11330, 57134, 57145, 163601, 138554, 58808, 112718,
    93193, 87321, 170796, 251152, 15508, 99792, 160700, 115013, 100821, 134157, 87098, 65032,
    165178, 65065, 161268, 113852, 49679, 261617, 114298, 92643, 104648, 160633, 222339, 128042,
    90024, 224860, 120654, 121338, 146594, 261731, 162678, 2616, 137521, 163538, 155905, 247121,
    33748, 87247, 52805, 121115, 136601, 215368, 42416, 122202, 37683, 15330, 198236, 4467, 37707,
    4527, 105328, 128356, 243592, 148279, 87515, 223426, 101784, 93860, 226449, 67934, 205687,
    132449, 209330, 224980, 253056, 290666, 13611, 52854, 130015, 13651, 216203, 3081, 297675,
    221646, 81568, 121876, 92500, 32137, 55859, 37585, 41416, 64780, 11178, 160614, 184664, 51399,
    226256, 287258, 302191, 50338, 340406, 128002, 183059, 120656, 303265, 99998, 251715, 25248,
    224408, 252346, 165472, 197451, 285189, 87461, 111658, 191872, 250488, 100047, 58017, 115063,
    256289, 31925, 176531, 12591, 276214, 295127, 274504, 192154, 155945, 66788, 237187, 191385,
    101737, 105347, 110129, 266821, 32415, 13459, 258804, 88744, 262691, 154321, 121694, 132061,
    132474, 86104, 154342, 152196, 112772, 105493, 112852, 290696, 166410, 115378, 131204, 303823,
    66257, 263475, 122495, 144569, 131229, 53221, 52118, 266977, 13969, 106826, 25921, 143436,
    159290, 220377, 84405, 272952, 100095, 32144, 324673, 77933, 333752, 253574, 302497, 190385,
    216348, 357340, 360495, 113122, 275176, 328782, 206654, 84466, 313081, 253705, 238595, 299568,
    308944, 90609, 69923, 113178, 346266, 202804, 116510, 116532, 291270, 359783, 257171, 16570,
    16582, 214511, 100173, 44614, 26165, 59349, 285722, 341207, 223931, 29475, 251295, 295547,
    228095, 308728, 186960, 359334, 251376, 210496, 160254, 213950, 268595, 26618, 341370, 323753,
    60338, 338837, 152534, 79545, 18726, 96271, 269098, 290342, 254828, 130710, 174672, 309286,
    46597, 205006, 155133, 19369, 172241, 182594, 179794, 258467, 322603, 360510, 292340, 282317,
    218801, 274345, 20761, 344193, 310691, 292793, 352778, 20827, 274745, 199624, 279228, 74529,
    308510, 213516, 130911, 199704, 322713, 264973, 288882, 329713, 98190, 126758, 256090, 40736,
    339727, 311023, 85239, 118878, 297281, 188579, 293148]
private theorem eq43 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 4, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [221768, 88363, 40781, 9074, 63105, 27442, 31050, 27596, 54813, 80341, 63218, 131707, 226056,
    104107, 214880, 314619, 33598, 146709, 10668, 219429, 50810, 246954, 209107, 80767, 1128,
    170292, 23567, 34272, 91518, 83211, 320521, 104939, 40459, 243255, 127716, 111326, 55198,
    100812, 160915, 103916, 111953, 76359, 31342, 219932, 219573, 82374, 92580, 81118, 155231,
    92672, 65741, 171129, 127762, 130357, 296890, 53420, 200337, 128195, 105123, 192323, 145961,
    148298, 295105, 33773, 68023, 106373, 144728, 206472, 67166, 111216, 53540, 317535, 69907,
    302240, 287539, 26257, 59637, 45028, 344554, 267298, 213520, 108954, 288917]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [88363, 35275, 261388, 40781, 88375, 75460, 158851, 80341, 54813, 40809, 219429, 80282, 75509,
    219480, 119859, 314619, 215055, 213699, 63218, 33598, 103957, 127131, 83211, 11007, 23567,
    63335, 75651, 251609, 164295, 48307, 55198, 33667, 92672, 86446, 127913, 104445, 22911,
    111953, 170292, 76359, 31342, 76056, 65019, 164793, 159141, 184627, 92580, 51211, 102825,
    185883, 65741, 166699, 57715, 166709, 100391, 127762, 130357, 127794, 53420, 192307, 145961,
    93133, 68544, 67868, 41838, 12705, 144732, 67166, 24971, 177912, 317535, 69907, 257718,
    244312, 359411, 319378, 17177, 71994, 217738, 267298, 108721, 213520, 126619, 274404, 347583,
    108954, 359666]
private theorem eq45 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, -3) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [88363, 35275, 261388, 40781, 30928, 63105, 27596, 34190, 54813, 29838, 40809, 164231, 80341,
    75509, 9373, 49593, 219480, 55100, 170997, 54570, 226017, 213699, 127131, 41611, 83123, 48315,
    75651, 314619, 215077, 104923, 100859, 33667, 11007, 91514, 164295, 209107, 320521, 104445,
    109688, 202471, 86446, 127913, 80767, 55962, 23349, 111953, 164678, 100866, 23398, 196600,
    102825, 185883, 77290, 92672, 166699, 147266, 11808, 127794, 296890, 93660, 128195, 25568,
    237778, 186226, 192307, 93133, 93887, 41838, 144732, 225156, 53187, 253353, 33787, 15148,
    4955, 111216, 139566, 317535, 359411, 287539, 319378, 95141, 214563, 267298, 108721, 332813,
    347583, 108958, 359666]
private theorem eq46 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221768, 34145, 40781, 246881, 27442, 63105, 27596, 248680, 214880, 164231, 29838, 22422, 83123,
    246954, 191, 63218, 34882, 49593, 54845, 75509, 9373, 226056, 215077, 50810, 131707, 130258,
    80249, 34272, 1128, 209107, 241974, 55198, 104939, 113804, 129469, 82382, 104107, 54570,
    91514, 83211, 320521, 170997, 111559, 76686, 41611, 175648, 197920, 4677, 53187, 216080,
    104923, 160915, 80767, 252663, 23349, 40459, 76037, 164678, 31342, 104558, 23398, 154211,
    92672, 247331, 128195, 93133, 295105, 207490, 106373, 4047, 144728, 24689, 293979, 33787,
    173891, 53540, 317535, 357997, 190636, 204451, 59637, 224285, 269111, 228852, 205076, 360524,
    214563, 242632, 267298, 126407, 213520, 108958, 359664, 113550]
private theorem eq47 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, -1) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [27442, 34145, 50205, 22337, 52741, 164245, 48201, 215, 85349, 63218, 237, 50810, 159, 232009,
    144823, 167, 151918, 33556, 235654, 249192, 265, 104107, 30043, 9337, 50756, 9202, 54983,
    246954, 129924, 169983, 31083, 37652, 53946, 31417, 91518, 119884, 34272, 48274, 27971, 83211,
    265236, 40976, 281735, 242950, 232377, 54363, 262243, 111275, 146709, 114071, 188637, 270196,
    317404, 196952, 160915, 229958, 143064, 197346, 55728, 135065, 104375, 111559, 111953, 50278,
    100821, 56036, 50328, 86323, 36119, 1268, 89415, 109973, 64650, 91654, 56197, 136968, 39139,
    76359, 258524, 170204, 35663, 134921, 31304, 230887, 55852, 35852, 243042, 154051, 111999,
    191294, 30065, 64102, 131778, 120181, 111072, 202447, 41182, 50993, 64149, 215145, 23472,
    219932, 64301, 54027, 206073, 31638, 316190, 63767, 170292, 31342, 215094, 250439, 240188,
    309617, 86702, 64467, 103916, 222230, 104490, 63957, 38758, 219573, 170393, 237740, 250428,
    807, 76478, 279012, 692, 303367, 127581, 764, 323347, 28357, 104939, 247059, 109669, 91058,
    197636, 326489, 23398, 48373, 10668, 83299, 320521, 55670, 88682, 112110, 260724, 84065,
    82396, 215633, 207391, 256908, 155580, 176483, 258609, 11330, 104700, 114379, 39315, 183637,
    249287, 35736, 226256, 64902, 98640, 28850, 232686, 35917, 130410, 54408, 172849, 92700,
    170620, 128042, 171163, 133636, 260856, 87208, 56548, 57864, 38648, 64991, 207150, 52807,
    121115, 127822, 185328, 85961, 136601, 303852, 241243, 214033, 102660, 165551, 54520, 159052,
    161268, 52819, 119086, 155231, 154211, 92598, 104831, 104611, 161245, 326499, 215623, 224860,
    261423, 343844, 131737, 81226, 207234, 209193, 137486, 164924, 42145, 48515, 196785, 317438,
    28950, 161645, 153181, 54097, 121075, 155905, 236228, 263327, 112156, 38819, 147481, 320534,
    172756, 130038, 177240, 102953, 186167, 105248, 101664, 36277, 29130, 230074, 103610, 267478,
    37683, 4527, 192323, 78350, 118247, 43865, 192192, 66971, 66161, 25755, 290696, 52063, 232182,
    127667, 263092, 32048, 131229, 243720, 248721, 341882, 84361, 123209, 114863, 271221, 93350,
    68304, 195531, 252374, 263500, 165193, 37344, 43117, 176471, 175648, 170673, 65839, 197920,
    170702, 56353, 257590, 11672, 293834, 48536, 196806, 13066, 102910, 87408, 28274, 104756,
    251772, 122028, 162757, 105123, 161679, 122036, 189041, 147841, 13367, 247563, 43317, 237123,
    261914, 242363, 281802, 216159, 58279, 243807, 226927, 192367, 58808, 112718, 271313, 13459,
    37417, 138597, 68023, 84271, 12705, 106373, 301692, 105538, 68788, 213820, 114724, 68146,
    220259, 303823, 200403, 51605, 39616, 156614, 28627, 14900, 78645, 36451, 270310, 146035,
    290978, 32530, 176679, 67279, 173607, 67336, 78680, 42966, 172745, 294891, 166592, 166611,
    25921, 305279, 100001, 59123, 4333, 105880, 324888, 173313, 115013, 113852, 203858, 171246,
    222515, 24429, 40355, 183579, 165438, 90099, 191872, 15210, 39362, 271176, 115128, 164061,
    258772, 13345, 186197, 185687, 235099, 43455, 177321, 128358, 3767, 12669, 101766, 197893,
    220184, 13531, 262554, 177509, 135048, 132449, 249369, 220206, 260930, 37449, 262712, 216203,
    166402, 129538, 29237, 278605, 80986, 84334, 156423, 315157, 29306, 183669, 170910, 171635,
    41960, 190341, 114929, 290482, 284608, 165931, 67400, 106824, 220362, 220377, 84407, 39731,
    93420, 100095, 276461, 90428, 43037, 191817, 43779, 207352, 303884, 14146, 32137, 101846,
    57630, 121371, 3447, 330892, 145961, 128408, 216023, 119187, 203437, 132068, 252930]
private theorem eq48c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [132474, 93218, 238155, 115378, 138710, 131204, 300628, 266977, 201396, 53516, 67372, 119294,
    183692, 68435, 105824, 128624, 160700, 30121, 77933, 203895, 349306, 360117, 297773, 101894,
    237356, 326579, 294019, 296746, 113077, 69231, 346530, 222678, 94402, 205732, 94443, 139241,
    253574, 87750, 4975, 285435, 5000, 190385, 115959, 216348, 267010, 207783, 357340, 139444,
    360534, 318261, 267051, 116132, 271398, 198471, 192744, 85757, 348239, 320410, 90609, 263711,
    52653, 216536, 227396, 295032, 29432, 349954, 302240, 16367, 350496, 347244, 84525, 110620,
    174186, 167301, 253882, 321650, 5553, 312143, 167328, 118561, 257467, 241019, 237662, 257170,
    182096, 149083, 16632, 87897, 360544, 294105, 334468, 70427, 52667, 70471, 36644, 238769,
    193188, 211596, 5775, 5786, 322245, 5869, 315461, 300389, 254039, 149523, 5981, 319227, 94966,
    352892, 326000, 204401, 59349, 336965, 244754, 254214, 149651, 251318, 294186, 193288, 302660,
    102009, 290193, 178809, 143517, 259392, 268182, 359964, 303310, 291756, 95286, 44938, 186960,
    342203, 273509, 309541, 196640, 45028, 289133, 204511, 360574, 59761, 130610, 328307, 328617,
    257511, 354353, 228212, 359279, 336303, 233600, 266871, 280333, 306553, 225290, 310783,
    342493, 276841, 340213, 204634, 59898, 228279, 290616, 340049, 210417, 341943, 228310, 304963,
    210496, 236715, 319479, 71862, 259564, 232236, 301111, 204645, 341297, 352370, 352414, 360589,
    343231, 326707, 349520, 225438, 313775, 193815, 331607, 301144, 157931, 18096, 72193, 204726,
    283493, 217673, 288130, 355450, 45907, 284303, 168243, 172179, 72396, 306036, 341976, 150234,
    277050, 39843, 162460, 160254, 268605, 295734, 297039, 360596, 145227, 95972, 356472, 187331,
    307269, 302147, 283582, 343867, 217846, 268799, 359428, 163886, 35130, 319532, 136841, 205760,
    338839, 164150, 124853, 268941, 258303, 309488, 312417, 283673, 286095, 248231, 358378,
    286137, 325435, 315765, 273998, 324706, 60825, 274683, 260016, 18933, 130710, 182594, 26730,
    316950, 155029, 229005, 26786, 265630, 19447, 46864, 258408, 73188, 317856, 288295, 260131,
    300041, 141466, 335877, 172966, 313021, 316877, 73419, 277386, 281724, 337334, 327462, 360247,
    319700, 280959, 286337, 241919, 255124, 248462, 62013, 277666, 274991, 352283, 73816, 231328,
    195959, 230459, 292682, 300177, 188002, 344162, 73949, 337925, 327838, 130883, 205357, 318412,
    223249, 117218, 108072, 347151, 341992, 235402, 338456, 20573, 20610, 117264, 199440, 343576,
    344185, 344193, 310691, 213382, 239882, 34104, 194643, 310394, 175084, 62550, 133254, 288706,
    151308, 218969, 301872, 102107, 172464, 151359, 352686, 88189, 205917, 74602, 267298, 308489,
    151509, 206768, 133355, 126407, 246566, 299192, 301509, 335127, 180779, 322692, 52419, 86240,
    199704, 135981, 277752, 293206, 29654, 223372, 213560, 108954, 194841, 184984, 194862, 342184,
    126690, 321366, 316069, 347906, 219192, 175184, 118831, 175202, 333686, 286673, 176202, 75009,
    209948, 255865, 21837, 111497, 334275, 353674, 142726, 296355, 191219, 109137, 109152, 333300,
    109208, 229857, 252272, 181220, 176227, 360613, 344221, 277950, 30898, 169867, 304884, 301594,
    33465, 143992, 99509, 129840, 339727, 333673, 98271, 85239, 126904, 229888, 129314, 256141,
    109401, 275690, 80168, 314938, 184568, 324818, 328533, 176282, 256212, 343720, 297281, 102188,
    310512]
private theorem eq48c450 : m48c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1) (c48c0
  ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [38, 221768, 257023, 29808, 9074, 35264, 75400, 57, 71, 63105, 54884, 191, 104124, 219429,
    222143, 235967, 145406, 158916, 22453, 235925, 83160, 163214, 131707, 219414, 34841, 33538,
    35351, 63267, 37849, 119972, 340, 54916, 34882, 154044, 27551, 55198, 9255, 9705, 170027,
    226056, 31226, 137228, 256884, 136639, 33638, 83283, 271072, 48262, 109629, 338651, 38414,
    103988, 246932, 146826, 127312, 159010, 214383, 303380, 50718, 48459, 164622, 1351, 236702,
    76037, 23267, 257201, 297603, 338666, 230644, 340962, 64536, 155262, 129448, 252662, 101400,
    101095, 23834, 40459, 232145, 257070, 104402, 50413, 64091, 64138, 10939, 55316, 240223,
    88877, 24279, 109719, 37622, 226038, 82382, 250457, 89438, 175571, 86915, 256249, 24377,
    25431, 57234, 186032, 243577, 77948, 129469, 56030, 76845, 64737, 1313, 882, 64326, 196742,
    129504, 207213, 258099, 307391, 266349, 340990, 56563, 112552, 77584, 131434, 15444, 34449,
    103449, 91012, 37902, 1030, 55610, 51134, 101104, 1208, 183529, 1155, 104558, 127701, 10089,
    86933, 685, 335229, 243255, 235026, 165278, 50338, 134220, 220014, 171111, 145865, 252718,
    202568, 165417, 104667, 77420, 195340, 247152, 65557, 128180, 58763, 195437, 226819, 319139,
    238085, 81411, 196224, 192312, 215800, 93095, 247575, 253037, 58457, 226449, 192181, 58958,
    207498, 123055, 137875, 52089, 99618, 248901, 160505, 266021, 152017, 76651, 134908, 196240,
    243244, 81194, 39185, 236108, 92710, 3396, 128025, 166108, 57739, 65406, 290845, 161629,
    322989, 166219, 185296, 49695, 121952, 317092, 109944, 76986, 262332, 43217, 340155, 48709,
    147805, 283026, 192131, 135160, 242719, 215759, 222392, 164071, 295127, 122940, 145950,
    189129, 181594, 148259, 260892, 83912, 106234, 67868, 105468, 3838, 253041, 215846, 14730,
    289211, 112835, 30482, 121804, 111326, 4087, 86377, 283133, 318251, 279125, 216239, 192475,
    319187, 251214, 309411, 87742, 163165, 163173, 204000, 216321, 36516, 244185, 261005, 204130,
    69907, 221919, 257713, 171841, 340330, 253808, 216627, 335234, 318768, 320195, 116665, 107496,
    223912, 26106, 190636, 345034, 276743, 356451, 295488, 254261, 95343, 140309, 221940, 34078,
    258131, 309078, 17642, 134695, 359989, 352723, 103260, 360628, 320421, 325522, 290343, 257319,
    360654, 324389, 168908, 313276, 351311, 223975, 110787, 239690, 326226, 203070, 349205,
    264824, 342984, 20827, 288684, 175098, 333656, 281324]
private theorem eq49 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 4, 3) (1, 0, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [219406, 75427, 91414, 22535, 104141, 63335, 169965, 242777, 214924, 256237, 22848, 170262,
    80249, 119703, 52947, 29887, 29889, 86818, 321724, 75508, 127053, 63317, 9422, 22765, 91772,
    120275, 103966, 75454, 226007, 91623, 120529, 127407, 55795, 10300, 144969, 83531, 33616,
    76204, 136684, 1569, 51115, 104421, 31618, 120382, 262175, 39410, 101737, 112732, 22749,
    64484, 64523, 279734, 159389, 243133, 87145, 249443, 185489, 65799, 200309, 147105, 57046,
    41703, 147341, 183628, 109849, 53420, 247178, 105118, 284322, 13184, 138460, 12629, 31788,
    106095, 147608, 250514, 159236, 67808, 58894, 173854, 221867, 300428, 16090, 216509, 227379,
    357997, 71515, 124770, 314160, 234111, 346137, 315949, 130855, 189811, 326968]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, 7) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [219406, 75427, 54824, 54813, 22535, 155142, 104141, 63335, 242777, 29889, 33616, 9422, 86818,
    321724, 75454, 63317, 27612, 50826, 64443, 120382, 31186, 91623, 127407, 103966, 10300,
    144969, 226007, 31445, 23281, 256267, 122215, 258672, 104146, 22749, 89316, 104421, 23388,
    23260, 1613, 64523, 159389, 249443, 65799, 190124, 200309, 258726, 57047, 41703, 147341,
    53420, 247178, 284322, 13184, 138460, 137853, 12629, 4428, 31788, 101737, 147608, 243611,
    271197, 58842, 67808, 112732, 215832, 226467, 173854, 58938, 226480, 138971, 275862, 274521,
    301706, 81798, 189651, 258467, 130855, 20401, 189811, 326968]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, 5) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [22296, 82031, 246881, 54824, 22535, 37838, 63335, 54813, 113752, 214924, 252546, 235473, 89240,
    202239, 29887, 247017, 64443, 75454, 33616, 226120, 127053, 80249, 214896, 104146, 214880,
    23281, 258672, 91414, 22749, 27612, 137185, 51115, 23567, 101737, 144543, 9518, 10424, 89316,
    222017, 160936, 55996, 64188, 31445, 56191, 85545, 109891, 165178, 92061, 81099, 190124,
    41703, 147341, 183628, 215544, 242325, 4467, 159236, 67830, 226467, 13567, 41794, 42825,
    16090, 357997, 333928, 228060, 340521, 59637, 360656, 136824, 310138, 349654, 203086, 194575]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, 5) (1, 0, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [219406, 75427, 82031, 246881, 119933, 119936, 91414, 235473, 214924, 100659, 63334, 170262,
    22848, 219440, 9285, 104141, 80249, 86818, 120529, 247017, 75508, 29887, 63317, 22765, 127053,
    33616, 9414, 27612, 120275, 64443, 214880, 76204, 89316, 234843, 64188, 202451, 23281, 56191,
    165178, 28202, 219463, 160448, 82320, 136684, 10112, 51115, 55795, 64484, 188699, 64523,
    248715, 238010, 92061, 12151, 190124, 200309, 262171, 41703, 11829, 183628, 109849, 267551,
    138460, 186048, 159236, 271197, 67808, 13567, 112852, 53472, 221867, 16090, 357997, 333928,
    59637, 71515, 248142, 136824, 349654, 234111, 152612, 234381, 144093, 319086, 130855, 20509,
    189811, 229466, 203086, 188223, 194575, 326968]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35264, 75400, 29808, 40287, 22296, 75454, 37824, 54813, 82031, 85306, 27778, 54824, 40927,
    27551, 219429, 131572, 155142, 100776, 22712, 214852, 104124, 131707, 63335, 50718, 35308,
    48168, 22535, 35351, 27612, 55063, 89240, 119972, 23099, 214898, 100930, 33616, 104146,
    154044, 226056, 55198, 278686, 154024, 111866, 252662, 159010, 55996, 207006, 31239, 158938,
    203200, 48459, 23281, 85387, 91830, 181395, 22749, 137243, 214423, 226038, 226120, 200150,
    219503, 37902, 103988, 23250, 203603, 89092, 303380, 55316, 131616, 76554, 56153, 38511,
    197676, 170210, 164529, 48262, 1351, 40459, 41376, 23267, 86933, 85545, 145703, 338666, 64443,
    23567, 222017, 51134, 242214, 114161, 257070, 64188, 31445, 82374, 104402, 50429, 175571,
    41663, 33598, 232147, 28433, 10526, 206220, 220014, 211045, 266349, 236275, 162529, 11369,
    127834, 243577, 39066, 89843, 143406, 89316, 77948, 235665, 35628, 77205, 81082, 81118,
    154255, 215293, 284168, 81194, 171111, 236108, 329750, 145865, 57739, 252718, 197917, 317092,
    43217, 135193, 101737, 185723, 214106, 247575, 77584, 223452, 101353, 173906, 211829, 67280,
    284885, 118414, 190191, 99054, 83341, 160505, 159076, 32214, 84104, 146588, 327379, 128025,
    90024, 120803, 252431, 161629, 13054, 232427, 147165, 57047, 185296, 247152, 121952, 112374,
    270295, 53420, 111195, 345590, 176565, 4467, 122215, 147608, 243592, 183307, 36019, 106173,
    258672, 253037, 67830, 15444, 192183, 3838, 130015, 303790, 170796, 111326, 232927, 203710,
    115402, 175672, 114797, 247634, 134678, 105721, 156497, 177177, 231247, 138819, 138321,
    160676, 102553, 166670, 3172, 99792, 32115, 24210, 129717, 188839, 81099, 282528, 166024,
    100994, 92710, 144900, 65808, 190124, 172875, 51448, 11683, 241267, 103548, 51785, 122852,
    252346, 147341, 49695, 112205, 200862, 48709, 241619, 25431, 144969, 135135, 147805, 106013,
    222392, 105247, 143334, 294984, 93095, 148298, 66143, 113859, 58388, 295092, 215832, 226449,
    156213, 223707, 58958, 224980, 176984, 289211, 148147, 206472, 226480, 166437, 42825, 77654,
    25803, 326550, 201570, 230139, 225175, 25859, 115472, 136334, 132580, 175864, 176717, 101830,
    78777, 68456, 121878, 43756, 289226, 24195, 293217, 67589, 4877, 303993, 69390, 204000,
    190455, 301706, 184310, 258244, 317535, 69907, 285690, 113178, 253808, 202804, 352479, 321533,
    319406, 116665, 26106, 278487, 287614, 348007, 220566, 248839, 107688, 295469, 81798, 359602,
    264121, 341207, 308728, 132762, 315629, 280565, 275459, 347778, 295618, 356525, 134421,
    140567, 228493, 72097, 348783, 244986, 285920, 124193, 270062, 158042, 133913, 168392, 346607,
    349574, 79436, 217827, 190858, 60227, 158146, 321583, 124541, 292093, 136347, 136824, 360682,
    319542, 295801, 140930, 292206, 72815, 234055, 223051, 308139, 252055, 304536, 306846, 360654,
    258467, 360496, 292340, 125531, 313276, 141438, 321114, 125603, 272063, 169051, 282488,
    336606, 73451, 190990, 158713, 277497, 189732, 74251, 20679, 194605, 223286, 314948, 342984,
    169424, 288684, 240778, 108596, 337394, 277797, 332311, 246658, 252526, 316097, 342003, 50155,
    265121, 248879, 347951, 360038, 21962, 126732, 197237, 151824, 188520, 344988, 272798, 360700,
    279708, 142921, 325596, 342715, 126937, 143004, 210738, 113729]
private theorem eq54 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 4, 1) (1, 0, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38, 88363, 257023, 9074, 246881, 71, 54884, 191, 163214, 9705, 246964, 137228, 222143, 219414,
    29889, 40305, 170027, 98476, 146826, 348, 144390, 64091, 103966, 64341, 158888, 235967,
    109629, 101400, 89343, 81044, 297603, 64326, 34841, 35281, 91054, 37622, 109686, 89438, 83613,
    129504, 92648, 24346, 249443, 77178, 1030, 35609, 51323, 64026, 56001, 129461, 152017, 50413,
    64049, 117829, 207179, 164209, 2424, 252960, 163124, 258554, 165097, 145730, 3137, 14168,
    37841, 155262, 120723, 101104, 22904, 1208, 144856, 111126, 104558, 1313, 335229, 98805,
    164886, 164901, 101497, 171129, 134168, 3396, 299543, 83827, 185569, 109944, 76986, 121228,
    121554, 297695, 12033, 192131, 196224, 93085, 186032, 148259, 57400, 58842, 144543, 24595,
    106234, 33773, 66932, 58546, 123055, 121804, 138971, 86377, 248749, 122824, 244185, 204130,
    257713, 184397, 335234, 291270, 17197, 190636, 204469, 359989, 140481, 71994, 217498, 150285,
    313537, 264824, 74392, 239972, 126758, 195174, 98370]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, 3) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [88363, 40781, 257023, 80203, 127065, 48234, 80341, 249169, 250, 49514, 109526, 224047, 22578,
    158888, 224845, 127199, 50883, 54884, 340, 86799, 40305, 235473, 102368, 98476, 246964,
    144390, 170027, 88414, 22381, 219414, 256863, 35609, 248714, 225695, 104923, 101104, 89438,
    38512, 64341, 109577, 1113, 22904, 56001, 37622, 50413, 75973, 214252, 38780, 184881, 83613,
    129504, 238283, 92648, 249443, 12215, 131802, 252960, 35281, 24271, 27844, 226162, 51323,
    91054, 144856, 117829, 103966, 232141, 143072, 165178, 275338, 173714, 146915, 207179, 165311,
    130357, 258554, 36305, 111357, 170891, 145730, 39697, 224974, 234873, 77178, 23834, 37606,
    23388, 243013, 64049, 65019, 184664, 287258, 242231, 257356, 162398, 163124, 1972, 38680,
    297695, 211068, 247491, 192131, 115063, 197009, 93085, 37707, 58842, 144543, 24595, 106234,
    33773, 267622, 66932, 138971, 53221, 186289, 215933, 43667, 172832, 84337, 77691, 316394,
    85972, 192070, 203458, 155989, 165965, 111216, 148656, 294916, 184397, 291270, 113185, 322228,
    17197, 330560, 123418, 206234, 167852, 318800, 140481, 71994, 217498, 187197, 264297, 341364,
    212846, 74392, 286657, 256077, 246835, 117739, 297539, 200131, 102509, 229951]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 8, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38, 221768, 88363, 40781, 246881, 9074, 22392, 214786, 127065, 191, 80203, 80341, 75501,
    235473, 214880, 120158, 113752, 384, 54045, 127374, 214252, 35512, 10202, 23452, 109526,
    109577, 83613, 249442, 34841, 35281, 10424, 232141, 131802, 127762, 84061, 27844, 1030, 23834,
    243013, 165178, 102596, 77989, 146915, 12215, 191619, 163124, 2513, 262222, 258554, 38680,
    121984, 152768, 58031, 234926, 115063, 36305, 33773, 41794, 154342, 57510, 48789, 13595,
    231815, 359017, 225052, 53221, 16090, 238595, 279669, 335234, 291270, 195618, 17204, 190636,
    228060, 143484, 123418, 204451, 263031, 59637, 273567, 71486, 71994, 321602]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, 1) (1, 0, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38, 221768, 9074, 257023, 246881, 22392, 40297, 214786, 235473, 54884, 29887, 22453, 191,
    113752, 71, 63105, 158916, 214880, 340, 235967, 34841, 119702, 9705, 219414, 34882, 146826,
    137185, 109629, 81044, 144747, 163214, 109577, 297603, 64091, 127053, 160448, 202239, 111889,
    35609, 89438, 129504, 207213, 91414, 234873, 1030, 50413, 214383, 86023, 196742, 24346, 56563,
    197009, 186032, 123055, 53221, 37841, 84061, 10424, 23834, 183529, 129469, 152017, 64047,
    165178, 238283, 77989, 165278, 3396, 65914, 322989, 262332, 57234, 234926, 215759, 115063,
    192312, 148269, 43505, 41794, 215854, 207490, 86377, 122552, 238595, 257713, 335234, 291270,
    357997, 190636, 333928, 228060, 295488, 340521, 263031, 254261, 59637, 344530, 140481, 217498,
    325522, 282017, 218801, 234445, 194575, 264824, 333656]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 8, 3) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38, 221768, 257022, 22296, 40287, 9074, 82031, 246881, 90910, 75454, 27596, 22392, 37824,
    63105, 75796, 113752, 22380, 214786, 22422, 235473, 89240, 27612, 131707, 119836, 35351,
    214880, 214833, 63267, 35308, 22535, 191, 34841, 160448, 35512, 388, 33616, 80249, 9578,
    119972, 127053, 27707, 104146, 55003, 214896, 226056, 34882, 22748, 120158, 226120, 303380,
    22712, 54045, 243013, 145705, 120468, 214252, 64443, 91830, 181395, 129936, 50718, 37841,
    40459, 64047, 23281, 127374, 55316, 40297, 109577, 48262, 10202, 129469, 23452, 467, 248715,
    216080, 137185, 31276, 37898, 30134, 64188, 31445, 76651, 196742, 76686, 249442, 101737,
    130015, 170796, 53221, 10424, 80767, 89316, 32163, 23349, 76037, 41376, 104542, 104558, 82382,
    89933, 81099, 92619, 131802, 137521, 258727, 65982, 129996, 153334, 14481, 186032, 138168,
    105347, 243592, 36019, 148298, 13611, 38881, 207490, 303790, 112852, 78492, 153813, 225052,
    226480, 232927, 195507, 77940, 222017, 27844, 1030, 89343, 1053, 10438, 64624, 83341, 56030,
    10067, 165178, 92061, 243255, 287258, 102596, 77989, 160633, 127716, 81194, 236108, 191619,
    90024, 57739, 183059, 247331, 241267, 224408, 91991, 147165, 122852, 104667, 183628, 121939,
    49695, 185564, 11311, 270295, 166254, 231458, 250488, 58017, 222392, 122113, 176531, 12591,
    203142, 37707, 106088, 128376, 215994, 32415, 43505, 84228, 226449, 41794, 215854, 132061,
    88756, 14737, 87321, 290666, 216449, 171731, 16090, 302091, 328413, 317535, 238595, 211507,
    113178, 346266, 304096, 335234, 352477, 291270, 357997, 190636, 228060, 329167, 143484,
    123418, 70947, 204451, 258462, 263031, 308728, 59637, 297201, 359334, 251376, 210479, 224285,
    303464, 344530, 283593, 136347, 187483, 292206, 325522, 60878, 141333, 205076, 360496, 292340,
    260152, 218801, 304770, 194575, 274335, 292793, 342984, 342065, 321602, 21229, 246452, 126580,
    213516, 213520, 224168, 322713, 264973, 214578, 237623, 329713]
private theorem eq59 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 4, 1) (1, 0, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [29808, 35264, 57, 75400, 83160, 54813, 9705, 338651, 163214, 29887, 55198, 158916, 55996,
    146826, 219414, 225985, 103988, 23267, 338666, 232147, 257070, 89438, 86933, 175571, 214383,
    164829, 56563, 243161, 67830, 111326, 56153, 160936, 251614, 51134, 48459, 129504, 165278,
    12151, 3396, 236275, 145865, 51448, 265388, 247152, 262332, 118075, 57234, 215759, 293624,
    31989, 192312, 191937, 192183, 3838, 289211, 24689, 295488, 349654, 240778, 353351]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, 3) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [29808, 54813, 103799, 155142, 34198, 219429, 29887, 55198, 50989, 261787, 242861, 55996, 86933,
    338666, 100735, 75748, 37606, 111889, 56153, 144854, 257070, 85890, 23267, 83613, 130469,
    56595, 36305, 111326, 51104, 23834, 51134, 48459, 55750, 134157, 127999, 219588, 232147,
    175571, 86023, 23567, 210106, 81174, 12215, 137344, 145865, 303407, 121282, 250291, 127762,
    137448, 261731, 51448, 50442, 78194, 147341, 247152, 11369, 57234, 15330, 237187, 110129,
    98739, 67830, 69907, 116532, 29475, 295547, 135445, 268204, 282317, 194605, 240778]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, 1) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [57, 119896, 130258, 103799, 83123, 80461, 215077, 9285, 22496, 49593, 109587, 158916, 103957,
    164325, 222161, 242861, 86933, 29887, 75748, 225985, 261787, 55996, 1093, 23307, 171089,
    100735, 1128, 251614, 85890, 164829, 130469, 56595, 36305, 110129, 67830, 4677, 53187, 54570,
    33598, 80745, 160936, 51104, 37606, 127999, 23250, 219588, 10089, 175571, 165278, 161097,
    12151, 196617, 51448, 78194, 243161, 57953, 128195, 15330, 237187, 31989, 192312, 14538,
    32030, 98739, 191937, 66925, 165668, 130374, 24689, 116532, 59228, 29475, 295547, 135445,
    306649, 269111, 360524, 74460, 74529, 110950, 359664, 279257]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [57, 35264, 53929, 103799, 219440, 130258, 83160, 83123, 80461, 9705, 9163, 246932, 109587,
    9285, 22496, 158916, 9649, 164325, 222161, 338651, 242861, 246906, 219414, 225985, 243161,
    111326, 29887, 1128, 251614, 257070, 86933, 164829, 147254, 56563, 54570, 129448, 160936,
    103988, 23594, 55750, 83613, 114135, 165278, 12151, 102852, 303407, 196617, 165314, 118075,
    15330, 31989, 192312, 191937, 210652, 3838, 66925, 165668, 165685, 289211, 130374, 253305,
    29475, 295547, 268204, 306649, 269111, 144204, 188223, 74460, 74529]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38, 221768, 257023, 22296, 9074, 35264, 57, 90910, 82031, 246881, 27596, 63105, 71, 94, 214786,
    235473, 40297, 191, 145406, 22380, 340, 33538, 89240, 27612, 214880, 104146, 131707, 83160,
    246906, 219440, 158916, 9163, 34841, 219414, 9285, 80249, 127053, 9255, 22748, 235925, 48262,
    9518, 29887, 154045, 301652, 33616, 9705, 144435, 226056, 109587, 246932, 34882, 214896,
    109577, 214924, 338651, 137185, 64091, 91414, 159010, 64188, 23281, 247017, 226120, 163214,
    234843, 30134, 40459, 340962, 160448, 48459, 64047, 303380, 33638, 80753, 89316, 101095,
    64443, 256249, 12151, 207213, 258099, 129448, 10424, 24279, 91012, 103988, 251614, 76037,
    129469, 104558, 248715, 56191, 86933, 76686, 186032, 243577, 138168, 176923, 131434, 115259,
    37841, 252662, 51115, 32163, 1030, 10438, 257070, 87098, 114154, 76651, 10089, 89438, 129504,
    238010, 1719, 164829, 235026, 185489, 236108, 327379, 307391, 144177, 39277, 104667, 215544,
    243161, 57234, 293624, 241339, 154319, 101737, 191937, 58457, 226449, 3838, 67991, 4610,
    14730, 207498, 253305, 112852, 153813, 225052, 111326, 232927, 153942, 77948, 160936, 23349,
    10023, 101104, 1053, 99618, 28749, 56030, 64737, 82382, 196742, 165178, 92061, 81099, 165278,
    81194, 30363, 3396, 128025, 90024, 196617, 165314, 25248, 122852, 183628, 121939, 49695,
    247152, 65557, 262332, 340155, 128180, 92978, 215759, 88995, 181581, 15363, 200252, 192312,
    159236, 148269, 152144, 260892, 43505, 224359, 67868, 105468, 13567, 41794, 215854, 109956,
    165685, 289211, 34868, 16090, 113178, 307731, 318768, 192929, 357997, 190636, 333928, 276743,
    356451, 295488, 157366, 204451, 263031, 59637, 359334, 251376, 315547, 221936, 281852, 268389,
    6667, 258131, 360656, 360709, 262446, 212548, 34631, 281879, 201866, 195863, 204855, 310132,
    349654, 325522, 324839, 304536, 89181, 144204, 19473, 313276, 90822, 188223, 194561, 237855,
    234529, 356242, 223319, 218998, 341784, 50567, 213516, 213520, 231973]
private theorem eq64 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 4, 3) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [75427, 29808, 75400, 54884, 119933, 119936, 100659, 170262, 35351, 38322, 22453, 219431,
    222143, 109629, 22765, 120275, 63267, 235967, 127312, 104954, 129422, 236702, 64484, 146826,
    338666, 75508, 101400, 64523, 23267, 55316, 207194, 28202, 202568, 130445, 76204, 256884,
    103449, 24297, 23834, 1208, 109719, 55795, 55996, 232145, 188699, 37622, 127701, 1313, 64326,
    266349, 154130, 185296, 195340, 251748, 13445, 271197, 130551, 53472, 221867, 140309, 73150,
    152612, 349205, 360734, 175098]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, 7) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29808, 40287, 22392, 37838, 75400, 35351, 75454, 120158, 222143, 113752, 235967, 55003, 119972,
    670, 109629, 55996, 63267, 127312, 146826, 129936, 175571, 214833, 1208, 31445, 23267, 338666,
    55316, 202568, 192181, 53221, 22535, 23834, 1313, 64326, 134908, 24346, 207194, 224408,
    185296, 228060, 244729, 254261, 73150, 218801, 349205, 292793, 353351]
private theorem eq66 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 8, 5) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40287, 22392, 37838, 75796, 113752, 35351, 53929, 119936, 55003, 120158, 119972, 388, 80461,
    129936, 222161, 214833, 22848, 76200, 467, 23594, 120468, 120394, 164325, 1128, 24297, 54045,
    31445, 23452, 83613, 34351, 24346, 53221, 55795, 188699, 55316, 102596, 249442, 183059,
    224408, 129996, 37707, 84228, 58503, 226480, 90584, 302091, 95117, 251004, 269111, 46795,
    292793, 74460, 214578]
private theorem eq67 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [40778, 80204, 40287, 75400, 37838, 113752, 100659, 53931, 38322, 120158, 129936, 222143,
    242826, 203553, 120009, 127312, 23267, 22848, 119936, 54570, 129422, 76204, 104954, 120394,
    24297, 1208, 64484, 120275, 34351, 192099, 202568, 53221, 55003, 101400, 55795, 188699,
    127701, 1313, 64326, 134908, 1728, 102596, 207194, 127633, 102874, 197832, 224408, 195340,
    251748, 51947, 148138, 78430, 226480, 17304, 179642, 46795, 73150, 175098, 353353]
private theorem eq68 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 8, 7) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,4,3) (1,0,1) R05.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,4,1) (1,0,1) R05.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,4,1) (1,0,1) R05.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,4,3) (1,0,1) R05.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,4,-1) (1,0,1) R05.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,4,-3) (1,0,1) R05.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,4,-3) (1,0,1) R05.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,4,-1) (1,0,1) R05.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 19 29 dirs19 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo6.R05.PosY
