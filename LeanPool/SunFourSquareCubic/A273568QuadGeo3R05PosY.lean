/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R05Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R05.PosY
/-- Packed bitset 0 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask0 : Nat := sunMask% [
  "ccccfcfff7ff75d5fdffffff6ee6fe44c4fc6ec4fee4c4fcffe6fecccffcfdd7fd66e6ff4fc4fcffffff44",
  "c4fcf4cdfc44c4fc44c4fc44e4f577f7ff45fffcffffff4de4f4ccccfc46c4f4f4ccf44cc4f444f4f444c4",
  "f46cf4fccfd4f4fffffff4c4f4f4ccf4c4c4f44cc4f4ffffff7ff77f4fc45cfffffffcf454ccccfc66e676",
  "cccffc66e67ff4c654c4f454ffffff4fc454ffffff4cc454ffccf4ffffff44c4f444c44477f77f67e66eff",
  "ffff4ce4cc6fc4f446c444ccccfef6ee6645c44444c446f4c44c4fc444ffffff44c444ffccff44c644f4c4",
  "f444f45c77f77f45f46cffffff4cf44564f454fffffff6fff644f44444f44464f4f44cf44fcff444ffffff",
  "ccfcccf4fcf47ff57544f4f675d755ffffff75d77dg12/75d75577d755f5f7f575d755f5df5577d75575f7",
  "5d7fd755fffffff5d75ff5dff77dd7f777d7f5c5c44cfff77ff5cf4dg12/edc54cdfdddde5c4ffcdc4fcc5",
  "f44de7e66ecdccccefe76g15/ccfce5e4ccf5f6fc75df55g18/7eef5474ff4476cf44f4cff5fccfccfffff",
  "f74cf44f4ef6c7fcf44ffffff74cff4f4cff4f6ef6674fff444c574ffffff65c47dg12/64c47446c47cc4c",
  "4f4e6e67644f47446c47445c4fc4fe475ffffff44e4fcffffff44c47444d4f445c444ffffff45e44efffff",
  "ffde45445c46447d5f4c7c5fc47d64f45c44445c44465f6fc4fc44cffffff45c444f5cff445c64477e6f6f",
  "4ffc4fffffff5fcecfffffffcfcc6f4fdc4f6fcc4f4fcfff4fcc4f4fcc4f4fcc4f4fcccfffce4fffffffff",
  "ccff6fcf6f4fec4f4fcf65dfd557fff7f77ff7fffffff5dff57ffdd5d5fdd55f5ddf577ddf555dd5577ff7",
  "755fd5ddfdd75ffffff5ddd57f7ddf5fddddd55ddf5cccffcffffffcdccccffffffcceccccccccceeeeeee",
  "eeefeccccccccecccccccfcefeeeedfddddffffffccfcccfddcfcccccccffffff55f555ffffffddddddfff",
  "fff5df77557f555f7d555d5d5f555d55555d55d77f77755d55ddfddddg13/5ddff55f575d5dff5e5f4cc77",
  "f7ff4fd4ccffffff4df6fc45d4ce47d4dce5f4fc45d6cc45d4cc6ff6ee5df4cf5fd4ccffffffcddccff7dc",
  "fcfdd5cce5d5fcfffffffff77fcff44cffffffecf445fcf444cef644ecf4f4ccf544ccfcfcddfd55fff7ff",
  "cff445ffffffccf444fdfdfdeef666effef64cef4f77f77f4fe4fcffffff4cec4444e4447ee666dfe4f4cc",
  "eeec44ec44ffffff4fe44c4fe444g13/cecfc44f444ffffffcfccffffffffddccfcffffffcdecfeccccffc",
  "efffcfccefcccccfdccccffcccffcccfcfccfccfcg13/ecffeccccfccfccfc4fe45477f77f45e44g13/44e",
  "4c446e444d4e4f644e4fc44ef444fe444ddfdfd4fe46cffffffc4ef44fdfdfd64e4f444e6f44cf4567ff77",
  "f4df4ccfffffffcf4f44ff4c44ef544ccf4f44ef4444cff45cffccc4cf4fc5ff5ffffffff4df4d4fefcff4",
  "cff544cf4f4c4f44677f77g13/6cf4444cd44447d444ccfcfc44f44c44d55644d56444d46c4fd444ffffff",
  "44d444f4ddf444d4g32/dcee5654cc5676cc56d4cdf654cc56f5cc56ffffff54cc5e5ffc56ffffff54cd56",
  "fcfcfe54cc5654ccff4ddf44f7f77f45c54cffffff5dfd55fdcdcc47f5f4cdc5f455c5444fc54c45e5f445",
  "c5ce4fc544ffffff45f54cf5cdf445e54445e5f4c4c4f477f7ff45c4feffffff6ee6f644c4fc66f6f6fcc4",
  "f454c4f466e6f66fe6f644f4ff6fc5f4ffffff4cc4f4fcccf44fc4f4f5d5f555d55577f77f75d57fffffff",
  "5df5d555d5d557f5d5ffffff55d55d55d5df55f555ffffff5fd555ffffff55df55f5dff555f55f55d5f5ec",
  "cf647fff7f6dcfecffffff6cef64eccfec6ecff4eccfff6eef66ffffff6ccf646ccfec6fcf64ffffff6ccf",
  "64fccff46fef64fecff4dcccccffffffcdccccffffffccecccccccccceccccccccfcccccdcecccccccccce",
  "cceccecfccfcffffffccccfcfdccfcffffffccccfcc4e44477ff7g13/ccefce44e44446e444ffe5f4f4e44",
  "444e44455f55f44e64cg12/54e446f4ecf455fd75cfedff44c64fffffff45cf4fffffff4ce64fc4c6ff46c",
  "64fcfc6ff44c64fffffff44c64fffffffcfcecfffffffeccecff4ceff66f66f44c6ffffffff77f77f57f47",
  "fffffff5fe47ff4c45f56ef5fdfc5ff54c45ff4c55f54c45fdcccdf5fc45fffffff54c45ff4ccff54c45f5",
  "fccff"]

/-- Packed bitset 1 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask1 : Nat := sunMask% [
  "ccccfc77f7ff55d5fdffffff6ee6fe44c4fc46c4fcc4c4fcffe6fecccffcf5d5fd66e6ff4fc4fcffffff44",
  "c4fcf4cdfc44c4fc44c4fc44c4f577f7ff45fffcffffff4de4f4ccccfc46c4f4f4c4f444c4f444f4f444c4",
  "f444f4fc4fd4f4fffffff4c4f4f4ccf444c4f444c4f4ffffff7ff77f4fc45cfffffffcf454ccccfc66e676",
  "cccffc66e67ff4c45444f454ffffff4fc454ffffff44c454ffccf4ffffff44c4f444c44477f77f67e66eff",
  "ffff4ce4444fc4f446c444ccccfcf6e66645c44444c444f4c44c4fc444ffffff44c444ffccff44c444f4c4",
  "f444f45477f77f45f44cffffff4cf44544f454fffffff6fff644f44444f44444f4f444f44f4ff444ffffff",
  "ccfcccf4fcf45ff55544f4f675d755ffffff75d75dg12/75d75577d755f5f7f575d75575df5575d75575f7",
  "5d7fd755ffffff75d75ff5dff575d7f775d7f5c5c44cfff77ff5cf4dg12/c5c54cd7d55dc5c4ffc5c4fcc5",
  "d44de7e66ecdccccefe76g15/ccfcc5c44cf5f4fc75df55g18/7cef5474ff4476cf44f4cff5fccfccfffff",
  "f74cf4474cf4c7fcf44ffffff74cff4f4cff476ef6674fff444c574ffffff45c47dg12/44c47446c474c4c",
  "4f466e67644f47444c47445c4fc4fc475ffffff44c4f4ffffff44c47444d4f445c444ffffff45c44cfffff",
  "ffde45445c44447d5f4c5c5f445d44f45c44445c44445f4fc4fc444ffffff45c444f5cff445c44477e6f6f",
  "4ffc4fffffff5fcccfffffffcfcc4f4fdc4f6fcc4f4fcfff4fcc4f4fcc4f4fcc4f4fcccfffcc4fffffffff",
  "ccff4fcf4f4fcc4f4fcf655dd5577ff7f77ff7fffffff5dff55ffdd5557dd55f5ddf555ddf555dd5577ff7",
  "755fd5d5fdd55ffffff55dd55f5ddf5fddddd55ddf5cccffcffffffcdccccffffffcceccccccccceeeeeee",
  "eeefeccccccccccccccccfcefeeeedfddddffffffccfcccfddcfcccccccffffff55f555ffffffddddddfff",
  "fff5df55555d555f7d555d5d5f555d55555d55577f77755d55ddfddddg13/5ddff55f55555dff545f4cc77",
  "f7ff4fd4ccffffff4df4fc45d4cc47d4dcc5f4fc45d4cc45d4cc6ff6ee55d4cf5fd4ccffffffcddccff5dc",
  "fcf5d5cc45d5fcfffffffff77fcff44cffffffccf445fcf444cef444ccf4f4ccf544ccfcfcddf555fff7ff",
  "cff445ffffffccf444fdfdfdeef666eff6f644ef4f77f77f4fe4fcffffff4ce44444e44476e666dfe4f4cc",
  "eccc44e444ffffff4fe44c4fe444g13/cecfc44f444ffffffcfccffffffffddccfcffffffcdecfcccccffc",
  "efffcfcccfcccccfdccccffcccffcccfcfccfccfcg13/ccffeccccfccfccfc4fe45477f77f45e44g13/44e",
  "44446e444d4e4f444e4f444ef444fe444ddfdfd4fe444ffffff44ef44fdfdfd44e4f444e4f44cf4547ff77",
  "f4df44cfffffffcf4f44df4444ef544ccf4f44cf4444cff45cffccc4cf4fc5ff5ffffffff4df454fcfcff4",
  "cff544cf4f444d44477f77g13/4cf44444d44447d444ccfcfc44f44444d55444d54444d44c4fd444ffffff",
  "44d444f4ddf444d4g32/5cec5654cc5656cc56d4cdf654cc56f5cc56ffffff54cc5e5ffc56ffffff54cd56",
  "fcfcfe54cc5654ccff45df44f7f77f45c54cffffff5df555fdcdcc47f5f4c5c5f455c5444fc54445c5f445",
  "c54c4fc544ffffff45f544f5cdf445c54445c5f444c4f477f7ff45c4fcffffff6ee6f644c4f466f6f6f4c4",
  "f454c4f466e6f66fe6f644f4ff4fc5f4ffffff44c4f4f4ccf44fc4f4f5d5f555d55577f77f55d55fffffff",
  "5df55555d55557f555ffffff55d55555d55f55d555ffffff5fd555ffffff55df55f5ddf555f55f55d5f56c",
  "cf647fff7f6dcf6cffffff6cef64eccfec6ecff4eccfff6eef66ffffff6ccf646ccf6c6fcf64ffffff6ccf",
  "64fccff46fcf64fccff4dcccccffffffcdccccffffffccecccccccccceccccccccfcccccdccccccccccccc",
  "cccccccfccfcffffffccccfcfdccfcffffffccccfc44e44477f77g13/ccefcc44e44446e444ffe5f4f4e44",
  "444e44455f55f44e44cg12/54e444f4ecf455f555cfedff44c64fffffff45cf4fffffff4ce64f44c6ff46c",
  "64fcfc6ff44c64fffffff44c64fffffffcfcecfffffffcccecff4ceff66f66f44c6ffffffff77f77f55f45",
  "fffffff5de45ff4c45f56cf5fdfc5ff54c45ff4c55f54c45fdcccdf5fc45fffffff54c45ff4ccff54c45f5",
  "fc4ff"]

/-- Packed bitset 2 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask2 : Nat := sunMask% [
  "fffefeffffff75f5g13/e55fdff7ff5feg19/df7fd77f7ffdg12/7f6fef5fffdd5f5ff5ff5fffffffff7f7",
  "fff5g13/efefdfdffffd4f4g13/7fff6f5f5fffdf5fcffdcfcfffffff6f6f7f7fff7f5d5f5fdddfdffffff",
  "7fffff5ffd5ffffffffefe7eccfcfe66ee76g13/6ee77f5ff57ffffffdfecfeffffffeeeef6g12/75fdf7g",
  "109/eff7efff7ff55f5fffffffffeff6f74ff56g18/76f66f75f5f55df54fdffdedg13/5fdf5fff57557f5",
  "f777ff77ffffff77f77g14/dffdf77ff55g13/7ff7f77f75575f75dfffffdg13/7fff7fdfff777f7f5efff",
  "eefffffffddfdg13/effdcedfddddg12/efffefffffffcffddcffefeg15/ddfdg12/7fff77g19/eef7e7cf",
  "f4f7ecfc4g18/7dff5ffdef6cffcfccfffffffeeg14/77dfff766ff76ffffff75d57g13/66ff77cecdfcg1",
  "2/6ff77677f77745f5feffefffffffffe6eg10/5df775fd5f5efffeeffffffddfddfffffffffeeffcdfcee",
  "efddfcg19/dffdfeffffcdfcccfffffffffeeeeffdffddddg14/7g25/dfddff7fdf5g13/7fffffffff7f5f",
  "fdg20/7fff7f7fff7fffdff7ffff7ffffff77g19/dff7fddf5g12/77fff7f7fff775fdfdfffdfdg11/7ffd",
  "df5fdddfdffffffeefffeffffffdddg15/ddfdffeeeeeeg12/eeeeeeddfdfdefefeedfdfddfffffffefeee",
  "fdddfdg12/77ff77fffffffdddg12/7f57fd57f7dd5dg12/77ff7ff7fff7g25/5ddffd5fd75d5dff7g27/7",
  "ff55fddf57d5ddg12/77ffff7ff7fffff7ffdfddfdg13/7fffffdd5fdf5d5g27/efffffcff4fdeff6g19/d",
  "dff5fffffffdfffcffffffffeffeffdg17/eff6ff7g17/eef6efffffffeef66g14/ef67ffffffffef4cffe",
  "fecg19/5ff75g18/dffdffffffffeffeffffffffeefffeg12/effeffddfffdcffffcdffeg20/ddfdffffff",
  "ff7fff777ff7ff55f57g13/5ffdd757f5f5g12/77ff775ffd57ddfdfddffdfffffffff7fff7fdfdfdfffff",
  "f55fff56efef67ff7ff7ff7fffffffffef6feffffff6ff7e6g12/eeffefffffff6ffffeg28/777ffff7f6f",
  "e6ff7f7g15/eff7ffdfc4fffff4g14/6f77ff5ff7ff5fffffffccffffffff7f6eff5fdfff5f5g34/effe7f",
  "fff7feeefeg13/7eef6g25/6eff6fffffff7fff7g13/7f7fff5ff5g11/7ffdfdee6ff5feg18/75f5fd65f5",
  "dg13/eff7eef5fdfdf5fd7d7ff5fdf6fefe77f7fff5dg15/44fcfe66f6f6g32/cdfcffffffefe6f6fdddfd",
  "dfd7f5f5d5f577ff7f77f7ff77f77g10/7ff55fdf757f5d5g12/77f7fff5f5f5ffffffdfddfdfffffff7g1",
  "7/5d5f5eeffee7fffff7ddfffffffffeeef6eeefffe6eeff5g18/7ffff56dcfecffcffcffffffeeefe7g14",
  "/dff5fefeeeg24/ccfddeeeeeeeg12/eeeeeedffddfcdedcfdfdcfcffffffeeeefeffddfdffffffddddfde",
  "7fe66g20/efeeffffffceecccg12/66f66e55f55f45e76cg13/ee6e6f5fdf5dffd75dffdffe6g10/55dfff",
  "ffffffeee7ffeeffff46c7cg19/75f7dfffffffdfcfcfffffffeeeffff5dg22/7f7fffff5g17/dg21/7f7g",
  "10/ddfffffdfffffffff7f7fff5dffffff5ffffddff"]

/-- Packed bitset 3 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask3 : Nat := sunMask% [
  "fffffefffffffff5g14/5ffdg53/7ffffffffdfffff5ff5g11/7g17/eg10/dcg34/dcg21/7f5fffddg15/5",
  "g17/ddfffeffeg50/7g13/7fff7g112/7ffff7ff55f5fffffffffeffffffff7g40/dg15/dfdfffff57fd7f",
  "5g14/77g26/dg29/ddg30/77f7f5efffeefffffffddg18/dceffdddg28/ddcg20/ddfdg16/77g25/cff4ff",
  "fcfcg26/deffdffcfcdg25/dg34/7fff77ffddg27/dfdg15/7g11/5df7f5fd5f5g33/ceefffdg31/cfffcc",
  "g19/dg119/7ffff7g61/dfffffffffdg11/7fffffffdg253/7ffffffdfffffdg101/efffffeg50/dg20/6f",
  "f7g18/eg11/efeg33/efedg19/dff7dg21/dg11/eg43/cg25/dfdg21/dg25/dg27/dfdfdg19/dfdfdfffff",
  "fddfffd7ffffffff7g17/7g72/7f7ffffffffefff7f7g15/efffffffe6fffffeg44/7f7g11/7g38/7ffff7",
  "g61/7g19/7fff5ffdg14/dfdfffffdg27/dfdg17/7fffdfdfdf5fdfd7ff5fdfffefef7f7g20/54fefeg38/",
  "cffcfffffffff7f7fddffddfd7fdg10/7fffffff77f7g69/7g22/efffefffffff7ddg23/eg65/dff5g30/d",
  "ffddeg31/deddfffddfdg14/ddfdg16/77g32/ecg31/dg15/7f7fffffffffd7g19/55dg10/eeg11/cfcg33",
  "/cfcg14/ddg22/7f7fffff5g17/dg34/ddfffffdfffffffff7f7g11/5ffffdfff"]

/-- Packed bitset 4 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask4 : Nat := sunMask% [
  "g12/75g16/55g53/7g16/5g43/dg46/6g11/5g22/5g17/dcffffeg18/7g46/75g124/5dg11/effef7g23/7",
  "g65/7g45/7g11/dg31/7fffffeg33/cfdfdfdg25/efffdg21/dg15/7g29/7cff4ffecfcg27/efffffcfcff",
  "ffffffeeg15/7dffffeg11/75dg15/76ff7fcedg19/7fffffffedffffffefffffffffe7eg10/5dfff5fdg1",
  "5/dfffdg13/dg35/efffffffffcg19/dg42/dffdg20/7g11/dffdg37/7g53/7g12/dg29/dg22/dddg15/dg",
  "43/dfdg14/ddg157/dfffffdg13/7g78/eg10/deffeg44/effeffdg23/7g17/eef6ffffffffeeg19/7ffff",
  "fffffefdfffffeg20/dg107/dg40/dg36/dg23/dg10/dfffff7g99/7f7g30/eff7fffff6g20/7ff7g17/ef",
  "fffffff7g11/7g40/7g24/7g29/7g137/7fffffddg15/54g42/cg11/effffddg10/5dg111/eg11/7dg17/e",
  "ffffeeeg27/edefffffefffffffffeeffeg49/dcffdg31/edffdg65/efffffffffefdg27/eg17/eg21/eg1",
  "1/55dfffffffffefefffffffffcfcfcg33/cfcfffffffefefffffdg22/7g60/dg35/dfff"]

/-- Packed bitset 5 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask5 : Nat := sunMask% [
  "g13/dg16/57ffff7g29/77g23/dg10/5g12/7fffff7g71/6g17/dg10/7fffff5g17/ceffff77g64/7g125/",
  "5dg11/eff6fffff7g31/7dff6fdfffeg23/7g115/eg29/efffcfdfdfdg25/efffdfffefeg15/dg15/7g29/",
  "7eff4ffecfcg27/ef6fffcfcffffffffeeg15/7dffffe6g10/75df7g13/6eff7fcecg27/65g16/e7eg11/d",
  "f7f7fffffeg25/eg11/dg27/efffffdfcfcg21/dg117/7g11/77g52/75g30/dg255/7g41/dg25/dg34/eff",
  "fffeff6fdeff6g44/effeffdg17/efffff7g17/eef6ffffffffeeg29/ef6fffffeg43/dg11/eg41/efffff",
  "dg23/dg11/7fffff7fffff7g17/5fffff7g30/dffffdg18/dg10/5dffff7effff7fffff7g12/eg10/7fffe",
  "g25/7g35/7ffffff6g23/eff7fffff6fffffeg26/7g17/7ffeg56/eeg46/7g58/7g29/7g33/7g20/ddg21/",
  "eeg46/efeffffddg10/ddg117/7fffff7ddfffffffffeeefffeeffff6eeg27/6fffefffcg10/effeg128/7",
  "g34/cfffcg25/efefeg14/eeg22/7g10/55dfffffffffefefffefffffc7cfcg31/dfcfcg15/dg123/"]

/-- Packed bitset 6 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask6 : Nat := sunMask% [
  "fffefffffffffdfdg14/5dfdg62/ddffffdffdg11/7fffdg17/dfdffffd4g34/dg10/efefffffffffddfff",
  "fdg10/7fffff5g17/ccg40/dg11/eefff6g130/7fffffff5df5g15/dff7g32/dffefdffdeg14/dfdffffff",
  "7fdffdff7fff7fffffff7ff77g23/77g66/efffeg25/effdcfffddddg28/dcg20/ddfdg37/eeffefcff4ff",
  "fcfcdg26/effeffcfccffffffffeg16/dffff6fff7ffffffffdd77g13/6fff77ffcdfdg25/dffffffeffff",
  "fffffefeg10/ddf7g37/cffceffffdfdg29/cdffccfffffffffeeeeffffffdg119/7g32/dfffffdfdg25/d",
  "fffdg25/dg118/7fff7ffffffffdddg14/5ffd5fffdd5dg49/ddfffdffffdg33/7ff5dfffffff7g32/dg24",
  "/dg44/6fffff7g44/effeffdg41/eeg11/ef67g35/dg22/7dg33/eg43/cdg23/ddg22/ddg16/dffffffffd",
  "fdg25/dfffddffdg26/ddffff7ffeff7ff7ff7ff7fffffffffef6g11/7eg70/eg21/efffffdfc4fffffcg2",
  "6/dg19/eeg45/effe7ffff7ffeeg77/7ffffff7g22/7g44/effffeg10/7g13/7ff7fffddg69/efeef7fddf",
  "fddfdffdfdfffdg114/7fffff7dg17/effffffeff5g28/eeg13/eefe7g17/dg111/e6g34/cedg26/efecg1",
  "4/eef6fffdffffff7g19/5fdg11/e7ffefffffffc7cg33/cfcg14/dg124/"]

/-- Packed bitset 7 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask7 : Nat := sunMask% [
  "fffefffffffffdddg14/e7e6g34/eeg14/75d5fdffffff45c6fccfedfffffefffff7ffd5g11/dfdg10/d4g",
  "34/dcfffffffff5f5fff7ffffd6d4ffdddg15/dfdg10/dffffefeffeffeg35/effeffffff5fdff7g14/dg1",
  "14/e7fffffffd5f5fffffffffcf4fff6f6g33/dfceg20/5fdfffff57fdffdg42/7g26/dffddg16/dff7fff",
  "f7dfffffffffdefefeffffffffddg15/efefeeffdddg28/cccg20/ddfdffeeeefdfffcg25/eeffcf6ff6ff",
  "fcfcg27/effcffcfccfffffff7g21/e6feg27/6fe777ffcdg27/dfdffdfedfdffffff55fffdfffffff5c77",
  "fcdddfeg30/effeeefff5g29/efedffccg10/5d5ffffff4fff4g115/7g12/7g25/dg27/dfdfddffdfdffff",
  "ff5ffff7fffffffdfdffdffffdg108/7fff7ffffffffdddg14/77ff7fffdd5g26/dddddg19/5dg22/7f7ff",
  "dfffdfffffff7df7ff77f7ffffffdg26/dffffdfdfdffffffffddffff7dffffdf7dfffdg15/dg21/efffff",
  "cg35/cfffffffddffdffdfffffeffeg14/7g19/dfdg10/7g31/dffdfdg18/5df57dg19/dfdg11/effeffeg",
  "33/dfefcdfddg20/ccddfceffffeefefffffffffddg25/dg27/dfdffdfedfffffffffdfffffdfdffffffff",
  "cdeffe7ffefffff7ffdff7fffffffffcf6fe7ff6f6fff77g43/5dfff7g12/ddfffefffefff7f7g15/cf4ff",
  "fff6efffdfcg26/ddfffffdccffffffff5d5dfffddfff6d6g33/dffff7fff77ffdd7g50/dfdff55dd7ffdd",
  "dff6fff7ff7f7ffd7d7ffffffff7dfffdfffffefff7g27/dg16/5df7fdf5dffd65e77cffffffeffefffff7",
  "ffdddg15/66e6feg38/cffcffffff5dd7f5ffdffd4fd6fcg19/7f7fffffffffdfdfd77f7f7g41/dffffff5",
  "5dfddffffff5df55fddddfdefef6ffffffffddg15/eeefefffeg31/eg14/ddg17/cffffffeeffffffffddd",
  "dffffffffdeefcffeeeeg32/eeeedfddfdffffffddddfdffddfdffffffddddfdffee6g33/eceg26/dffddg",
  "12/7ff7f7f7fdff5fff7g19/d5dfffffffff7ee6ffe6e6ffffc6g34/cefffffffffddffff5g11/ddg10/7f",
  "7fffff5g11/efffeeeffffef7g27/ccffffddffffffff75d5fff5ddff7fd4ffffffff"]

/-- Packed bitset 8 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask8 : Nat := sunMask% [
  "g68/eg15/7g17/efeg78/eg15/7g90/efffffffff7g144/7g11/efeg41/eg21/7g107/7g85/eeeg35/eg25",
  "/eeffeg38/effeffefeg30/eg84/7g92/efefffeeg139/7g12/7g70/7g131/7g114/7g16/7g66/7g92/eg3",
  "8/7g171/eg35/eg74/eg27/efffff7g26/eg56/7g48/efeg195/7g83/7g93/eg208/eg33/eg245/eeg46/e",
  "eg15/7g23/7g19/eg40/eeg14/7g23/"]

/-- Packed bitset 9 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask9 : Nat := sunMask% [
  "g15/dg17/7g34/eeg14/7ff7ffffffffdfffffdfedg11/7g15/dg48/dcg15/7fffff7f5fffdg16/dg12/dg",
  "48/efffffffff5ffff7g129/e7fffffffd5f5fffffffffefefff7f7g33/dfcg21/5fdfffff57fdffdg69/d",
  "ffddg19/7fffffdfffffffffdefefeffffffffddg54/dccg20/ddfdg37/eeffcffff7g33/effcffcfccg29",
  "/eg30/7ff777g31/dfdg14/55g11/7f77fddddg71/efefffccg10/dd5ffffffdfff7g115/7g66/dfffdfff",
  "ffdffffff5ffff7fffffffdg233/7f7g17/7fffff7g33/dffffffdg16/7dffffdf7ffffdg15/dg71/dfffd",
  "ffdg23/7g19/dfdg45/dfdg19/df57g22/dg11/eg41/efcg27/dfffffffeg13/dg55/dg15/dfffffdfdfff",
  "fffffddffff7g26/7g56/7g26/eg21/cfcg39/dg17/dfdfffffdg44/7fff77g61/7ff7fffffff6ffffffff",
  "7fff7g53/dg16/7ff7fff5fffff5f7g11/efffff7g20/77f7g40/dffcffffff5ff7f5ffdffddfd7g23/7g1",
  "4/77f7f7g48/dfdfddg18/efef6ffffffffddg55/eg14/ddg17/cg71/eeefffddfdffffffddddfdffddfdf",
  "fffffddddfdffee6g62/dfffdg12/7ff7f7f7ffffffff7g19/d5dfffffffff7ee7g46/cg10/ddffff5g23/",
  "7f7fffff5g11/eg40/ccfffffdfffffffff5d5fff7ffffffd5ffffffff"]

/-- Packed bitset 10 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask10 : Nat := sunMask% [
  "g13/dddg52/eg15/7ddfffffffffdfdfffdffdg14/ddg60/dcfffffffffdfdffffffffdfdfffddg16/dg12",
  "/dg12/eg45/5g135/7fffffffddfdfffffffffefeg39/dfceg20/dfdffffffffdffdg42/7g67/efefeg33/",
  "dddg28/dccg21/dfdfffffffdfffdg25/eeffcffff7fffcfcg27/effcffcfccg30/efeg27/7fff77ffcdg2",
  "7/dfdffffefffffffff5dg12/dg48/dg29/efefffccg10/dd5ffffffdg119/7g38/dg27/dfdg14/5ffff7g",
  "126/7fff7ffffffffdddg14/7fff7fffdd5g27/dddg20/ddg27/dg11/7dffff7g36/dg24/dg27/dg63/cff",
  "fffffdfffdg46/dfdg10/7g34/dfdg23/dg33/eg41/efcfffdg20/dffffdffffffeg11/ddg25/dg29/dfff",
  "ffdfffffffffdg16/ddffff7g24/efeg12/7g43/7g48/cg12/dfcg26/ddg18/ddfffddffffdg39/7ffff7g",
  "86/dg14/dg54/7ffffdffdffdfffffdffffffeg12/ddg15/7g53/5ddff5ffdffddfdffdg36/7ffff7g41/d",
  "ffffffdddfddg12/ddfdfdeg12/dg24/eg31/eg14/ddg131/ef6g33/eceg26/dffddg12/7ffff7fffdffdg",
  "23/dfdg11/eg47/cg16/dg31/dg11/eg12/7g27/cefffffdfffffffffdddfffdddffffdfffffffff"]

/-- Packed bitset 11 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask11 : Nat := sunMask% [
  "g15/dg52/eg36/dg29/dg47/cg11/dfffffffffeg241/dfffffffffefcg41/ceg22/dg11/dg42/7g106/dd",
  "g28/cccg21/dfdg11/cg25/eeffcg10/dg27/effcffeg32/eg39/dg29/dg19/dg15/dg71/efffffceg23/c",
  "g154/dg35/dg155/dg24/5g28/ddg221/eg11/dffffffffeffeg34/dfdg45/dg59/eg43/cfffdg21/effff",
  "fffffeg39/dg29/dfffffdg57/efeg12/7g48/7g43/efcg12/cg47/dffffdfffeg49/d7g52/dg217/dg100",
  "/ddg17/dg38/eg247/ddg21/dg40/eeg46/eeg47/dg11/eg40/ecg17/dg20/"]

/-- Packed bitset 12 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask12 : Nat := sunMask% [
  "febfff513f1f703f1ffffffff22f2f547f5f52af8ff02fafffffff7a2f2f513f1f542f0f502f0ff02f0f76",
  "2f2f593fffffffff7f7fff677fff555f5g13/e2ff2fcc9f8f420f0ff11f7f700f4ffa2f2f593f1f401f4g1",
  "3/666f2f5b1f1fc4df0ff99fff627fff595f5f626f3ffffffff26f2fc45f0fcf4f2f544f6f504f4f6f6faf",
  "f17f1fffffff404f0ff24f0fffffffd9df9ff27f2f715g11/1f1ff19f1ffffffff33f3fff1f1ff31f1ff19",
  "f3ff11f7ffbbfbff3ff1ff11f1ffffffff11f1ff73f3ffd5f5ff1ff1ff11fff7b3fff591f9f485f9ffffff",
  "fea2faf5d1f9f4f0fff4a9faf580fcf6f3faf793f9f480f8fcc4faff81f9f6f2fafffffffe85f9ff91ffff",
  "abfffd5ff5f5e5f5ffffffff23f6fffffff723f2f521f2f521f4f7e7f6f513f1f501f0ff01f0ff41f0fffb",
  "faf591f1fffffff773fffeeffffdddfdfcccfdg13/ecdfcfcfdfcfcccfffdccfffefefffffffdfcccfdfdc",
  "cfcffddfdfeeefefdfdfdfccffdfffffff6abfff5f3f3f482f1g13/5cff0ffa6f0f6a6f2fdc2f5fffffff5",
  "9bf1f4a2f2f483f0fff3f0ffe6f6f5f3fffceff0f79ffffeabfffffffff645fffffffffe2ffff663f2f420",
  "faf400faf723fff6e6f6f513f3f400f3ff00f2ff00f2f672f2ff91f3fc05f2fff9fffffffffdfdfdfcfdfd",
  "fffffffefefffcfdfcfffdfffcfffefdfffcg11/dfcfcfefcfcfcfffcfdfefefefdfdfdfcfdfcffffffff2",
  "3fffff1f1ff22f3ffffffffa2faff41f0fff0f0ff40f2ff00f4ffa2f2ff5ff5ffcefcff04f0ff88f8ffeaf",
  "bff91ffff07f4fff1fff633fff511f1f400f1fffffffe22f2fffffff422f0f690f2f722fff6a2f2f733f3f",
  "511f1ff08f0fff0f1f6faf2f5b1f1ff05f0f711fffeaffffd99f9fc88f9g13/cc9f8fffffffc98fafd88fc",
  "fefafefddffffca8fffc88f8ffaafafefefafd99f9fdbdf9fffffff62ffff5fff1f400f5fffffffe2af3f4",
  "41f1f4a0f1f504fbf511fdfffffff513fffc44f5f440f1ff00f1f662f3f5f1f1fd05f3f711fffffbg11/bf",
  "bg15/9fdfdf9f9fdf9fbg13/dfbfbfdfdf9fdf9fffff9f9fffffffffbfbfdfdfbfffbfff6affff5fff9f4g",
  "11/eafffffcff8f4eff8ff8ffafdaffcf6affaf59ff9f68ff8fcffffffcff8ffeffaf59ffdfc9ff8ff9fff",
  "ff23ffff11f5fff8g10/22f6ff41f4ff20fffff0feff00f4ffa2f6ffffffff00f4ff08feff20f4ff62ffff",
  "d5f7ff0df4ff33fff733fff511f1f548g10/22f2f5f5f1fffffff500f2f500f4f7a2f2f513f3f72ef2f5f4",
  "f8ff9ff9f76ff2f591f1fd45f4f719fff7b3fff7f5fff7b3g15/5d1fff7b1fff591fff591fff7b3fff5d7f",
  "ff599fff595fffff1fffff7fff595ffff9ffff791fff6a3fff5f1fff4e5f5fffffffea3f6fffffff4f1fcf",
  "6abf7fffffffea3f6f5f3f5f481f4fd91f5ff89fff7f7f7f5b1f5fc95f4f793ffffeffffff7f7ffa2f3fff",
  "fffff2ff2ff6bf2ff23faff2ffaff22f6ffa2f2ffffffff6ef6ff62f2ffffffff76fffffbf3ff2ff2ffbbg",
  "16/02f1fffffffea2f2f553f1f422f0f5f7fff722f6f6a2f2fffffff402f0f402f0ff0ff0f662f2fdd7f5f",
  "c17f0f7f7fffffffff513f1g14/33f3fddffbf5fbf1fffffff533f5f7b3f3f513f1f513f1ff13f1ff57f5f",
  "7fbf3f593f1ff37f3f713fffeaffff515f1f484f1fffffffea6f2f445f0f4f4f0f604f2f5fff4f6a6f2f51",
  "ff1f404f0fc8cf8ff04f2fef6f2fd9df9fe27f2ff15fffef3fff711f1f400f1ffffffffaafaff4ffff428f",
  "ff400f2f500f6fea6faf513f1f445fcf400f2ff00f4f662f2f591f1ff0ff0f711fffeabfff55df5f511f1f",
  "ffffffe22fff44dfff420f0f400f2f500f4f6a2f2f593f1f400f0f410f0ff00f8f66ff2f5f1f5fc0ff0f71",
  "9fff6ag10/6ag11/bff3f4cff0f6aff2f49ffaf58ff4f6aff2f7fff3fc8ff0f59ff1ffcff0f7fffff59ff1",
  "fcfff0ffbffff733fffdddfdg14/22fafc41fafcf0f8f400faf510fcfee2faf517f9f600f8f5f1f9ff3ffb",
  "f662ffff91fdfc05f8fffffffe23fff51ff5f400f3fffffffe22fff4c1f1fc20f0fc8cfaf520fff6a6f2f7",
  "13f9f420f0f408f2ff40f0f662f2f591f1fd15f1f755ffff67ffff19ffff0g11/23fffff1fffff0ffff44f",
  "fff00ffffa2ffff13ffff00ffff2fffff00ffff62ffff91ffff4fffff11fff"]

/-- Packed bitset 13 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask13 : Nat := sunMask% [
  "fabfff513f1f503f1ffffffff22f2f547f5f522f0ff02f2fffffff7a2f2f513f1f502f0f502f0ff02f0f76",
  "2f2f593fffffffff7f7fff633fff555f5g13/e2ff2fcc9f8f420f0ff11f3f500f4ffa2f2f513f1f401f0g1",
  "3/662f2f591f1fc05f0ff99fff627fff515f1f626f3ffffffff26f2f445f0f4f4f2f544f6f504f4f6f6f2f",
  "f17f1fffffff404f0ff04f0fffffffd9df9ff27f2f715g11/1f1ff11f1ffffffff33f3fff1f1ff31f1ff11",
  "f3ff11f7ffbbfbff1ff1ff11f1ffffffff11f1ff73f3ffd5f5ff1ff1ff11fff7b3fff591f9f481f9ffffff",
  "fea2faf5d1f9f4f0fff481faf580fcf6f3faf593f9f480f8f480faff81f9f6f2fafffffffc85f9ff91ffff",
  "abfff55ff5f545f5ffffffff23f2fffffff723f2f501f2f501f4f7e7f6f513f1f501f0ff01f0ff01f0fffb",
  "faf591f1fffffff733fffeeffffdddfdfcccfdg13/ccdfcfcfdfcfcccfffdccfffefefffffffdfcccfdfdc",
  "cfcffddfdfeeefefdfdfdfccffdfffffff6a3fff5f3f3f482f1g13/5cff0ffa2f0f6a2f2f582f5fffffff5",
  "93f1f482f2f483f0fff3f0ffe6f6f5f3fffc8ff0f79ffffeabfffffffff445fffffffffe2ffff663f2f420",
  "f2f400f2f723fff6e6f6f513f3f400f3ff00f2ff00f2f672f2ff91f3fc05f2fff9fffffffffdfdfdfcfdfd",
  "fffffffefefffcfdfcfdfdfffcfffefdfffcfffffffdfffdfcfcfefcfcfcfffcfdfefefefdfdfdfcfdfcff",
  "ffffff23fffff1f1ff22f3ffffffff22f2ff41f0fff0f0ff00f2ff00f4ffa2f2ff5ff5ffcefcff00f0ff88",
  "f8ffeafbff91ffff07f0fff1fff633fff511f1f400f1fffffffe22f2fffffff422f0f410f2f722fff6a2f2",
  "f733f3f511f1ff00f0fff0f1f6f2f2f591f1ff05f0f711fffeaffffd99f9fc88f9g13/cc9f8fffffffc98f",
  "afd88fcfefafafddffffc88fffc88f8ffaafafefafafd99f9fd9df9fffffff62ffff5fff1f400f1fffffff",
  "e22f3f441f1f420f1f500f3f511f5fffffff513fff444f5f400f1ff00f1f662f3f5f1f1fd05f3f711fffff",
  "bg11/bfbg13/df9f9fdf9f9fdf9fbg13/dfbfbfdf9f9fdf9fffff9f9fffffffffbfbfdfdfbfffbfff6afff",
  "f5fff9f4g11/eafffffcff8f4aff8ff8ffaf58ffcf6affaf59ff9f48ff8f4ffffff8ff8ffeffaf59ff9fc9",
  "ff8ff9fffff23ffff11f5fff8g10/22f6ff41f4ff20fffff0f6ff00f4ffa2f6ffffffff00f4ff00f6ff00f",
  "4ff62ffffd5f7ff05f4ff13fff733fff511f1f500g10/22f2f5f1f1fffffff500f2f500f4f7a2f2f513f3f",
  "722f2f5f0f0ff9ff9f76ff2f591f1fd45f4f711fff7b3fff5f1fff7b3g15/5d1fff5b1fff591fff591fff7",
  "b3fff593fff591fff591fffff1fff7f7fff591fffd9ffff791fff6a3fff5f1fff4c5f5fffffffea3f6ffff",
  "fff4f1f4f6a3f7fffffff6a3f6f5f3f5f481f4f591f5ff89fff7f3f7f591f5fc95f4f793ffff6ffffff7f7",
  "ff22f3ffffffff2ff2ff63f2ff23f2ff2ff2ff22f6ffa2f2ffffffff66f6ff22f2ffffffff76fffff3f3ff",
  "2ff2ffbbg16/02f1fffffffe22f2f553f1f422f0f5f7f7f722f6f6a2f2fffffff402f0f402f0ff0ff0f662",
  "f2f5d7f5fc17f0f7f7fffffffff513f1g14/33f3fddbfbf5f3f1fffffff513f5f7b3f3f513f1f513f1ff13",
  "f1ff57f5f7f3f3f593f1ff37f3f713fffeaffff515f1f404f1fffffffe26f2f445f0f4f4f0f404f2f5fff4",
  "f6a6f2f517f1f404f0fc8cf8ff04f2f6f6f2fd9df9fe27f2ff15fff6f3fff511f1f400f1ffffffffaafaff",
  "4ffff420fff400f2f500f6f6a2f2f513f1f445f4f400f2ff00f0f662f2f591f1ff0ff0f711fffeabfff555",
  "f5f511f1fffffffe22fff445fff420f0f400f2f500f4f6a2f2f513f1f400f0f410f0ff00f0f66ff2f5f1f1",
  "fc0ff0f711fff6ag10/6ag11/bff3f4cff0f6aff2f49ff2f58ff4f6aff2f7bff3f48ff0f59ff1ff8ff0f7f",
  "ffff59ff1fcfff0f7bffff733fffdddfdg14/22faf441faf4f0f8f400faf510fcf6a2faf513f9f400f8f5f",
  "1f9ff3ffbf662ffff91f9fc05f8fffffff623fff51ff1f400f3fffffffe22fff441f1f420f0fc88faf500f",
  "ff6a2f2f513f1f400f0f400f2ff00f0f662f2f591f1fd15f1f755ffff67ffff11ffff0g11/23fffff1ffff",
  "f0ffff44ffff00ffffa2ffff13ffff00ffff0fffff00ffff62ffff91ffff0fffff11fff"]

/-- Packed bitset 14 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask14 : Nat := sunMask% [
  "feg14/dffffffff6ffffd7g14/eg13/ddffdfffffffd4ffcff6fffff7ffffdg17/e7ffffff7g16/6fffffe",
  "g11/77g17/7g22/76fffffffffeg17/ddg17/7ffffdg11/ddg17/dffdg25/ddffdg128/ddffffdg11/eeg1",
  "6/edfeg14/dg11/ddg11/efefffffffffdfffffdg111/eeffffdfffffffffdg14/effeg15/cg21/dcffdff",
  "fffffeeefefffdfffdg97/eg34/7g11/6fffff6ffeg21/7fffff7g17/6g11/7g39/efeg15/cfffeg17/dff",
  "fffffdfcfffffefffffffffdfdfdfcfdg231/dddg21/dg11/dddg27/dfdfdg13/dddfffffdfffffffffe6g",
  "11/5ffdfffffffe6efffdg11/dc5fffff5fdfffffffff7fffffffffd44ffffeefffe66fffff5fdfff5ffff",
  "f7g47/dg27/dfdg21/dfdfffffffffeeffffdg17/eeffffffffeg11/eg13/ddffdfffffffdg17/ddffdfcg",
  "12/7fffffd5g17/6g29/7g16/5dffff77ffff7ffffff5fffffdffff77g11/7ffff7g11/7g17/77fffff7g1",
  "1/7g29/7g23/5g34/d5fffff5fffff7ffffd7g10/d5fffff7g22/d5fffffffffdfffffdg12/effeg31/dg1",
  "8/eg14/dfdffffffdg29/efffffeffeffffffff7g12/7g19/effffffff76g37/dg13/d7g18/efefff7g16/",
  "66fefffffffef6fffdd7fdfcf7g129/dfffdg17/efffffffeedfeg13/dfffdfffffffddcfdffeefffffeg1",
  "6/ddg111/eeg10/dfffdfffffffe6effff6g10/ccdfffff6fefffffffdd7fffffffffdfffcff66fffe6ffe",
  "fdf5fdfcffffffddg118/ddg16/67feff7g11/55fffffcfeffffffffdffdg14/7fffffe6ffffd5g16/7g11",
  "/7g11/77ffffeg18/6fffff7fffff7g10/6efefff6fffe66fffff7fffff7ffff77g111/"]

/-- Packed bitset 15 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask15 : Nat := sunMask% [
  "g108/efffffff7g16/efffffeg12/7g41/7g27/ddg22/dg11/dg18/dg179/eeg61/eg127/eeffffdg27/eg",
  "15/cg21/dcg10/eeg10/dg132/7g11/6fffff6g24/7fffff7g29/7g39/efeg47/cfffffeg17/dg255/dg11",
  "/ddg64/e7g11/5g10/e7ffffdg11/dd5fffff5fdfffffffff7fffffffffdf4fffffeffff77fffff7fffff5",
  "g53/dg53/dfffffffffeeffffdg17/eeffffffffeg25/ddg10/dg23/dg18/d7g17/7g29/7g16/dffffff7g",
  "11/7g11/7g11/7ffff7g11/7g17/77fffff7g11/7g29/7g59/5fffff5fffff7fffff7g10/d5fffff7g23/5",
  "fffffffffdfffffdg12/effeg31/dg18/eg59/eg11/7g41/77g71/efefff7g16/7g18/7fffdf7g129/dg21",
  "/eg25/dg13/dffffeg24/dg123/dg18/7g10/dddg15/ddg10/dffffff7g12/7fffdfffffffdg142/7g18/c",
  "feg26/7ffffff7fffff7g16/7g11/7g11/77ffffeg18/7fffff7g16/6g11/67g11/7fffff7g111/"]

/-- Packed bitset 16 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask16 : Nat := sunMask% [
  "feg71/effeg32/7ffffff7g22/eg11/7g41/76fffffffffeg17/dg23/dg11/ddg17/dffdg25/ddffdg147/",
  "eg59/efeg128/eg32/eg15/cg21/dcffdfffffffeeefffffdfffdg132/7g17/6g30/7g29/7g39/efeg15/d",
  "g21/dfffffffdfcg15/dfdfdfffdg231/dg23/dg11/ddg28/dfdg15/dddfffffdg10/7g11/5g10/efffffd",
  "g11/ddffffff5fdfffffffff7fffffffffd54fffffffffe76fffff5fdfffffffff7g101/dg15/dg27/eg25",
  "/ddffdfffffffdg17/ddffdfdg12/7g24/6g29/7g16/5g11/7ffffff7g11/7g11/7g41/7g11/7g29/7g58/",
  "dg29/dg29/dg10/dfffffdg47/dg90/7g41/76g71/efeg39/7fffef7g129/dfffdg17/eg25/dfffdffffff",
  "fddcfdfffffffffeg16/dg124/dg18/7g10/ddg28/dg17/df5fffdffffffdg120/dg22/7g18/cfeg11/dg2",
  "1/6fffff5g16/7g11/7g36/6fffff7fffff7g21/e76fffff7fffff7g117/"]

/-- Packed bitset 17 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask17 : Nat := sunMask% [
  "g12/75ff5g11/7f55ff5fffffcg20/5ff5f75ff4f55g14/6ffdg10/7g12/7g17/efffffcffffffeffff5g1",
  "7/dg23/7eg16/dg10/5fffff7fff7ffffffffeff6fccffcfcfff6fdcg10/7ffffff5ff5ffffffff4g17/dg",
  "10/75g112/7fffff5fffff5ddfffffffffeeefef5dffdf4fcfff6eg10/7fffff7dffdf6ccfcfdddfefffff",
  "ffefefefffffffffdfffffdg111/eeg12/dfdg13/efffcfdfdfcg23/dfeeefffdccfcg15/dfffdg11/7eff",
  "ff7g23/7cff4ffeef4f7eg16/7fffff7eef6f7eff4ffffffffeef6g14/dffffeeg10/75dg15/66ff7fcecf",
  "ef4cg10/7fff7f77ff7f64eg15/e7ef6ffddf7fffdfffffdg15/dfffdfffffffefeg11/dfffcg21/dfefcf",
  "efdfcfcg15/dfdfdfdg10/7g14/7g14/5ff5fffff7ff5g14/7ff5ff5ffdffdg20/dffffffff7fffffff7g1",
  "1/55df5fffffffeeef6fffffff66efcffdg10/7ffffff7fffff5dfdff5dfdfffffffefef6fffdf5fffdf7f",
  "ffffffeeffffdfffffdddg15/ddffdfffffffcdg16/ddffffeecfffdfdfdg11/effddfdfdfdfffffffff6f",
  "ffffdfffff5ddfffffffffefef7f4dffff4fcf5f5dg16/7fffffedcf5f5ddfffffffffefef7fffdf5fdfff",
  "7f7ddg37/dfffdfdg31/dfdg21/dfdg15/dg18/efffffcffcfdeffeffcg16/ddffdffcffffdg12/effeffd",
  "ffdfdg12/efffff7g17/eef6ff4ff4ffeeg19/7fffffffffef4ffcffeffffffff6fffffdff7g19/77ffff7",
  "7g14/7g13/77g16/77ffff77ff7f7g21/7fffff7fffffff7fffff7fffff7g17/5fffff7ffffffdg10/7fff",
  "ff5fffff7dffff5dg17/dg10/7dffff6effff5fffff7g12/eff7fffffff4fdfcffeg14/7fffffff6fdg25/",
  "7fdfdf7f7ffffffeg23/eff7ff7ff6ffffffffeg14/7ffffffff6ef6ff6ff6ffffffff7efffffff7g44/7f",
  "f7feeefeg17/7fffffffe6ef6g13/e6ef6fffff7fffff7g127/dddfdg13/efffefefffefeeg20/dfecffdf",
  "dccfcfffffffffeffffddfdffffffffddg111/eeffff77ffff75df5fffffffeeffffceffffeeeg15/7fff7",
  "fffffff65cf4f7fcfcfffffffe6ff6fffdf5fdfff7ff7dg111/77ffffdg19/efefccffefcfefcf66g16/55",
  "ffdfeecg15/eeeffffddfffffdg10/7ffff57ffffd5df7g13/6fffffc7ef4fcdg10/7fff7f75ffdfffffff",
  "ddcfefffffffe7ef7fffdf5fffff7g115/"]

/-- Packed bitset 18 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask18 : Nat := sunMask% [
  "g13/7g17/7g29/7g11/7g41/7g35/7g41/7g28/dg23/dg11/ddg17/5ffdg164/ddg11/eg16/eg17/dg11/d",
  "dg11/efefffffffffdg118/eg32/eg37/dcdfdg15/dfffdg97/eg34/5dg16/6g10/cg18/7g23/7fffffddg",
  "39/efeg15/cg21/dfffffffdfcfcg15/dfdfffdg129/dg11/efeg57/efeg27/dg23/dg11/ddg28/dfdfdg1",
  "4/ddg28/dg10/efffffdg12/dg28/dddfffffffffefefffffdfdfdg83/dfdg23/dg15/dg27/eg25/ddffdf",
  "ffffffdg18/dffdfdg18/7g18/eg46/dg11/7g29/7fffff7g29/7g17/7g76/dg12/dg16/dg11/ddg29/dg4",
  "7/eg98/eg41/effffffff7eg52/7g200/dg25/eeg20/dfffffffdccfcfffffffffeg16/dg119/7fffff7df",
  "dg57/dfdffffffff7g158/eg32/5ffdg20/eeffffddg16/7fffff7fffff7g47/7g22/e7eg129/"]

/-- Packed bitset 19 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask19 : Nat := sunMask% [
  "g12/77g16/77g34/77ffff77g28/7g12/7g17/eg59/7g17/dg16/7g17/ceg41/5g28/7g126/dg11/effeg3",
  "8/cffdffdffeg140/eg28/efffeg31/eeefffdccfcg15/dg15/7eg28/7eg36/efff7g13/eg16/dfffffeg1",
  "0/75dg15/66g34/64g16/e7eg33/dfffdfffffffefeg39/efdfffdfcfcg15/dfffffdg117/7g11/77g53/5",
  "dg23/dfffffdg21/dddg15/dg41/dfdfdg14/ddg195/dfdg23/dg34/efffffeffeg37/dg12/effeffdg17/",
  "efffff7g17/eefeg39/effffcffeg139/7fffff7fffff7g17/5g23/7g12/dffff5dg17/dg10/7ffffffeff",
  "ff7fffff7g12/eg40/7g35/7ffffffeg23/effffffffeg32/6efffffffeffffffff7g107/eeg142/ddg71/",
  "effffddg10/dg118/7fffff7fdfdfffffffeeffffceg34/6dcfdf7fcfffffffffeeffeg153/efefdg35/ee",
  "eg16/eeffffdg17/7g10/d5g16/eg41/ddefeg139/"]

/-- Packed bitset 20 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask20 : Nat := sunMask% [
  "g108/2122016566f53173912022012022affaabf9ffffff313751ff6645ffffff646745fffffff8aa89fff",
  "ffff126612423112ffaa13db391ffffff55fff511f3151ff31599ffbfdbfbbdffffff5df75ffff315f3fb1",
  "555ff55ffffff71fb15ffffff5df77599fb9d3ffbb71ff795fffffff746f57777f744f655cdceef474665f",
  "fffffdddfddffcf65777f5546465564464ff44fc5ffffff44f6754c46554f5e654f57c5f11311f102f1f15",
  "311f002f1f2062ff20221fffffff117f1ff0245fb3bf1f44655f46f45f05a01fffffff00221f446d5ff0a3",
  "1f91381000221ffffff3b73370002010f822f430321g14/a22313bb15666667a9faa9500f01ffffff010f2",
  "10002558f9aa90903810086030516f1ffffff000601f226ff460661ffffff111751ff0601173f91545645f",
  "fffff504e0fffffff000631f006f51f1f310907833412f12f06f13953f1ffffff2002ff6202f1ffffffb9d",
  "fffff8af9fffff566e7f72f22f17f0af1ffffff2142f9ffffffaffaf12bf3f1f0024ff302f511531501028",
  "500022fe20235ffffff11171fff0205133b15444645200205751b15ffffff111335f00215ffffff4d13854",
  "4f645f7f6f55557d546464545c67f464665ffffff555755ff4645fffffff44645644645d54e45g12/44c65",
  "5ff4e65fd57d5g108/e746fdab8afd3357f92202f93282ff6222f9ffffff3b17f9ff02f9f37bf96646fd73",
  "13f9g12/2206fb2243f9af8afdfb03f9ffffff4546f7fdd7d7444fd744f6ff4646f7ffffff555fd7ff46c7",
  "ffffff4f46c76676e7554fd7fffffff546e7544ff76f4eeffdf7e704fb0f018af511ff15ffffff000aff42",
  "2af5ffffff151f95ff0a8d17bb15446e47ffffffd88a8dffffff01fe258f0a150f4a25190b85ffffffff47",
  "f5ffffff408201400a2f460223ffffff755711fff201ffffff666667e00221500a01ffffff420221600211",
  "ff0a2f5913912802014d46fffffffffb33336f46ff4e4665ffffff191711ff22231b3b13cc56476f26195a",
  "0a01ffffff0a022988ca990f8a21f903810862f18962f1g12/0f622g13/197713ffe2811b7bf14e7645686",
  "22158fa01ffffff08f2f30e62110f6a212b67af1ff31f0112ff1f531559133100f2ag14/15711ff1201933",
  "f1145564f2232f351fa03g12/0412114fdf650913810022051522f51173152f223710f22f422225fffffff",
  "13795ff222d173b975f775520320f513b15ffffff4126ad0322153f3b37092385ffffff0543f15153952f4",
  "28100422f424221ffffff115711ff4f01137f314446f5214a01505effffffff515331844311ffffff09439",
  "1f82209f926fdfffbbbf0620ff82f3ffaaaabfffffff13f1bff33f9f33f19f4664df4e64dfffe4dfffffff",
  "0262fffa23bfffb39f9a3ad000a2f0f8ff3ffffff000a23ffffff626a23fffffff93f33ff0a23133f33555",
  "f7f260a23700aa3g12/044f334f4e67ffffff31ff312102f1ffffffa0230131133f620621g14/0281333b1",
  "16f4e45600281f00a1bffffff22f2252082332f0a21f903838c8a8f8d8af99fdbd98d8ac9fc8fag13/9f9f",
  "9bffaf899fbb99ccdecdacfaf9dc8a89ffffff8e8ef98c8a99afeaab9d9b9g109/1113111102f113531110",
  "12f11002af520221ffffff999f9fff020113fb11554645744645500e81g12/110331ff0a21390381000a41",
  "5f0af1115f511f0a41111b7ff20e61ffffff111f59ff2ae3133b51f44e45200a41g12/024ae1000ff13f2a",
  "630d0bc1ffffff45ceff555755444647555f7ff7d7f5g14/4665d7fff5444755eececdf54e45ffffff4c46",
  "f5f456756f4e654d47df55f7554566f577777766666f4466ef666677ffffff557755ff6645577f55757f55",
  "f46665547ef5ffffff44666f5777556fee67g114/"]

/-- Packed bitset 21 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask21 : Nat := sunMask% [
  "g108/2022016566f531731120220120222feaabb9ffffff313711ff6645ffffff646745fffffff8aa89fff",
  "ffff122212023112ffa21393391ffffff55fff511f3151ff31599fbbfdbfbbdffffff55f75ffff315f3fb1",
  "555f755ffffff51fb15ffffff55f77599fb9d3ffb371ff395fffffff546f577777744f655cdceef474665f",
  "fffffdddfddff4f45577f5544465564464ff44f45ffffff44f6754446554f5e654d57c5f11311f102f1f15",
  "311f002f1f0022ff20221fffffff117f1ff0201f33bf1f44655f44f45f01a01fffffff00221f44655ff0a3",
  "1f91381000201ffffff3373330002010f022f430321g14/2223133b11666667a9fa89500f01ffffff010f2",
  "10002118f9aa90903810006010116f1ffffff000601f226ff420621ffffff111711ff0601133f11445645f",
  "fffff500e0fffffff000631f006f11f1f310907812012f12f02f13153f1ffffff2002ff6202f1ffffffb99",
  "fffff8af9fffff56667f72f02f17f0af1ffffff2102f1ffffff2ffaf129f3f1f0020ff102f511531500020",
  "500022f420235ffffff11171fff0205133b15444645200205511b15ffffff111335f00215ffffff0913854",
  "4f645f5f6f555575544464545467f464665ffffff555755ff4645fffffff44645644645554e45g12/44465",
  "5ff4e65fd57d5g108/6646fdab8af93353f92202f92202ff6202f9ffffff3317f9ff02f9f33bf96646fd33",
  "13f9g12/2202f92203f9af8af9fb03f9ffffff4546f7f557d7444fd744f6ff4646f7ffffff555fd7ff46c7",
  "ffffff4f46c76676e7554fd7fffffff546e7444fd74f4ee7fdf7c700fb0f010af511ff15ffffff000aff42",
  "0af5ffffff111f15ff0a05133b15444e45ffffffd88a8dffffff01fa250f0a150f0a25090b85ffffffff47",
  "f5ffffff40020140022f420221ffffff511711fff201ffffff666667600201500a01ffffff400221400211",
  "ff0a2f5913910802014d46fffffffffb33334f46ff4e4665ffffff191711ff22231b3b114c56452f021158",
  "0a01ffffff080221888a990f0a21f903810862f10962f1g12/0f622g13/197711ff62011b7bf14c7645286",
  "201587a01ffffff08f2f10862110f6a212b63af1ff31f0112ff1f531111131100f22g14/11711ff1201133",
  "f1145564f2232f351fa01g12/0012114f5f650913810022050122f51173152f223700f22f422225fffffff",
  "13715ff2205133b155f775520320f513b15ffffff0122250122153f3b37092385ffffff0143f11153110f4",
  "20100422f424221ffffff115711ff4f01137f114446f5214201505affffffff115331004311ffffff09439",
  "1f02209f122f9fbfbbbf0220ff02f3ffaaaa9fffffff13f19ff33f9f33f19f4664df4664dfffe4dfffffff",
  "0222fff223bfffb39f92389000a2f0f0ff3ffffff000a23ffffff622a23fffffff11f33ff0a23133b33555",
  "f77200a23500a23g12/000f334f4e67ffffff31ff112102f1ffffff20030131133f620221g14/0201333b1",
  "16f4645200201700a11ffffff20f2212002112f0a21f903818c8a8f8d8af99fdb998d8a89fc8fag13/9d9f",
  "99ff8f899fbb99ccdecdacfaf9dc8a89ffffff8c8af98c8a99afaaab9d9b9g109/1113111102f111531110",
  "12f110022f520221ffffff999f9fff020113fb11554645744645500a01g12/110311ff0a21190381000a41",
  "0f0af1115b510f0a41111b7ff20a61ffffff111f51ff2a63133b51f44e45200a41g12/000a61000ff12f2a",
  "63090bc1ffffff4546ff555755444645555f7f575775g14/464557fff5444755eccecdf54e45ffffff4446",
  "f5f456554f4e654d47df55f7554566f577777766666f44666f666677ffffff557755ff6645577f55557755",
  "f46645547ef5ffffff44666f5577556f6e67g114/"]

/-- Packed bitset 22 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask22 : Nat := sunMask% [
  "g109/7e6fff566g14/eefeg58/66ff7f77ff6ffeff7dg10/dfffff5fffdg13/dg27/dg14/5g13/7g14/5ff",
  "7g113/7fffd47fffd57g10/6feg27/7g10/defcffd5fefffffffff66effd57dfff4efffff7g111/eefffff",
  "dg21/ceffeg37/dccfcg14/ddfffdg12/effff7f4fff7f5fffffffff6e6fff6eg34/efefff7f4g11/6ffff",
  "fffffeg12/6e7fff777ff7557fffffffff7ffefe6g22/df7fdfffffff64ffdg38/eg10/dddfdfffffffefe",
  "effceffeg31/eccfffddcecg13/dfdfdfffceg118/e7ffffcfff775fffffffff76e7ffeeg34/77dg15/efe",
  "7ffff5fffefcg15/5546fffff7ffffffff77f7ffd7g34/66ffef555fdfffffffff66ef5d5fff6f6eeffdf7",
  "fff7ffff55feff75g10/676eff47g40/dddeffffffffeffeffdf5fdf5f4efffdg12/dg21/dg41/dg25/dg1",
  "1/efff5dcg15/7f6ffffeffeg19/dg11/7fffffdfdg10/e6fefdddfdf5fcg11/efffffeg17/efeg25/5f7g",
  "15/ddffefffffffefffff7f7fff5fefeg13/557fff5g11/e6feeg25/dfffdfffffff66ffff55fecg13/5d7",
  "fdfcfffef5dfffffff7ff5ff7ff7ff7ffffffff7ff7ff5g23/5fffdfffffff7fffdf5g17/5ff7dfffffff5",
  "ff7ffffffff7f77ff7f77fffffffffe76g26/7f7fffffffff7fffeff67eg16/77ffffffff7ff7fffef6fff",
  "f76g15/effffffffeg23/dffffffff4efeffffecfffffffff66effff7fffffffffdf7g10/eg21/e6g42/6e",
  "g16/7fffef6g17/eg16/777ff66ffeg31/66efeff66fffffffffeff7ef7ff7ffff7eeffff7fffffffffddf",
  "ffffdfdg37/dfffdg25/eeeeffffffffefeeeffdg118/554fff57dfdfffffff766fefdeg22/5fffdffffff",
  "f74cfcf7f4fcg26/dg118/ddceff55d7fffffffff77g27/dg11/eecfffff4effffffffee66fffd5fff7f5g",
  "10/7f7ffffffff77f7g14/6g23/5f7g10/7efff55g16/5f77df6fefeg115/"]

/-- Packed bitset 23 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask23 : Nat := sunMask% [
  "g111/efff7f6g14/eefeg59/6ffffffffeffffffdg16/7g17/dg42/dg145/7ffffeffffdf7g10/efeg38/d",
  "efcffdffeg14/dg158/eg37/dfcfcg14/ddg16/effff7g23/6eg34/efefff7fcg11/efffffffffeg12/6g1",
  "1/5dg15/eeg34/e5g52/dfffdfffffffefeeg38/efdfffdfdecg13/dfdfffffdg120/7ffffffff77dg10/7",
  "g41/7dg18/7ffffdg45/dg35/eeffffdddfdg10/eefdddg16/7g10/75g10/e7feff47g41/ddeffffffffef",
  "ffffdfdfffdffffffdg34/dg41/dg25/dg40/effeg37/dg17/dfffffdg37/eg27/7g18/dffeg23/eg13/77",
  "ffff5g11/e7feeg37/66ffff5dfeeg13/5fffffcfffeffdfffffff7ff7ff7ff7ff7g11/7ff7g23/7g11/7f",
  "ffff7g41/7ff7ff7ff7fffffffffef6g38/7g42/efeg21/effffffffeg32/4efeg16/eeg27/eg22/7g42/e",
  "eg20/eg77/7g20/7ff7g31/dg70/eeeffffffffeffffffdg118/7fffff7fdfdfffffff7eeffffeg22/7g17",
  "/7fcg149/eeg15/7g40/eeeg15/eee6g21/7f7g26/eg41/ddg142/"]

/-- Packed bitset 24 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask24 : Nat := sunMask% [
  "g109/7fffff77g16/eg60/6fffffffffeg17/dg23/dg42/5g150/5ffffdg12/6g29/7g10/deffffd5g11/6",
  "ffffddfffff5g118/eg32/eg37/dcffcg15/dfffdg35/efefffeg37/eg17/efffffffffeg12/7g11/5g14/",
  "efe6g35/4g64/efeg41/efffffeg149/dffff7g11/6eg40/7dg15/efffffffdfffffdg15/dg23/dg36/eff",
  "ffdddfdg11/efdddg16/7ffffdffffff5g10/e7ffffc7g40/dddfffffffffefffffffdfdfdf5g81/dg25/d",
  "g15/dg27/eg37/dg17/dfffdfdg37/eg29/7g16/dffefffffffeg31/7g215/7g16/eg30/7g59/7g16/eg41",
  "/eeg17/6g117/ef7g125/dfffffffdg69/efffffffffefffeffdg120/7fffdg12/e6fffdeg44/eg26/dg11",
  "8/dfdg16/77g40/ecg15/ef6fffffdfffff7g10/7g11/7g16/eg42/dg20/dg121/"]

/-- Packed bitset 25 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask25 : Nat := sunMask% [
  "g111/6ffff77g17/eg58/efffffffffeg17/dg23/dg27/dg28/7g131/7ffff57g16/eg29/7g11/efffff7g",
  "11/e6fffff7ffff5g151/eg41/eg19/dg122/7ffff77g20/eg23/df7fdg73/efeeffeg37/eg150/7ffffdg",
  "17/e7g40/dg17/e7g26/dff7fffff7g14/dg56/7ffdg23/dg17/ef7effcg44/eg11/effffffdfdf5g17/dg",
  "105/dg27/eg19/dg35/dfffdfdg67/7g59/7g18/eeg46/eg24/eg124/7fffff7g11/7g65/7g82/eg17/eeg",
  "94/6g21/ef7g35/77ffffffeg39/6g12/7effff7ffff7eeg23/dg69/eeffffffffeffeeg123/5g17/7g49/",
  "eg145/dfdfffdff7g10/7g27/dg13/cfffff6eg22/7g12/7g64/eg31/eg115/"]

/-- Packed bitset 26 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask26 : Nat := sunMask% [
  "g110/eeffff66g14/effeg58/efffffffff6g23/5fffdg13/dg188/7ffffeg17/eg29/7g11/efffff7g23/",
  "4g119/eg27/efffeg41/eg37/7f6g15/6f6fffeg37/efff7feg11/efffffffffeg14/7fffff7g20/eg35/6",
  "g259/e7ffffefff7g13/e7g38/7fdg47/76fffff7g14/dg35/6fffef7f7g15/dfffff6f6feg16/eff7g11/",
  "6f7eff4g44/effffffffefffffdfffff5f5g39/dg85/eg15/7f6fffffffeg31/7g23/dfffff5fdg11/efff",
  "ffeg45/7f7g19/eg21/efeg13/7f7fff5g11/effeeg37/6ffffffffeg14/dfffffcfffefdg11/7fffff7g4",
  "1/7g59/7ff7ff7ff7g11/7g26/7g56/6g64/eg113/6eg20/ef6g17/eg17/77ff6fffeg33/efefff6ffffff",
  "fffefffefffffffff7feg91/efefffffffffefeg123/7fffff7g11/7f6feg43/7f6feg147/eeff5ff7g50/",
  "efeg27/7f7g12/7ffffffff7ff7g80/7fefeg115/"]

/-- Packed bitset 27 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask27 : Nat := sunMask% [
  "g108/e7e6f7f7f7g15/6f6fffeg11/777ffff66fffffffff6f7f7g19/76fffeeefffeffff7fff7f7ffffff",
  "d5g22/dg12/df7dg11/dfd5ffdffffffff5ffdg10/7g17/7g112/77fffdf7f7fdf7fffffffffe6ffffffff",
  "7fffffffdd7ffff47ffff7ff7fc4ef7fd6ff7fd5g10/ee6fffc46f7ff5ff7ff7ff7g109/efeffdg24/effe",
  "fffffffdddfdfffcecg10/ecfffffffdcfedfffffffeeeefffdceffdfdg33/efeeffeg12/dg16/efefffff",
  "eg17/eeffffffffeffefffffffff7fffffffff7d5g14/efe6fff7ffffffdf5fffff5fffdf7ff7f55fd7fc5",
  "ff7g13/7fffffc5ed7g36/cfeg15/dg19/dfffffcfffdfceg14/cfcfffffdg117/e766fffffffff7g11/6e",
  "6g16/77fffff6ffffffffee66ffff7g15/eeeefffe6ffffffeffff67ffffffffdff7fffff7g14/c6g10/d7",
  "ffdffff6eg14/effffd5ffdffffffff7f7ffdcg11/df7ffe7ffffddfffff5g10/e7feffc7g10/dd5fdfff5",
  "fdffffffff76eg21/7feffff4fdfdf5fffff6g37/efffffffffdfffffffefffffffefefefffefffdfcedff",
  "fffffefeeefefcedfffdeffffffffeeffffddg16/efffffffffe7g10/dfffffefdffff7ccffd7ffffffdff",
  "fdg13/ddffdfcg10/7fffff7fdfff7g14/6g16/dg12/7ff7fffffffd6ff7fdg18/6fd7ffffffff6g47/7ff",
  "fff7g11/7ffffffff7g20/7ff7ffffffff7ffffe6ffffffff7g13/efffffefff7ffffffff7fffff6g11/7f",
  "f7ff7g17/6ffffffff7ff7fffff6ff7ffffffdff7ffddf7ffffffffddf7g17/7ffffffffdffff7dcfffffd",
  "ffffdcg17/cf7dffffffffdf7f7g26/7ffffeg11/77g22/eeffffffefffffffff76effffeeg10/efffffff",
  "ffdg37/7fffffefffdf7fffd57g10/76g16/d6fffcf7g133/dg35/cfdfffffccdfcffcfffffddfdfffffff",
  "feefffffffffeffffffdg118/ddf7f7dg11/de7ffffefff7ffffffdddfffffceffdffff7dd46fffc4ff7df",
  "feg14/dd47f7ffdef7fdfff7g114/dfffffd7f7dfffffffd7fffff7g18/46efdfffffd7f7dffecfffff4ed",
  "fffffffef6ffffe5fffef7g10/7f7f7f5f7f7f7f7fffffffff577fff7fff7fffffff577dfff66ffff7ff7f",
  "dffdfff6ff7f57efffffffff766ffff77d7fffef7g114/"]

/-- Packed bitset 28 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask28 : Nat := sunMask% [
  "g109/7g23/6fffffeg18/6g10/eg24/6fffffffffeg17/dg23/dg29/d5ffdg164/dg11/e6g23/4fffff7ff",
  "ffc6ffffdfffffd5g10/eeffffddfffff5g118/eg29/effeg15/cg13/cfffffffdcffdfffffffeeefffffd",
  "fffdg35/efefffeg29/efefffffeg17/efffffffffeg12/7g11/5g14/efe6g29/57fdffcg23/ddfdg37/ef",
  "eg41/efffdfcg15/dfdfffffdg231/dg23/ceg20/eg14/effffdfffdg13/ddg11/dfffff7g11/5g10/e7ff",
  "ffc7g18/5fdffffffff76g29/dfdfdf5g81/dg25/dg15/dg17/efffffffffeg25/cdffdfffffffdg17/ddf",
  "fdfcg37/6g29/7g11/effffdg96/7g159/dfffffdg47/dg11/ddg20/dffffffffdg71/eeg17/6g27/dg43/",
  "eg40/dffffcf7g133/dg43/ccffcffcfffffddfdfffffffffefffffffffeffffffdg124/dg12/e7ffffeg1",
  "8/efffffffffddfffffceg21/dg12/dg118/dg24/7g18/4fefffffffd7ffdffeeg15/ef6fffffdg16/7g11",
  "/7g36/eg10/dffdfffeffff5g12/6fffffffdg121/"]

/-- Packed bitset 29 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask29 : Nat := sunMask% [
  "g108/eg24/efffffeg12/7fffff6g35/7fffffffffeg17/ddg22/dg12/dg16/d5g504/eg16/dg16/efeg58",
  "/dg14/efeeg10/dfdg16/ddg28/ddfdg37/efeg35/dg11/dg17/dg237/dg23/c6g10/d7ffffffffeg19/dg",
  "12/7ffffddg16/e7g11/5g10/e7ffffd7g10/dd5fdfff5fdffffffff76g22/7ffffff5fdfdf5fffff7g47/",
  "dfffffffefffffffefefffffffffdfcfffffffffefffefffffffffdfffffffffeeffffdg17/efffffffffe",
  "g25/cdg10/dg17/ddffdfcg18/dg18/7g29/7g16/dg18/7g11/7g47/7fffff7g11/7g29/7g16/e7g22/eff",
  "fffeg12/7fffff7g11/7g41/7fffffffffdfffffdg11/ddg34/dg30/dffdg44/eg11/77g40/77g27/dg37/",
  "7fffffefffff7fffd57g10/7g17/d7fffcf7g133/dg43/cddg10/ddg21/eg131/dg11/df7g15/dfdfffffc",
  "fffffffffdfdfffffffffdg19/5g154/7g18/cfeffffffff7g24/7fffff5g28/7g11/77g16/77fffff6fff",
  "ff7g16/77g11/7fffff7g123/"]

/-- Packed bitset 30 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask30 : Nat := sunMask% [
  "g158/6g39/efffffeg41/dg29/ddffdffffffffdg706/efeg63/eg263/ceg40/ddg16/dg30/dg10/efffff",
  "dg31/6g31/dfdf5g69/efefefffffffdg17/efffdfffdg10/eg22/efffffffffeg25/ccffdg25/dfffdfdg",
  "37/7g29/7g16/dg96/7g47/eg28/eg18/6g11/7g57/dg59/dg21/dg39/7ffffeg126/efffffffffdd7g33/",
  "cf7g133/dg43/ccdfcffffffffdg22/effffffdg138/7g35/dfffff7g29/dg129/dg37/cfffffffffdg13/",
  "6g16/effffeg37/7g23/eg10/dg11/d7g141/"]

/-- Packed bitset 31 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask31 : Nat := sunMask% [
  "g110/e6g23/6g22/7g35/efffffffffeffffffff7g32/dg27/dg14/5ffdg10/7g17/7g112/77fffffffffd",
  "g12/7g23/7fffff7g16/dg12/e6fffff7ffff5g334/7g11/dg14/effeg18/7fffdf7g10/cg64/efeg41/eg",
  "149/67g21/6e7g40/7g15/efeg18/7g17/7g14/d7g35/effffd5ffdg10/7ffdg14/7fff7g11/dg10/e7fef",
  "fc7g62/dfdf5g81/dg25/dg33/efffffffffeg19/dg35/dfffdfdg37/7g29/7g16/dg262/ddf7g11/7g26/",
  "dg17/dcg19/7dg10/7g28/7g40/eeg17/eg75/dg18/76g21/cf7g133/dg35/dg32/eefffffffffeffffffd",
  "g137/e7ffffeg66/dffffdg124/dff7fffffffff7g24/5fffdg12/ecfffff6eg22/7g10/7f7g11/7g52/ef",
  "fff57g141/"]

/-- Packed bitset 32 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask32 : Nat := sunMask% [
  "g110/e6g16/e7efff66eg34/7eg21/eeffefffffeg26/7ffdff7ddffffffdg21/dfffffdddfffddg21/7g1",
  "4/dfffdg544/6efffffffdfffffcf76ffff77eg25/df7fffdf77ffff7g257/e6g22/e6ffeg29/ef66ffff7",
  "g15/efe6g11/eg23/7ffdg11/dg29/eff6g23/7ffdffffffffeffffffefffffeg11/ddffffffef7fffcg29",
  "/cf7ecg29/dfdf5ffdg26/cfedg28/dfffffffefefeffffffdfffeffffffffefeeefeffeffffdeg10/6g17",
  "/7fffef6fffcffffdg18/df7fffcf7g21/efffffdfffffdg14/6g48/dfff7ffdff77eg28/6g12/eg18/dff",
  "5ffdfffeeg21/dfffffffddff7fcg10/eg18/dfffdffdffffcfff6g15/ef6fffffffffeg31/7g21/efefff",
  "eg29/dff7fdfff6cdg28/dfdffffdg11/dg21/7dfffffffdffffffff7g22/7g32/dfff7fdffeg17/e7ffff",
  "f7g16/7g15/cf4g29/dfffffffffdf7g11/6g21/cf5g29/e7fdff77ffffffeg15/dfffff7g11/dfffff6eg",
  "11/7effff6ffff7effffffeg17/dfdfffdg29/dfffffffcfffcg31/efffffdfffdg129/57ffff7fefffffe",
  "g27/66ffffcffffffeg17/7ffffdeg134/df57g28/dfffdfffffdff7ffffdfffff6eg22/dfffcg25/efeff",
  "f7eeg29/dfffffdfffefffff7eg23/eg116/"]

/-- Packed bitset 33 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask33 : Nat := sunMask% [
  "g110/e6g22/eeg58/efffefffffeg41/dg27/dg28/7g14/dg548/7ffffffffdg41/df7g269/e7g22/e7g40",
  "/7g17/e7g35/7g14/dg56/7ffdg41/ef7fffcg63/dfdf5g107/dg33/eg29/dg35/dfffffdg67/7g78/eeg4",
  "6/eg194/dg38/7dfffffffdg31/7g41/eg17/eg23/7g71/6g21/cf7g35/77ffffffeg39/6g12/7fffff6ff",
  "ff7eg24/dg79/efffffdg139/7fffffffeg63/dg171/dg13/dfffff6eg22/dfffdg73/efffff7g141/"]

/-- Packed bitset 34 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask34 : Nat := sunMask% [
  "g111/6g16/eg42/7g26/efffffeg41/dg27/dfdfffdg22/7g14/dg872/eg26/eg29/effeg35/eg23/7g14/",
  "dg56/7ffdg47/cg29/cf7eg30/dfdf7g29/efeg52/eg14/effeffffdeg62/dfffffcg29/dfffffdg14/eg5",
  "2/7g36/eg76/7feg10/eg34/6g17/eg109/dg31/dg38/7dfffffffdg131/cg41/df7g11/eg21/cf7g133/d",
  "fdfffdg29/dfffffffcfffcg31/efffffdg175/e6g11/eg17/7ffffdeg166/dfffdfffffdff7ffffdfffff",
  "6eg22/dfffcg25/efeg51/7eg23/eg116/"]

/-- Packed bitset 35 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask35 : Nat := sunMask% [
  "g111/6g86/efffffeg26/7g14/dg27/ddg27/7g14/dfffdg868/eg26/eg92/7g14/dg56/7ffdg33/ddg12/",
  "cg63/dfdffffdg29/dg51/eg14/effeffffdeg10/7g32/dg60/dg14/eg52/7g36/eg34/dg37/dg16/eg18/",
  "dfffdfffffffdfff6g159/dg38/7g73/dg66/dg55/6g21/eg45/eg33/dffffffeg11/7fffff6ffff7eg24/",
  "dfdfffdg73/efffffdfffdg143/eg40/eg17/7ffffdeg170/dg13/dfffff6eg22/dfffdg63/dg15/7eg23/",
  "eg116/"]

/-- Packed bitset 36 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask36 : Nat := sunMask% [
  "g111/6g82/efffefffffeg26/7ffdff7ddffffffdg27/ddg46/dg867/eg65/7g54/7g14/dg59/dg21/eg11",
  "/ddg12/cg63/dfdffffdg29/dg86/7g17/7g14/dg60/dg14/6g52/7g36/6g31/dff7ffdg34/ddg15/eg18/",
  "dfffdffdffffdfff7g17/7fffffffffeg59/eg38/7g32/dg38/7g17/7g55/dg33/7g32/df7g53/6g21/cfd",
  "g30/7g12/eg21/7g18/eg17/6ffff7eg24/dfdfffdg73/efffffdfffdg129/7g13/eg63/dg293/efffff7g",
  "141/"]

/-- Packed bitset 37 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask37 : Nat := sunMask% [
  "g110/a2abff76ff3ff3bfff3f3fefeeffffbbfbg38/afafffffffffef6fefff3f6fffabbfffbbffffff5ff",
  "ffd1ff31f9ff71dffffffdffbbg23/5dg15/bffffffffdfff7dg12/bfff9fffffffff5ffd7fffffffff7df",
  "fffff7f7f7g24/dffffff7fdf7g13/dfff7dffffff5fff7g10/7ffff56g16/e7ffff02g22/7bg10/6fffff",
  "7bg17/6ffff0ffffffbg112/afebff17f9g18/cf4f6g19/df3f99g15/e6fffffffffdffdfff6ffdfff39ff",
  "ffbbg111/6effff2ff9ffb9f1ff79g10/abg19/9ffb9fffffff6fff6f7fff3fffffff9fff3ffff63g231/e",
  "7ffbfdbfd3ff7fffff7f97fe7ffff63g25/9ffffff7f5ffdg12/bfcg18/bf9ffffffcf76fffff7ff7fffff",
  "6ffeffdf77g32/7f7fff7f7g15/dfffff6f6feg10/bef5f9afd5g11/6f7eff4f3eg20/dfffddg14/baag17",
  "/1fcf5f2dffffddffffffffdffdffffffffbf1dffffff5f9b3bg34/7ffffbffffffffdfff3dffff3fffff3",
  "fffffffffbbbbcfdeg10/3f3befffffffff7dg18/df3b1bffffff7g17/cfdf6dcffe9f5f9ffffffb9fffe6",
  "fb8ff2f9g42/1f7bfbg15/bbg13/eff67fbfefag10/7ff5f77ff5fff5f5fff7d7ff6eg25/dfff5dg12/7ff",
  "e7g13/dff75fcfffeddfffddffffaf3fffff3fff3f3fff3fffff6feg35/efff6g13/efffefefff3g19/5ff",
  "3ff5ff79f3ff7997ff7g26/1fff39g12/7ffeffffffffdfff3ddff71fffffff9ffbf9ffa2fbffbffdg14/6",
  "fffffaafbg23/dg26/effffff6fffffffbfffbffffbaff2ffffbffffff3f3ffbg32/bffbg12/7f2ag14/ef",
  "ffff6f6g15/eg14/7ff7f77ff6f666g31/7f6fefff6e7g11/6ffff6ffff7fefffffffffbbbfefbeffffffd",
  "fdfffddg32/bbbg25/cf8ffdffffffefefafdffb9g115/7fdffd7fff7f7f7ffd7f6fefffcfedg22/7dg12/",
  "7f6feg17/7fffcfedg122/deff7ff7ff5fffff7f7fffffdg21/dg11/efcfffff6eg20/7f5fffdg17/7ffff",
  "f7f7fffffefef7g23/7g13/efef7f7g21/7fefeg115/"]

/-- Packed bitset 38 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask38 : Nat := sunMask% [
  "g232/dfffffddg34/ddg46/dg112/7g22/e7fffff7g34/6fffff7g18/6ffff4g119/efeg29/eg40/eeg16/",
  "eg125/7fffff7ffffffdfffffdg10/eg24/dg267/e7g19/dfff7fffff7g25/dffffffff7ffdg35/dffffff",
  "ff76g17/efffff7g34/7fffff7g23/6feg33/7g71/5ffdg172/dg29/efffffffffdg11/eg95/efeg15/7ff",
  "fffffdffffffdfffeeg29/dg16/eg24/edffffddffffeg23/eg41/eg17/eg28/7g17/7g82/e6g22/6fffff",
  "feg25/dg33/6g17/eg70/6eg22/eg35/77fffffeeg33/efefff6g13/effff6ffff7feg246/dff6fefffffe",
  "dg23/dg14/6feg273/efeg69/efeg115/"]

/-- Packed bitset 39 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask39 : Nat := sunMask% [
  "g110/e6g22/eeg58/efffefffffeg41/dg27/dg47/dg112/7g22/e7g28/7g11/6fffff7g18/6ffff5g336/",
  "7efffffffdg41/dg271/e7g22/e7g40/5g17/eg36/7g14/dg59/dfffffefffeg11/eg19/ef7effcg63/dfd",
  "f5fefffffdg133/eg29/df7fdg25/efffffdfffdfdfffffffffdg57/7g78/eeg29/dg16/eg18/dfffffeff",
  "fffdg31/eg53/efffffeg32/7g77/7g17/7g22/7g59/effffff7g88/6g15/efffffef7g35/77ffffffeg39",
  "/6g18/6ffff7feg23/dg79/efffefdfffdg135/7fefffffeg41/eg21/dfeg130/7g10/7g27/dg13/cfffff",
  "6eg22/5g35/efeg39/eg31/eg115/"]

/-- Packed bitset 40 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask40 : Nat := sunMask% [
  "g234/dfffddffffffdg27/ddg46/dg329/eg53/ddg33/7fffffffdg118/eg321/e7g17/7g46/7g69/dg59/",
  "dfffffefffeg11/eg25/dg63/dfcf5fedffffdg23/ddg104/7g14/dg54/cfffdfdfffffffffdffff6g52/7",
  "g54/7g19/dg34/ddg15/eg24/edffffdg31/eg89/dg41/dg38/7dg16/7g55/dg33/7g34/7g53/6g15/efff",
  "ffefeg30/7g12/eg40/eg17/6ffff7feg23/dfdfffddg72/efefefdfffdg132/dg10/edg23/dg38/cfedg2",
  "90/efffff7g23/efeg115/"]

/-- Packed bitset 41 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask41 : Nat := sunMask% [
  "g232/9fffff9dg34/ddg29/dg16/9fffffffff7g14/dffffffff7g26/dg51/7g28/06g34/6fffff7g18/6f",
  "fff0g119/affbffbg23/dg25/99g15/eg10/dffdfffeg13/bg124/bg41/bg267/e7g17/7g10/6g35/7g17/",
  "eg29/7eg22/77g34/7fffff7g23/6g41/3g61/bfff7fbg30/dg11/bg53/dg20/bg19/bg35/bg27/dffffff",
  "fbfff9fffffff9ffffffbfffeg101/7ffff7fffffffdffffffdg34/dg16/eg25/dffffddffffbg17/bg101",
  "/bg41/bbg15/eg18/bg15/a6g55/dg33/7g16/beg16/7ffbg50/eeg22/eg41/6eg34/7ffffffeg17/6ffff",
  "7g98/dg158/cg65/cg245/7g47/efffff7g23/eg117/"]

/-- Packed bitset 42 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask42 : Nat := sunMask% [
  "465cfffaaeffdd9dffffffff4c6cff444cffdb9dff4ffcffffffff428cffffffff610cfffffffff66fff40",
  "1cffc02fff400fffcffcffcaac8b7626aa55151f502f00ceccfc51951153151151f400ffffff430400ffff",
  "ff610c44480f01f33f3f444444d00420440f00c9ff98facffa7f67fe5515ff5227f0f555f5cc8df8531df1",
  "c9fdffffffff4205f1g12/d915f1f677ff4805f0g12/c9fdf85f1d33f22eab751d1f502c01cccced610c01",
  "531d15c9fc89ffffff430c09ffffff651c45480d01f22f3f40fc1fffffff401f05ffffff5b043afbafaa55",
  "55ffd9aeb8f5c46cd5446e7337bbf1f428ffffff53042affffff7d646c591428f7373f51042fd544a8510f",
  "28dbfca8773f33ffffff77777f733733777777733f3373773373f733ffffff77f733ffffff733ff77b3733",
  "f3373f7337bff3b7337b3f33fbffbbcb8c8affbfaadd9dbffbaeabffffffcf8c88dbdd99d9fd99ffffffcb",
  "8c88ffffffeffccfcfcc88fbbfbfffffffc98ca8ffffffc9fc884204427226fa5f155f5ff4404444644046",
  "44fbddd9f9fcc8g18/e104444c44f4f2277f44644fffffff400ff0c9fcc8c644577666fe55575ff4f45444",
  "44746e6676dfddddcdfddcffffff4f4454ffffff65f45f4c44f4f6677f444455ffffff444f5feffcde4264",
  "03g10/bfdcec89c4e46740f40573751151f425fffffff264f1ffffff6564ff48f401f2673f406481d2e421",
  "50ef81fbffabg108/5f7557ffffff55159f75f55df5d575d1351f57151151f5f1ffffff531f51ffffff71f",
  "5d5591519f3373f5ff511g12/d9fd99fffffffaaeaa5d151f52f4004444645315f1fffffff1f711ffffff4",
  "20400ffffff611444591f11f22f7f622622c004a0644f4cebfeaa531d1ffbffbf559dff513f9f777f77513",
  "d55fb1d1d51fd17ffffff539d15ffffff7f3d5ff9fdbdfbbfbf511d75d15d35511f15fdfddf5397f373b7f",
  "b5597ff71b7f555d7f55197f953f7f1dff7f3ffffff539ff1ffffff7997f55bf7f1fbffffd597f1f19ff1f",
  "19ff9g12/722faf5d5f5f513f1f744f6fd04f0f5f1f1f71ff0fffffff560f0fffffff7f3f7f580f0ffffff",
  "f544f4fd04f3ff40f0fd9ff8f520d227227aaffffff7227a2dccdecffffff7337335ff500ffffff560540g",
  "12/d88d88f2273fffffffd005207f2f22fdfdecffffff7227ba553f1f51bf1166666f40f60fffffff41ff0",
  "fffffff47644fffffff6126f448240fff273f402f03c22422c8afa8cbfc884a45027f27ea5d151f582522c",
  "c4564cf8d887b15f149f500ffffff4e4544ffffff69054459f5f0fa273f480500d91531ffffffc9ff8872f",
  "e2272f6fa77f73f72f6237ef6f6f2fe3273f733g12/72ff26ffffff7ff6f6fffffffbffbf73f733f2f72f7",
  "2ff23fffeaaf20443faaeebfdfddff02450f44464f00440f315d1f1ff68fffffff20440fffffff18444g13",
  "/4f444f00464f33ffff9fcffea26a2ffffffff373f72362a6f6f6662262277f77f63f62ffffffffa2622g1",
  "2/6f2622f2273f73373bee6666626f22g14/aeeaff377f7f36627f7ff76f266f7ff7f3fff662g18/6f66e6",
  "ff2f6fff27ff6f3662ef2666ff2f62ffffff42162f7326aff5575ff0ee05654675400615733737c9fe8fff",
  "ffff420605g19/2273f400665f11f35400f4dc9ff8d4205f27a26aa77373f502f005c4464400400dfdf994",
  "1ff10ffffff424400ffffff610444480ff8f2273f400414c44564400f00c9fc987f04f27ea6aa7d151f7a3",
  "4007c4e64f88f017b371179f401ffffff7b8400g12/780400fffffff80500f80420f82f00fdfc8cg108/quadGeo3R05PosY_c6",
  "24427626ea55355f54ffc0d5757fccacc857357145f460ffffff46f440ffffff6724444c2440f6677f4424",
  "42d73d71452f41ffffffd7151fffffff7fb73f57f51f67676fe7f50f57951f45fd0fffffffff05ffffffff",
  "f7155f4d150ffff73ffffffff51f2f672f2ffdfdafcbfe8a77e6aa5f551ffffffff76e6e4f4408575f19g1",
  "2/434408ffffff6f464cc9fc98f3673f414408c544284f4fc8ffffff"]

/-- Packed bitset 43 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask43 : Nat := sunMask% [
  "464cfffaaeffdd9dffffffff444cff444cffdb9dff4ffcffffffff420cffffffff610cfffffffff66fff40",
  "0cffc00fff400fffcffcffca8c8b7226aa55151f502f00ccccec51151153151141f400ffffff420400ffff",
  "ff610444480f01f33f3f444444c00420400f00c9ff98fa8ffa7f67fe5515ff5025f0f555f5c88df85315f1",
  "c9fdffffffff4205f1g12/5915f1f667ff4005f0g12/c9fdf85f1d13f22eab551d1f502c01cccced400c01",
  "531d11c9fc89ffffff420c01ffffff610c45480c01f22f3f40fc1fffffff400f01ffffff53042afbaeaa55",
  "15ffd9aca8f5446c55446c73373bf1f428ffffff530428ffffff75446c590428f3273f51042fd10428510f",
  "28d9fca8733f33ffffff77777f73373377777773373373373373f733ffffff73f733ffffff7337777b3733",
  "f3373f73373ff33733733f33fbffbbcb8c8affaeaadd9d9ffbaeabffffffcf8c88db9d99d9fd99ffffffcb",
  "8c88ffffffeffccfcf8c88fbbfbfffffffc98ca8ffffffc9fc884204427226ea5f155f5ff4404444644004",
  "40db9dd9f9fcc8g18/6104444c44f4f2277f44444fffffff400ff0c9fcc84644577666fe55555ff4f45444",
  "4474666676dfddddcdfcdcffffff4f4454ffffff65f45f4c44f4f6677f444455ffffff444f5fcffcdc4264",
  "03g10/bfd8ec8944646540f40153751141f401fffffff264f1ffffff6164ff48f401f2673f406401c06421",
  "406f01fbffabg108/5f5557ffffff55151f557555f5557551151f53151151f5f1ffffff531f11ffffff71f",
  "555591511f3373f5ff511g12/d9fd99fffffffaaeaa55151f50f4004444645115f1fffffff1f511ffffff4",
  "20400ffffff610444591f11f2273f622622c00420444f44ebfeaa531d1ffbffbf551dff513d1f777f77511",
  "d15f31d1551fd15ffffff531d15ffffff7f1d5ff9fd9dfbbfbf511d15d11d35511f15fdfddd5397f373b7f",
  "b5597ff51b7f155d7f55197f153f7f15ff7f1ffffff5397f1ffffff7197f55997f1fbffff5197f1d19ff1f",
  "19ff1g12/722faf555f5f513f1f544f6f500f0f5f1f1f51ff0fffffff520f0fffffff7f3f7f580f0ffffff",
  "f544f4fd00f3ff00f0fd9ff8f5205027227aaffffff722722dccdecffffff7337335ff500ffffff520500g",
  "12/d88d88f2273fffffffd005207f2f22fdfdccffffff7226aa553f1f513f1166666f40f40fffffff41ff0",
  "fffffff46644fffffff6124f448240fff273f402f01c02420c8af88c9fc884a05027f27aa5d151f5825004",
  "c4564cf8d885b15f149f500ffffff4e4544ffffff69054448f5f0fa273f480500d91531ffffffc9ff8872f",
  "62272f6fa77f73f72f62376f6f672f63273f733g12/72ff22ffffff7ff6f6fffffffbffbf73f733f2f62f7",
  "2ff23fffeaaf20443faaeebfdfddff02440f44464f00440f31551f1ff40fffffff20440fffffff10444g13",
  "/4f444f00460f33ffff9fcff622622ffffffff373f7226226f6f6662262277777763f62ffffffff22622g1",
  "2/6f2622f2273f733733e66666622f22g14/aeea7f377f7f26627f77f76f266f7ff7f3fff662g18/6f6666",
  "ff266fff277f6f2662ef2662ff2f62ffffff42060f7226aff5575ff02605444665400615733737c9fe8fff",
  "ffff420605g19/2273f400605d11735400f05c9fe8d4204f27226aa77373f502f00444464400400db9f994",
  "1ff10ffffff420400ffffff610444480ff0f2273f400410c44464400f00c9fc987f04f27a26aa7d151f782",
  "4007c4464780f017b151179f401ffffff7a0400g12/780400fffffff80400f80420780f00f9fc88g108/46",
  "24427626ea55355f54ff40557575ccacc857355145f440ffffff46f440ffffff6524444c2440f6277f4424",
  "40d53571442f41ffffff57151fffffff7f373f55f50f67676f45f50f57151f45f50fffffffff05ffffffff",
  "f5155f4d050ff7f73ffffffff50f2f672f2ffdfd8fcbfc8a7366aa5f551ffffffff7666e4f4408535f19g1",
  "2/434408ffffff6f444cc9fc98f3673f414408c144284f4f08ffffff"]

/-- Packed bitset 44 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask44 : Nat := sunMask% [
  "ffffffffbfffff9dg16/edg34/ag11/efffff9g11/dffffffdg13/efff55fffffdffffdffffb51bg50/dfd",
  "ffffdbfffdffaffff9ag14/9g17/eg41/bg11/9g30/effffdddffffdddffffffffeccfffddddg32/efefff",
  "efffffffdfffffffffdfcdfffffffff77g10/5g11/4fffff46g34/ceffffefffff7g11/dg11/deg16/77ff",
  "fffbbffffffffbfbbfff773g32/bffbffffffffbfbfffffbbg14/efeg27/edcfffddddg27/ccfffefeeg15",
  "/dfdg10/dcffffffffbffaff97fffff771ffeefcfff657ffdfd9g26/8edcffeffeffafffffffdg12/cffff",
  "faffeg11/df5ffffdd5ffffffffe777ffddddg27/ddfffeffeffeffffffff5ffffffffdfdffffdfeffef6g",
  "11/bffffd99fff4fffffcafffff55g27/efffffeaffff7ffffffb3fffffbffff8g129/dg12/dfffffdffff",
  "ddg29/dg150/7fffffffff9dffffff9fffffffffbd5fffdd5dg26/bddfffffffffbfffff9ffdffff3fffff",
  "fdg15/7fbff9g12/7f7fff7fbfffff3g26/bffffffffbg17/bfffffbg22/5fffffffffefffffefcfff9f7g",
  "27/bfffffbfefffffffffdfdg11/afffffag12/bfffffffff7b3fffdfdg10/7bg32/bffbffbg50/1fff6ff",
  "fff7g34/befcffbffffff7g13/bfffff8fffffeffefffffb7ffffbf5ffffdfbffeffdffbfdbfff5f5g26/e",
  "dfcffffffffb7ffffbff1fffffbg23/efff7fffff73ffff6f6fffeb7fff777g47/7ffff7g11/aefff7ffff",
  "fefffffddffff77ffff4ffffb44fff9fdg27/9cg23/d7g27/b7fffff7ffffeff6fff7f7fff7g35/effffa7",
  "g37/affff7fffff73fffff7ffffeffffff7g47/bffff7fffffeafffffffff7ffffbeffffd7g16/e6ffffb7",
  "f7g38/b7ffffdff5fffffdffdffdg15/efefff77ffffff7ffe4f4ffe4c7ffffddg35/effe7ffffdfddffff",
  "ffffdffcfffffcfff7fffff7fbfff73ffff733ffeef6ffffb3ffff73g44/dfb3ffff3g11/beg231/7g10/e",
  "7g46/bffffff7g35/7fffff7g10/eefffffeg34/eeg10/e7g26/"]

/-- Packed bitset 45 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask45 : Nat := sunMask% [
  "g14/bg53/ag11/efffffbg18/dg29/dg94/bg59/bg11/bg95/efffffeg19/eg34/dg41/dg23/dg11/dg42/",
  "7g33/bg72/ddg28/ccg24/dg11/cg29/dg10/dg27/affcffefffffeg26/ag23/7g15/dg29/dffffeffeffe",
  "ffffffffdg15/dfeg16/bffffffbfffdg41/efffffeag23/cg154/dg190/bg24/d5g27/bddg51/bg53/bg1",
  "15/eg11/dg11/efffffag24/3fffdfdg44/bffbg101/cg23/bfffffcfffffeg14/bffffffdfbg15/dg46/b",
  "ff7g47/7g10/7g48/7g16/aeg27/dg10/bfdg27/bg24/d7g42/7g94/7ffffff7g70/7ffffffeg95/5fffff",
  "dfffffdg22/7ffffff7g64/ddg17/dg88/bg17/bg291/bg141/"]

/-- Packed bitset 46 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask46 : Nat := sunMask% [
  "ffffffffbfffffbdg17/dg34/ag17/bg18/dg29/dfffffdg88/bg59/bg145/7g10/dg11/efffffd7g34/ce",
  "ffffeg17/dg11/dg18/7g17/bfffff77g32/bg13/bg21/efeg28/ddffffdddg27/deg22/dfdg11/dg26/ef",
  "feffff7fffffd9g26/afdcffeffeg29/bffeg13/7ffffdf5g10/77fffdfdg27/dffffeg14/dg34/bffffdf",
  "9fffcfffffdbffffff5g27/efffffeag23/8g148/dfffffdg29/dg150/7fffffffffbdg17/d5ffffd5dg26",
  "/bddg23/3ffffffdg20/bg53/bg65/efffffffdfffff7g47/dg42/3fffdg12/7bg32/bffbg53/9fffeg40/",
  "bffcg23/bfffff8g27/dg17/df5g27/dfdg17/5g45/efeg10/77g47/7g51/ddfffbfdg27/bg24/d7g39/ef",
  "fefffff7g88/7g24/7g58/eeg14/bg80/5fffffdfffffdg22/7ffffff7fffdfffffdd7ffffddg46/ddg17/",
  "dg11/bg11/bg10/bbfffff3g46/b3ffff3g255/eg47/bg141/"]

/-- Packed bitset 47 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask47 : Nat := sunMask% [
  "ffffffffbfffffbg53/eg11/efffff9g18/dg29/dfffffdg52/dffffffdg234/7g22/4fffff47g34/dg11/",
  "7g11/dg11/dg24/bbffffffffbfbbffff7bg32/bg11/bfbffffffbg14/eg31/dfffddddg32/eg18/dfdg10",
  "/ddffffffffbffbffbg11/eg11/dff9g26/efffffefffffag20/dfffffbg21/dddfffffffff77fffddddg2",
  "7/ddg18/dg22/7g17/99fff4fffffcffffff5g28/efffffebffff7ffffffbbfffffbffff9g142/dfffffdf",
  "fffddg29/dg150/7fffffffffbg17/bd5fffdd5dg44/9fffffff3ffffffdg17/bffbg18/7fffffffbg53/b",
  "g38/efffffffdfff9f7g45/dfdg17/bg12/bfffffffff7bbfffdg12/7bg89/9fffeg43/dg23/bfffff9g27",
  "/dg12/dffff5fdg39/7fffffffdg39/73ffff7g66/7g16/7g17/77fffffffffb47fff9g55/7g39/effffff",
  "7g41/eg179/7g41/7fffffffdfffffdfffffdg136/3fffefffffffbfffff7g45/dfbfffff3g11/bg243/eg",
  "47/bffffff7g134/"]

/-- Packed bitset 48 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask48 : Nat := sunMask% [
  "ffffffffbfffffbg71/bg18/dg29/dg65/dg28/bg59/bg11/bg30/eg64/eg60/dg41/dg23/dg11/dg24/bb",
  "g16/7bg32/bffbg10/bfffffbg15/eg36/dddg27/cdg24/dg11/dg11/bffbfffffff71g16/d9g26/effdff",
  "efffffefffffffdg18/bg22/d5g15/dddg27/ddg18/dg40/99fffdg12/57g27/efffffebg18/bffff9g142",
  "/dg11/dg190/bfffffffdg16/d5dg28/dg51/bg133/7g47/dg17/bg12/bg10/b3fffdg13/bg35/bg53/1g4",
  "7/dg23/bfffff9g27/dg17/df7g47/7g40/7g66/7g40/7ffffdg10/bg54/d7g27/bg134/7g107/7g47/5ff",
  "fffdfffffdg15/eg13/7fffdg12/ddg38/efffffffddg17/dg22/7g65/bfffff3g11/bg405/eg27/"]

/-- Packed bitset 49 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask49 : Nat := sunMask% [
  "f7fefffbbefffddg15/57feffdg29/77ag21/d1bfff51cfffdffffffabefbf7f6ff55d7fff8fff9eefeff5",
  "bfff95f97f9g29/dc89ff9ffffff66ffffd79ff944dff9ddfff9ffffff7fffff5ffffffafffff7ffffceff",
  "ff73g34/d9g10/6ag131/ba77bfbaffb55d7fffbeefbf7ef6ff7ff7g31/7def6fd99669g12/d5dff9f3dff",
  "9dbfffbf7bf7bffffff77f77g14/bffbb73f77bg30/7bb7fbffffff73ffbff3bfff7bfffbffffffffafebf",
  "fbffbffffffffeeabffffffefffc9dfdfd9g24/efffefffcfcg14/d9ffdfffffffdff99f6bffb7faffb7g1",
  "1/66efff62fffdfbdff9g24/efafff6fcffdffffff66efffffffff66eff9f9fffbf7f77ff7fffff5d75ffd",
  "feddeffeff6ff67fdfdfddg24/65ffdf4fd6fdffffff67g11/5df5ffffffff2ef6bg10/bffdff99f6e67f4",
  "2f60d73f75bg24/67efffc8f60fffffff72efabdfff39f8ef8g118/7ffffffff55dffffdfffdf7f7ffd3f7",
  "fff797f9g24/71fffdg12/7ffffbg12/d9fff9g13/dd7g14/57f7g32/77ffffdddfdfffffff77ffffdddff",
  "f77g11/3ff7fffffffdddfffffffff77ff7f53ff5ffb9f5dg31/9ffbdffffff7fffffd1df3f51ff1dfdfff",
  "ff3b7fbf7f7fb5fdfffffffff77f7ff57f7f9f7f7f9g24/7bbfff5bf7f9ffffffffbffbf3bffbf1dg15/7f",
  "eg10/9ff9f7eef6ffeff6f5f9f7g25/7fbffff89fffffffff7eefefd9dffffccfffd9ffbffaaf7f7bfffbf",
  "ffffffaefabfeefffffffff7bbffbg30/d8afb9g16/7f7fef6g13/73bfff55ff1ffdff9de7fe6g37/63bff",
  "d48fe2g13/d3bf3fc8ffadfbffbffaf76f7ff7ff5df71ffaffaffeff6fcfff8d7bf7fdg24/69ff4d59f7g1",
  "2/efd9ffbdffffffd9ff9ffafeeb7bf7fb7ff7fffafeabfef6ffffffff7ff77bg24/7g17/7bfffbfbff3g1",
  "4/2f66bg13/8fef9f6ff7ff3f649ff9fdbg25/5cf6dg13/6ffeff3bf7ff3fffffbg23/afeffefefff73f7f",
  "bg36/6ff6fbffffff77bffbffffff62effbg14/efffffff7fffffefffffff6ff66f7ff7g26/6fefeg13/6f",
  "ffefffffffffef6ffffffff3b7ff73a6fff5d7fff8eeg14/73f7g44/62affff19ffd42cffdf9fffdg114/7",
  "ffffb7fff1fffff897eef6ffafff97bbff9g30/788ff9fffffffaafabfbbf3bfffffffdff9dg109/6e6fff",
  "feeff55f7fffcfffff7ffffdfffffdg29/efeg15/66efffd7ffff7g12/7f7ffffffff7ff7bfffffbfefefe",
  "feff7ff57bfdg31/cdbf8g14/7bfbf6fffag115/"]

/-- Packed bitset 50 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask50 : Nat := sunMask% [
  "g14/dg18/eg34/eg27/dfdfffdg14/7ffdg23/5fd7fdg29/dg24/dfdffddffffdffffff7fffffdg71/eg13",
  "4/77fffffffdg15/7fffff7g35/7g31/dg21/7g19/7ff77g69/eg31/dfdfdfddg32/eg20/dg11/dg24/6fe",
  "g11/dffdg26/efffffeg11/eg24/77fffffffffdf7g16/77fdfdffdg42/eg13/dg35/e6fffffeff7ff75g3",
  "4/eg10/eg167/dffdg178/7fffffffdfdfffffffff7fff7fffff5fffdf5dg50/df7fdffffdg15/7ffdfdff",
  "fffffff7ff7fffff7fffff7g94/ef7fffffffdfdf7g45/efffffdg21/7g29/7g95/effeg43/dg24/dffffd",
  "fffffffff77f7ff7ffdfff5g17/df7ff7fdg29/dg30/dg11/7ff7g17/6ffffffff7ff77g70/7g24/7ffff6",
  "5fffdfdg27/dg25/7g39/eg48/eg48/7g16/67f7ff7g44/eg37/dg21/7ff7g44/efefffffdffddfdffdg12",
  "0/7g17/7fef7fffffff7g49/efffffff7g123/e7g64/eg17/eg24/7g20/efefffffffff5fffdg175/"]

/-- Packed bitset 51 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask51 : Nat := sunMask% [
  "fffefffffefffdg16/57ffffdg29/77g22/ddg10/dffffffffefff7f6ff77f7fffffffffefefffffffd7ff",
  "7g31/dfeg11/7fffffffffdfffffdfdfffdffffff7fffff5g17/ceffff77g181/7ffffffff75f7g12/eff7",
  "g34/7dffeffff7eg13/ddfffdfffffdg116/eg27/efffcddfdfdg33/efeg14/dfffdg18/7g17/6eefff6ef",
  "ffdg30/efefff7feg11/eg16/dfffff7f7fffffffff5d7g14/efffffdfdg27/65g16/e7g24/eg23/eeffcf",
  "feedffffdg25/efeffffffeeg13/dffffdg132/77dg22/7dg27/77g53/ddg15/dg59/dddg16/7g11/dg16/",
  "57ffdfffdfdg49/dfdfffdffffdfdg34/dg67/dg17/eg16/eeffffeffefdfdg34/eg11/eefefdddfffffff",
  "ffdfffffffefff7g18/eefffffffff7g36/eg40/77ffff55g10/effeeg37/67fffffffeg14/dfffffdffff",
  "dg12/7fffff7g17/dffffdg31/dfffd7g17/ddfffdffffffddfffffefeff7ff7ff7ff7fffffffffef6ffff",
  "ffff7ff7g26/7g42/ef6g21/efffffff6cfffffdg26/5fffdg13/7ffeg49/77g43/eg62/7ff7ff7ff7g81/",
  "ddg69/eeeffffddffddfdffdfdg118/7fffff7fffdfffffff7eefeffefffd7g35/7feg10/effeg18/dg109",
  "/6e6ffffeeg20/dfffffdg29/efeg15/eeeg22/7f7ffffffff7ff7g10/efffeff7ff57ffdg35/eg139/"]

/-- Packed bitset 52 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask52 : Nat := sunMask% [
  "g117/6g17/efffffffdfff7g67/dg230/dg11/eg41/eg29/dg119/eg31/ddffdfdg33/eg41/eg17/efffff",
  "fffdffdg29/efffffeg11/eg14/dfffffffff7g12/dfffffdg10/effffffdg286/7g10/dffffffffdfff7g",
  "10/d7g67/dg14/dg18/7g108/dfffdg62/dg122/eg17/eg11/dg47/eg11/cg11/eg95/eg25/dffffffdfff",
  "eg47/eg25/dg40/ddg35/dg34/dg10/7g17/7g11/7g71/7g19/dfffffffffeg149/eg22/eg17/eg24/efff",
  "ff7g58/eg241/dfffffddffeffffffffdg38/eg31/dg111/e7ffffeeg58/eg17/eg24/7g22/eg13/dg175/"]

/-- Packed bitset 53 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask53 : Nat := sunMask% [
  "g117/6g13/dg83/dg220/7g23/7fffff7g35/7g39/bf7g11/7g18/bffff7g33/bg13/bg21/afffffbffbg2",
  "2/dbffdfdg33/eg31/99ffffffffbffbg14/eg11/dg29/efffffeg11/eg14/9fffffbfff7g10/df5fffffd",
  "dg14/dfdg29/dg267/dg23/dg181/7fffffffffdg13/7fffff5fffdf5g53/3ffffffdg15/7fbffdg18/7fb",
  "fff7g94/ef7fffffffff9f7g33/bg11/eg11/cfffffffbg12/bg112/5ffffffdfffeg43/dffff7g17/7fff",
  "fffdg10/7g11/1fffffbfffff7fffff9g36/dg45/7g12/bffff7g11/77g53/3g16/7g24/7ffff65fff9fdg",
  "53/7g39/effffff7g41/6g22/eg42/efffff7g58/eg12/7g35/7g61/dg125/bffff3fffffbbffef7ffffff",
  "bffbg35/bg11/bfbfffff3g11/bg220/7g22/eg189/"]

/-- Packed bitset 54 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask54 : Nat := sunMask% [
  "g239/dg35/dg29/dg22/7fff7fffff7fffff7f7dffffffff7f7g24/dffffffff7f7dg16/7g11/7ffffffff",
  "fef7fffffffff5g11/e67fff667fffb7g28/6f7fff377fffffffff4f7ffff6ffff0g119/affbffbfbbg20/",
  "cfdfffdf9g17/99g14/eeg17/eg12/bbffffffff3fffff5g11/efffff4fffffdg29/6fffff6g11/6g24/7f",
  "ffffeffffff5ffff7dg10/effffffdg17/5g11/7g17/7g238/7g10/5ffffff7fffff7ffff77ffff57g82/5",
  "g11/7fffff57g40/7g23/7g11/bf7fffffffffdg11/7f7fff3f5fff5f5g17/9dg16/bg17/3fff3f1dffffd",
  "g10/7fbffdg17/d7f9fff7g49/dg32/5f5fffffbfffefffff5f3fff1f1g17/1fffffffff7f7g23/bfff8f1",
  "fffff9fffbfbbfff7bbg26/b7g18/5g15/bg18/77fffff7g16/7ffff7f5fffff7dff66g30/5fffffffffef",
  "fffff67g21/effdffffddffff3g11/1fffff3fffff7fffff9dg22/dg11/7dg17/dg16/dfffffbffff6ffff",
  "ffbffff73ffff7ffffff3bfff73g17/3g35/3g15/a7fbg15/7f9ff6fffff26f9ffbg20/9g33/6ffff3g11/",
  "b7g10/7fffff77fbffffffff66g41/6g22/eg35/7fffff6efffff7g28/6fffff6f7g11/7ffff6ffff6g98/",
  "dg11/dg122/bfbfffff1fff7f1fff6f7fff8f9fff3f1g17/1g15/2fbfffffffff1f3fffff3fffefdfffff9",
  "g220/7g22/eg13/dg33/7g23/eg117/"]

/-- Packed bitset 55 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask55 : Nat := sunMask% [
  "g434/ef7fffffffffdg11/e67fffff7g33/ef7g22/effff8g119/efffffbffbg20/dfdfffdf9g33/eg18/e",
  "g13/bffffffffbfffffdg11/eg11/dg29/efffffeg11/eg24/7g18/dg10/effffffdg29/7g267/dg23/dg8",
  "3/dg17/dg79/7fffffffffdg13/7fffbf5fffdg55/3fffff9dg17/bffdg18/7fffff7g94/efffffdf3fff9",
  "f1g53/bfff8fffffffbg12/bg26/b7g34/bg56/dfff6g47/7g25/dg28/bfffff7fffff9dg34/7g18/dg45/",
  "7g12/bg53/3g16/7g19/9ffffffffbef9ffbg54/effffbg32/bfffffffff7g41/6g22/eg42/efffff7g48/",
  "7ffffeffffeg98/dg11/dg136/9fffef7fff9f9fffbf1g33/ag11/9f3fffff3g11/9g220/7g22/eg189/"]

/-- Packed bitset 56 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask56 : Nat := sunMask% [
  "g458/effffff7ffffb7g28/efffffbg11/effffff6ffff8g119/affbffbfbbg20/dfffffdfdg17/bbg14/e",
  "eg17/eg12/bbffffffffbg17/efffffdfffffdg29/efffffeg11/eg24/7g12/dfffffdg10/effffffdg47/",
  "7g238/7g23/7fffff7ffffd7g100/d7g106/bf7fffdg19/9dg16/bg17/3fffff3dg15/7fbg20/d7f9fff7g",
  "90/bfffefffffdf7g23/bg35/bfff9fffffffbffffffbfffffbg112/5ffffffdfffeg30/5g16/e7g24/dff",
  "ffddffffbg11/1fffffbfffff7g41/7dg34/dg10/7g17/7g11/77g17/3g35/3g15/a7fbg17/9ffffffffbe",
  "fbffbg20/dg33/6g16/bg20/bg51/eg22/eg42/efffff7g28/efffffef7g11/7ffff6g240/bfffff1fffff",
  "bfffef7fffdfffffbfdg17/1g15/ag11/bf3fffff3g11/9g220/7g22/eg13/dg175/"]

/-- Packed bitset 57 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask57 : Nat := sunMask% [
  "g239/dg35/dg29/dg22/7fff7g14/dffffffff7g26/dffffffff7f7dg16/7g11/7g39/6ffffff7g28/6fff",
  "ff3g18/6ffffag119/affbffbfbg21/dfffffffbg17/99g15/eg17/eg13/bffffffff3g29/dg29/7g109/7",
  "g17/7g267/7fffff77g100/7g41/7g23/7g11/bg29/3fffff7g37/bg17/3fff7f3g40/7f9fff7g90/bg35/",
  "3fffffffff7f7g23/bfff9f7fffff9g125/dffffffdg34/5g16/eg25/dffffddffff3g11/1fffffbg47/7d",
  "g17/dg57/77g17/7g35/7g15/a7g19/9g14/bg20/dg33/7g16/bg20/bg51/eg22/eg41/6eg34/6fffffff7",
  "g11/7ffff6ffff7g98/dg136/bfffff1fffffbfffffffff8fffff3f9g17/1g15/3fbfffffffff9f3fffff3",
  "fffefdfffff9g220/7g94/eg117/"]

/-- Packed bitset 58 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask58 : Nat := sunMask% [
  "g239/dg107/dg47/dg38/ef7g21/e77g10/7g28/ef7g17/7ffff6ffffag119/efffffbffbg20/dfdfffffb",
  "g17/9g15/eg18/eg13/bffffffff3fffff7g23/dg29/7fffff7g36/7g17/7g11/effffffdg29/7g17/7g24",
  "9/7ffffff7fffff7g10/77g82/7g17/dg41/7g23/7g41/bfffff7g55/3fff3f3g18/bg23/dfff7g102/bff",
  "f1f1g17/3fffffffff7g25/bfff9f7fffff9g59/5g63/7ffffffffdfff6g47/7g25/dfffffdg22/3fffff7",
  "fffff9g35/7g18/dg45/7g66/7g16/7g17/7f9g69/7g34/7ffbg51/eg22/eg42/eg54/7ffff6g103/dg11/",
  "dg136/bfffef7fff9f9fff3f1g33/2g11/9f3fffff3fffefdfffff9g243/eg47/7g141/"]

/-- Packed bitset 59 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask59 : Nat := sunMask% [
  "g239/dg65/dg26/befbffffffffbf99g45/efdg16/9g11/9g11/7g22/47g10/7g29/47g10/7ffffffbffff",
  "4bg10/dbg111/efffffbffbg26/dd99g32/efbfffbg12/cf9fffffffffdf9ffffffff3ffbff3ffffffff9f",
  "fcg11/dff9g26/6fffff6fffff2fffff6g14/dfffff9g111/77g17/99fff47g11/1g28/6fffff63ffff7ff",
  "ffffbffff6fbffff9bffffbg113/7fffffffff7fffffff5ffffd7fffffffff5d3g28/dffff7f7g11/1g17/",
  "9g113/7fffffffffbfffffff9g15/5d7dg26/7g25/3fffbf9dg17/bffbg24/7fbg27/7g25/9fffff9g20/7",
  "g11/ef7fffffffff1f1g27/7fffff6g19/3fffafbfffff9g12/bffffffffb7bfffddg10/b73bg77/bff3ff",
  "fffbff9fff6g40/76fdff37ffff37g16/bff9fffdf9g22/3fffff7g12/dg46/1dg39/77ffff7g60/7fffff",
  "7g16/77g15/7579fffc7fffffffff9dfbg51/47dg14/eg11/3fffffffbbffef7g10/77g34/67fffffffff7",
  "ffffff67fffeg18/effff7g24/7g41/7g11/7ffffeg32/dg15/7g41/7fffffffdfffffdfffffdg15/effff",
  "7fffff7fffffc47fffffffffdfddg38/67ffff4f5dfff7fdg20/bg11/3f3fffcf7fffffffffbf3g45/1f3f",
  "ffff3fffefffffffbg243/eg47/7ffffff7g40/7g11/eeg41/7fffffeffff7g12/6g14/"]

/-- Packed bitset 60 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask60 : Nat := sunMask% [
  "g333/eg125/5g41/dg11/7g11/dg11/dg112/eg36/d99g32/eg20/9g11/9g14/bffffffff9g17/9g26/eff",
  "fffefffffafffffeg14/dfffffbg111/7g18/9ffff5g12/1g28/efffffebffff7g18/9g142/dg202/bffff",
  "fff9g16/d7dg58/9dg20/bg26/bg53/bg52/1g53/7fffbfbfffff9g22/7bffffdg12/3bg89/9fff7g73/9g",
  "28/bg65/bg40/77ffff7g66/7g35/7g15/bg55/7g15/eg11/bfffffffbbg15/77g214/7g49/dfffffdffff",
  "fdg15/eg17/5g12/ddg38/e7ffffeg43/7g17/3g47/bfffff3g11/bg298/7g134/"]

/-- Packed bitset 61 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask61 : Nat := sunMask% [
  "g333/eg12/ddg64/dg11/dg11/7g22/7g190/efffffbg29/df9g33/eg20/9g11/9ffffffffbfffffbg23/d",
  "g29/efffffeg11/eg383/dg181/7fffffffffbfffffffbg15/df7g53/3fffff9dg17/bffbg80/bg50/9f1g",
  "53/bfffffbfffff9g12/bfffffffff7bg15/b73g78/bffbffffffff9fff7g43/dffb7g25/9fffffbg22/bg",
  "65/ddg39/77ffff7g66/7g16/7g17/77g15/9g55/7g27/bffffffffbg51/6g229/dfffffdfffffdg136/3g",
  "17/3g45/dfbfffff3g11/bg433/"]

/-- Packed bitset 62 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask62 : Nat := sunMask% [
  "g239/dg93/eg13/9g47/dg40/7g22/77g10/7g30/7g22/6g124/eg35/df9g33/efbg16/eg13/9ffffffff7",
  "fffff7g23/dg29/7fffff7g11/7g359/7g23/7g181/7fffffffffbfffffffbg15/5f7g27/7g25/3fffbf9d",
  "g20/bg24/7g55/bg26/7g11/eg11/1f1g27/7g25/3fffafffffff9g22/7bg15/b7bg90/9fff6g47/7g25/9",
  "fffff9g22/3fffff7g59/5dg45/7g66/7g16/7g17/7f9g69/7g28/3ffffffffbffeg48/eg10/7g11/eg102",
  "/7g103/dfffffdfffffdg140/ef7fffffffffbf3g45/1f3fffff3fffefffffffbg243/eg47/7g47/7g11/e",
  "eg65/6g14/"]

/-- Packed bitset 63 in the quad geo3r05pos y certificate. -/
noncomputable def certificateQuadGeo3R05PosYMask63 : Nat := sunMask% [
  "g333/eg10/bf99g45/efdg16/9g11/9g225/eg37/9g33/efbg18/9g11/9ffffffff7fffff7g53/efffff6g",
  "11/6g132/7g23/7g41/efffff6g17/6g160/7fbg33/7g13/bg17/bg123/bfffffffbg15/7g61/9dg20/bg8",
  "0/bg26/7g25/9g53/bfffbfbfffff9g21/b7bg17/bg90/9fff7g47/7g25/9fffff9g88/dg46/7g175/dg26",
  "/3fffffffbbg15/7g35/6g10/7ffffff7g28/7g116/dg65/dfffffdfffffdg154/bg47/bfffffbg11/bg29",
  "1/7g108/eg17/6g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R05PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R05PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R05PosYMask2
private noncomputable def m5 : Nat := certificateQuadGeo3R05PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo3R05PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R05PosYMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R05PosYMask6
private noncomputable def m9 : Nat := certificateQuadGeo3R05PosYMask7
private noncomputable def m10 : Nat := certificateQuadGeo3R05PosYMask8
private noncomputable def m11 : Nat := certificateQuadGeo3R05PosYMask9
private noncomputable def m12 : Nat := certificateQuadGeo3R05PosYMask10
private noncomputable def m13 : Nat := certificateQuadGeo3R05PosYMask11
private noncomputable def m14 : Nat := certificateQuadGeo3R05PosYMask12
private noncomputable def m14c0 : Nat := certificateQuadGeo3R05PosYMask13
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R05PosYMask14
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R05PosYMask15
private noncomputable def m21 : Nat := certificateQuadGeo3R05PosYMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R05PosYMask17
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := certificateQuadGeo3R05PosYMask18
private noncomputable def m26 : Nat := certificateQuadGeo3R05PosYMask19
private noncomputable def m27 : Nat := certificateQuadGeo3R05PosYMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo3R05PosYMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R05PosYMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R05PosYMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R05PosYMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R05PosYMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R05PosYMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R05PosYMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R05PosYMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R05PosYMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R05PosYMask30
private noncomputable def m37 : Nat := certificateQuadGeo3R05PosYMask31
private noncomputable def m38 : Nat := certificateQuadGeo3R05PosYMask32
private noncomputable def m39 : Nat := certificateQuadGeo3R05PosYMask33
private noncomputable def m40 : Nat := certificateQuadGeo3R05PosYMask34
private noncomputable def m41 : Nat := certificateQuadGeo3R05PosYMask35
private noncomputable def m42 : Nat := certificateQuadGeo3R05PosYMask36
private noncomputable def m43 : Nat := certificateQuadGeo3R05PosYMask37
private noncomputable def m44 : Nat := certificateQuadGeo3R05PosYMask38
private noncomputable def m45 : Nat := certificateQuadGeo3R05PosYMask39
private noncomputable def m46 : Nat := certificateQuadGeo3R05PosYMask40
private noncomputable def m47 : Nat := certificateQuadGeo3R05PosYMask41
private noncomputable def m48 : Nat := certificateQuadGeo3R05PosYMask42
private noncomputable def m48c0 : Nat := certificateQuadGeo3R05PosYMask43
private noncomputable def m49 : Nat := certificateQuadGeo3R05PosYMask44
private noncomputable def m50 : Nat := certificateQuadGeo3R05PosYMask45
private noncomputable def m51 : Nat := certificateQuadGeo3R05PosYMask46
private noncomputable def m52 : Nat := certificateQuadGeo3R05PosYMask47
private noncomputable def m53 : Nat := certificateQuadGeo3R05PosYMask48
private noncomputable def m54 : Nat := certificateQuadGeo3R05PosYMask49
private noncomputable def m55 : Nat := certificateQuadGeo3R05PosYMask50
private noncomputable def m56 : Nat := certificateQuadGeo3R05PosYMask51
private noncomputable def m57 : Nat := certificateQuadGeo3R05PosYMask52
private noncomputable def m58 : Nat := certificateQuadGeo3R05PosYMask53
private noncomputable def m59 : Nat := certificateQuadGeo3R05PosYMask54
private noncomputable def m60 : Nat := certificateQuadGeo3R05PosYMask55
private noncomputable def m61 : Nat := certificateQuadGeo3R05PosYMask56
private noncomputable def m62 : Nat := certificateQuadGeo3R05PosYMask57
private noncomputable def m63 : Nat := certificateQuadGeo3R05PosYMask58
private noncomputable def m64 : Nat := certificateQuadGeo3R05PosYMask59
private noncomputable def m65 : Nat := certificateQuadGeo3R05PosYMask60
private noncomputable def m66 : Nat := certificateQuadGeo3R05PosYMask61
private noncomputable def m67 : Nat := certificateQuadGeo3R05PosYMask62
private noncomputable def m68 : Nat := certificateQuadGeo3R05PosYMask63

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [81883, 28286, 92299, 27232, 28313, 123592, 51653, 8498, 70008, 76673, 69982, 224057, 95795,
    27435, 8297, 154335, 27457, 20402, 31752, 51879, 95826, 20653, 48038, 120427, 59223, 35660,
    45750, 50801, 25411, 476, 136219, 173459, 85193, 120002, 269038, 163153, 190701, 229174, 8597,
    76728, 21350, 9540, 154788, 1289, 1532, 71697, 28749, 25691, 92719, 52338, 8964, 48522,
    212514, 50141, 9198, 102672, 203407, 310098, 137782, 118304, 166482, 178983, 21338, 26053,
    71083, 52859, 110315, 52774, 59914, 257323, 151058, 49552, 93367, 82942, 71116, 104523, 71005,
    25875, 70591, 110069, 82660, 194220, 131052, 93056, 28932, 39742, 145289, 59781, 995, 243862,
    241236, 76799, 27744, 198715, 95954, 9340, 224210, 59793, 60411, 95726, 156659, 241856, 94507,
    52374, 9218, 144460, 145622, 60040, 862, 96045, 82252, 165822, 300550, 166627, 253963, 137243,
    218219, 142888, 54296, 118326, 155175, 156938, 168102, 185699, 50155, 168368, 124193, 137129,
    144316, 145733, 235712, 86824, 61919, 129945, 144633, 141364, 53298, 205013, 208038, 33807,
    135420, 260760, 48820, 37327, 175307, 171902, 156824, 28895, 52878, 96064, 104608, 100479,
    102878, 302956, 77189, 141347, 110472, 146744, 23032, 286531, 248252, 118346, 280450, 241365,
    157838, 71921, 190733, 10650, 10200, 228403, 191208, 254014, 172332, 278007, 108849, 204135,
    77130, 249776, 146067, 190600, 49604, 54568, 40558, 288787, 100325, 289014, 154749, 124081,
    36810, 172364, 129980, 123125, 11949, 94239, 97009, 254088, 120722, 93124, 117075, 53814,
    208515, 303777, 4867, 168494, 30355, 165858, 158335, 158345, 246106, 63204, 100937, 213586,
    26784, 48957, 48673, 151607, 290738, 40768, 96552, 107682, 91682, 12531, 13538, 199667,
    152509, 199707, 122191, 91702, 143510, 256949, 103497, 112619, 103527, 117429, 51048, 11597,
    102180, 269322, 112009, 83890, 72370, 138865, 152139, 184546, 123626, 53689, 111331, 119040,
    95332, 96956, 78009, 100778, 32027, 229344, 240571, 11956, 167139, 199822, 132059, 222749,
    157964, 128993, 53774, 141567, 97149, 41654, 48883, 97216, 82023, 29827, 240822, 93692,
    102971, 207150, 121759, 276537, 147565, 93748, 46346, 83731, 12312, 111603, 87024, 180472,
    137257, 256054, 4149, 61646, 30514, 156983, 135466, 225032, 75540, 36023, 13469, 237536,
    280439, 242244, 131966, 165874, 103461, 21601, 109472, 182304, 186127, 112409, 172582, 163987,
    246140, 306343, 41002, 145859, 86685, 72287, 112548, 12694, 12715, 12739, 48699, 246317,
    216927, 37116, 97708, 56040, 73051, 63651, 2954, 232544, 119266, 12881, 46497, 87165, 188396,
    87398, 81189, 3069, 152741, 241943, 32861, 22528, 95361, 183721, 199590, 219676, 216364,
    55038, 97343, 40766, 63364, 124441, 62468, 193840, 5022, 79906, 116679, 138437, 5027, 4315,
    22728, 152420, 204945, 77321, 263487, 213628, 246021, 97646, 294135, 265582, 37832, 119288,
    102203, 319354, 216458, 181056, 97877, 129645, 232608, 315785, 139309, 105649, 97934, 304518,
    181099, 307595, 296077, 321459, 320830, 276124, 252568, 82540, 101155, 34502, 34524, 14491,
    214780, 285373, 137451, 191605, 155395, 132444, 64756, 200286, 5369, 263948, 84114, 64901,
    306814, 235178, 214874, 292908, 147841, 81355, 64945, 274465, 194591, 304568, 312186, 164324,
    256106, 256360, 191755, 290942, 152955, 184681, 312409, 314499, 291023, 164355, 257976,
    242566, 137549, 285379, 287677, 291991, 73369, 143951, 184371, 88014, 287230, 34580, 31009,
    302348, 250265, 319139, 148466, 66068, 190798, 73493, 37888, 310251]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [296172, 215048, 194757, 212656, 170261, 15432, 231075, 309849, 303098, 286657, 205393, 136857,
    56287, 88327, 302030, 229751, 310269, 181250, 304634, 242772, 31089, 112916, 296736, 118808,
    300736, 242827, 310286, 295273, 298080, 94878, 239607, 193908, 246749, 84304, 93185, 236320,
    297949, 325887, 278462, 143520, 133421, 27981, 15668, 186935, 15708, 209518, 281969, 303959,
    207066, 201017, 215145, 313525, 235412, 281493, 305442, 246784, 176949, 222794, 177037,
    130101, 323850, 222957, 195079, 148565, 238417, 298201, 177166, 129554, 180823, 257381,
    298210, 296245, 238479, 272781, 197296, 258185, 153215, 94036, 130132, 43623, 43632, 136404,
    313487, 135798, 325894, 277800, 250776, 88788, 235642, 129213, 43761, 201381, 226361, 246940,
    133793, 117589, 289397, 279253, 160783, 250917, 267326, 233718, 31182, 7066, 294644, 16428,
    312303, 275950, 43958, 266367, 16444, 126432, 174389, 164744, 248616, 143398, 273819, 89005,
    279137, 113705, 325910, 161994, 299787, 297389, 227293, 210437, 79795, 115094, 303402, 115110,
    183122, 190309, 99112, 221157, 108394, 167762, 162265, 127381, 259197, 99225, 295491, 217876,
    18548, 310347, 196024, 325928, 222099, 18598, 325951, 188091, 247609, 311234, 192458, 272119,
    188154, 18871, 320395, 153744, 221325, 31567, 270895, 311338, 285787, 192519, 45349, 213909,
    178598, 202991, 74340, 178647, 288175, 310418, 156231, 211838, 243832, 162834, 231723, 228786,
    221476, 183460, 286015, 292518, 310444, 153873, 94114, 228805, 294495, 293930, 295878, 192559,
    249706, 58676, 325782, 323430, 272173, 267970, 192564, 211017, 315988, 228954, 58819, 292549,
    249683, 45662, 325136, 91118, 69856, 33182]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8092]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8092]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47080, 28302, 51565, 165445, 58993, 203143, 35593, 74690, 173473, 192608, 20322, 51589, 47155,
    206335, 204289, 59106, 141176, 75898, 301, 79221, 50762, 20438, 168669, 217503, 70083, 48378,
    85134, 31790, 107452, 145160, 228202, 217460, 27370, 33271, 115903, 95872, 59406, 85238,
    249729, 74797, 154566, 107501, 33509, 33467, 223599, 79627, 51693, 28562, 222330, 21134,
    94600, 128240, 39235, 59997, 3090, 70443, 217145, 47408, 212091, 181842, 109876, 71189,
    120278, 142845, 76141, 52486, 21683, 85367, 154801, 22190, 100357, 185619, 27521, 276683,
    207964, 85558, 92547, 198697, 27655, 35626, 96205, 48589, 197212, 932, 102623, 80222, 175209,
    172181, 207089, 198095, 27862, 20358, 123146, 100721, 52405, 29431, 54249, 85514, 39506,
    174734, 259506, 138295, 29196, 10266, 152188, 47205, 1025, 168072, 76962, 80533, 33612,
    308138, 154667, 4789, 138908, 10914, 143064, 75288, 213485, 26534, 29638, 172310, 185095,
    175494, 116214, 48726, 39673, 102606, 205879, 168829, 100438, 228382, 86202, 110875, 110614,
    91550, 11216, 96124, 173968, 48858, 179263, 172434, 95356, 63109, 11401, 141392, 218114,
    80898, 62220, 107800, 234985, 212638, 47779, 55225, 63852, 205089, 63318, 119247, 197648,
    147110, 235087, 4107, 13913, 242077, 143081, 146442, 112420, 112438, 158793, 41791, 49058,
    222982, 193748, 138808, 22861, 22900, 230961, 231487, 22479, 96327, 112095, 129917, 11315,
    124864, 63091, 123172, 100798, 81968, 26769, 144221, 237090, 289047, 240156, 3600, 63161,
    3675, 79981, 63769, 199608, 37423, 218495, 94690, 188488, 100915, 30406, 34310, 37501, 63261,
    37526, 240447, 86986, 48943, 242165, 103423, 152253, 35354, 4170, 199108, 35269, 116658,
    197104, 81143, 175804, 135479, 13992, 12574, 34366, 93773, 97541, 155054, 249891, 22820,
    102463, 96734, 112585, 103519, 96825, 199732, 2915, 55480, 118369, 252514, 211978, 22111,
    96893, 23712, 56090, 83974, 131545, 4759, 300466, 141719, 64205, 283194, 297614, 214614,
    205178, 244067, 82076, 311418, 225303, 14315, 274365, 250029, 291708, 64783, 321504, 105949,
    235189, 321314, 245197, 65152, 307823, 302310, 65639, 190743, 76365, 233083, 176453, 301774,
    233218, 263112, 299693, 309522, 218604, 31083, 205388, 231745, 303082, 283283, 250440, 295620,
    6150, 306903, 88528, 238281, 309381, 125839, 274740, 233446, 51290, 276857, 300782, 259848,
    140151, 325964, 179686, 311528, 170507, 248033, 220535, 276202, 263594, 148900, 264502,
    209763, 261035, 295045, 280992, 275922, 318271, 226471, 135601, 288449, 312776, 58233, 103821,
    183972, 213256, 174616, 319021, 106860, 244286, 24842, 281292, 262964, 35412, 119688, 188164,
    227575, 202942, 323413, 127918, 171637, 99943, 74389, 203006, 293907, 197928, 101647, 285900,
    268061, 100192]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25271, 8108, 32261, 35510, 115807, 38711, 213921, 55, 203190, 8262, 204111, 130972, 49813,
    193437, 266590, 203156, 70193, 8430, 184920, 32729, 25496, 45742, 35220, 231905, 163140,
    110295, 85582, 203207, 49909, 217065, 59748, 28372, 207711, 92734, 237480, 141276, 76939,
    74643, 104444, 52584, 277479, 26147, 10906, 224441, 45763, 8436, 100244, 145610, 1469, 59620,
    85447, 45974, 76852, 1648, 120434, 203266, 10314, 204980, 191226, 146023, 124068, 104586,
    41269, 132127, 282, 102573, 59157, 36458, 245971, 9675, 47221, 92531, 47717, 60116, 76017,
    151186, 52756, 46213, 76959, 70467, 96002, 59875, 60743, 218689, 94201, 26449, 261143, 232012,
    3662, 124370, 249911, 155351, 41598, 49939, 95821, 28507, 482, 25836, 273883, 60021, 213351,
    223830, 82450, 123111, 120047, 60198, 110161, 60348, 102037, 274033, 131290, 208016, 211334,
    23106, 152197, 268556, 85972, 94674, 175656, 105126, 192853, 4940, 218005, 224802, 96617,
    104916, 111952, 11557, 257282, 4701, 63030, 105851, 324256, 305282, 325970, 42534, 300661,
    15460, 43004, 160495, 6369, 233465, 292038, 153240, 160562, 220597, 56855, 304028, 275200,
    92969, 270601, 121285, 234513, 99600, 306663, 150180, 69541, 171687, 69603, 255976, 183596,
    302614, 45638]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R05.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo3R05PosY_c6` for the quad geo3r05pos y case. -/
noncomputable def quadGeo3R05PosY_c6 : List Nat :=
  [22, 69882, 25271, 115807, 39182, 35510, 35856, 35154, 38711, 8262, 35532, 130972, 203156,
    20473, 184920, 153982, 231905, 70193, 79243, 207711, 45771, 217065, 76939, 25496, 25836,
    130381, 59620, 28372, 28507, 74643, 60157, 9408, 277479, 198726, 231806, 82776, 36458, 217676,
    85447, 203266, 198785, 168927, 154685, 104771, 104444, 184468, 145373, 47717, 223830, 76016,
    46213, 60198, 95918, 84925, 141276, 76210, 54267, 261143, 29242, 3662, 155351, 132127, 306286,
    41598, 92306, 95821, 60001, 60021, 21655, 9686, 52756, 76852, 1648, 102037, 151259, 144474,
    124068, 54348, 241788, 123963, 41269, 2515, 184862, 197221, 86541, 2644, 222660, 49016,
    205792, 246287, 263711, 80023, 310602, 193696, 154146, 219708, 246167, 11557, 26256, 5119,
    4701, 105851, 23814, 325970, 325999, 191740, 179528, 254538, 324812, 220550, 140504, 135589,
    162250, 150181, 150213, 309087, 171687, 234792, 302614]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, 1) (1, 0, 1) quadGeo3R05PosY_c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22, 69882, 25271, 8108, 20161, 115807, 35856, 55, 20205, 35842, 35532, 109897, 184920, 47130,
    69934, 25913, 130381, 49813, 282, 70193, 60157, 28507, 207711, 213539, 48104, 82776, 45955,
    59730, 85447, 21562, 102591, 231806, 224441, 172016, 247, 95821, 32320, 247956, 184468,
    145373, 1124, 198805, 52826, 60198, 271209, 26449, 77909, 54267, 146023, 29242, 166573, 3662,
    2644, 12194, 306286, 5119, 248628, 245971, 60104, 224136, 224154, 217676, 21655, 92531, 9960,
    244790, 102841, 85617, 25866, 95918, 21519, 151259, 60906, 274033, 131288, 26147, 100653,
    208016, 77455, 158174, 144474, 131479, 54657, 184862, 53856, 145018, 205792, 96617, 97415,
    124815, 310602, 86084, 158459, 121826, 63977, 11608, 87378, 23814, 222488, 179528, 326006,
    323196, 43006, 312215, 211493, 153240, 324812, 326016, 277574, 170608, 149061, 7030, 135589,
    226556, 271170, 69541, 178844, 183596, 74511]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74537, 25271, 8108, 20161, 203190, 55, 35856, 32658, 204111, 25807, 59207, 35551, 247, 8430,
    266590, 130972, 20765, 69934, 49813, 91135, 269, 163140, 45734, 8262, 45955, 206549, 32729,
    211167, 52584, 222162, 1124, 38711, 59834, 145610, 92531, 59620, 237484, 277479, 224441,
    102573, 59157, 118596, 28507, 82776, 247956, 223830, 21562, 271209, 77909, 294004, 146023,
    32320, 36458, 8436, 273883, 100244, 245969, 1269, 47717, 52756, 52826, 151777, 76852, 70467,
    28626, 60157, 47741, 137139, 60198, 120434, 203266, 38741, 185071, 26449, 274033, 231995,
    93583, 144474, 3662, 124370, 101732, 155351, 95821, 224136, 224154, 244790, 60116, 29107,
    25866, 102741, 230391, 102591, 110161, 116160, 218689, 80846, 131290, 77455, 211334, 131479,
    166573, 54657, 268556, 214413, 55887, 124906, 97084, 265401, 184862, 277356, 285327, 224656,
    97279, 218005, 224802, 194335, 50999, 249813, 96617, 97415, 4393, 111836, 266750, 155315,
    146455, 111952, 172628, 121826, 55523, 71642, 5166, 188401, 228302, 75646, 103647, 324256,
    23814, 222488, 220113, 66097, 300661, 88185, 298942, 43004, 193029, 274848, 312215, 153240,
    173010, 326016, 277574, 7030, 183596, 302614]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [47080, 8108, 25271, 28302, 51565, 75799, 203143, 32257, 49813, 55, 51589, 20322, 32658, 47155,
    213921, 203190, 38711, 266590, 91135, 35913, 204111, 25807, 8262, 130972, 76939, 297, 74713,
    8430, 85134, 150913, 45734, 74793, 107452, 142809, 59406, 154566, 51693, 28372, 163140,
    217503, 141204, 244575, 33467, 222330, 36458, 50762, 306323, 104444, 107501, 32729, 273883,
    228202, 100244, 224154, 137985, 142845, 104600, 9675, 52305, 237480, 48378, 33271, 3090,
    244790, 120434, 276683, 95821, 60104, 48726, 71208, 1469, 21683, 52756, 123111, 76852, 80533,
    33612, 203266, 59157, 47205, 213351, 35626, 102361, 70443, 76017, 85582, 48589, 110131,
    308138, 52543, 277479, 277688, 60893, 28507, 8436, 245969, 198697, 100721, 29431, 54249,
    30000, 59620, 70830, 28626, 107505, 222637, 151021, 94201, 10914, 231995, 278055, 136230,
    146970, 49939, 110276, 110295, 39673, 59834, 145610, 102606, 52584, 60116, 1596, 230412,
    102590, 27521, 180616, 241852, 80572, 207161, 60743, 26449, 131290, 259506, 151942, 26534,
    224441, 146233, 175494, 246126, 158793, 55480, 151130, 123146, 47717, 47416, 223830, 151186,
    240176, 76959, 29107, 52665, 168829, 151785, 1648, 47741, 59875, 185619, 174734, 229235,
    60182, 80222, 91401, 138477, 154889, 232012, 168959, 27862, 10266, 152197, 22479, 123963,
    166573, 116957, 124864, 142259, 179249, 172434, 95356, 55887, 80898, 124370, 158376, 63852,
    96617, 242077, 50281, 144555, 248323, 62718, 136354, 111952, 61823, 252514, 52405, 116229,
    102741, 60198, 131384, 274033, 80846, 51188, 77455, 11049, 85779, 41206, 173756, 131479,
    146261, 54637, 96325, 102887, 268556, 100798, 94674, 97084, 144221, 116589, 120557, 204813,
    79981, 62220, 277356, 102945, 237807, 63261, 55965, 124917, 22591, 224656, 129444, 232420,
    22635, 41768, 224806, 37598, 29897, 104810, 50999, 97364, 50877, 294581, 97415, 211395,
    132067, 102138, 194355, 129728, 62641, 219502, 30560, 284806, 137358, 263211, 112438, 175804,
    244044, 146455, 63945, 169639, 93773, 49049, 97541, 249911, 72292, 81163, 155351, 122197,
    91717, 11557, 2915, 257282, 224971, 116725, 121826, 246324, 4505, 55523, 112042, 146685,
    46525, 5147, 5166, 56090, 228302, 4759, 317851, 244067, 82076, 310672, 325555, 132396, 324256,
    65067, 5498, 299295, 325970, 310690, 76365, 303591, 160090, 283677, 299693, 300661, 88185,
    297066, 308761, 298942, 279634, 193013, 160495, 6369, 125927, 316165, 233457, 133426, 207541,
    300782, 226279, 310638, 274848, 280960, 310062, 311528, 173010, 160562, 326016, 220535,
    113478, 235450, 246947, 282071, 160742, 24531, 88937, 7030, 113520, 312776, 244286, 106868,
    262943, 262964, 255899, 227575, 156168, 150180, 326037, 69541, 270973, 185342, 183596, 156396,
    100192]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35097, 8122, 203134, 35593, 92352, 138011, 25241, 184048, 230848, 92372, 48507, 203207, 228310,
    9276, 93277, 102573, 499, 167172, 70078, 45763, 47398, 163320, 46213, 110176, 145582, 269122,
    60157, 23123, 199001, 230262, 294575, 224846, 172628, 105404, 208635, 101078, 64488, 173627,
    107287]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [25241, 82181, 35593, 115807, 79221, 249729, 203156, 70078, 141176, 59106, 35220, 120278, 91143,
    25496, 203207, 92531, 228310, 10906, 47221, 197212, 198095, 32320, 49909, 20438, 116212,
    76141, 52416, 45974, 38902, 154667, 9772, 261143, 70403, 20358, 45763, 71189, 59997, 9316,
    82450, 46213, 100357, 932, 207964, 128240, 10314, 53147, 269288, 75288, 29226, 199001, 3662,
    102573, 27370, 70083, 39235, 118212, 110176, 39506, 100438, 269122, 181842, 120047, 39627,
    110161, 60250, 204980, 191226, 23106, 123172, 81968, 197221, 4940, 152259, 35269, 12574,
    34366, 27913, 93250, 211955, 245500, 41590, 272272, 131545, 101078, 64488, 305282, 276857,
    282712, 238393, 292038, 148497, 187166, 263293, 276202, 316006, 275200, 202628, 117993, 99568,
    234513, 107287, 171687, 69603, 239349]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [203134, 82181, 74537, 20161, 35593, 92352, 192608, 79221, 25706, 59207, 206549, 203156, 47187,
    59106, 269, 92531, 32320, 25913, 1124, 102573, 100418, 145453, 52416, 22190, 32408, 77909,
    118596, 109876, 25820, 39235, 247956, 9316, 21562, 100357, 932, 154667, 207964, 218689,
    294004, 75288, 29226, 124357, 197648, 70083, 71189, 59997, 120278, 203328, 1269, 76141,
    100438, 145582, 60157, 52258, 199001, 123172, 97279, 194335, 2847, 35269, 102123, 4393, 27913,
    37693, 172628, 208635, 272272, 230961, 103647, 98598, 250331, 88528, 27061, 282712, 194004,
    312215, 326054, 263293, 276202, 173114, 209763, 118858, 74510]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [204280, 94143, 8122, 69907, 203134, 74537, 20161, 138011, 59207, 91143, 92352, 157515, 109927,
    92372, 203207, 269, 184467, 206549, 32706, 32320, 108577, 92531, 38902, 41183, 163320, 1124,
    100418, 145453, 52416, 163308, 218689, 143788, 269288, 93277, 217461, 1025, 52358, 93358,
    70902, 9121, 145582, 60157, 294004, 230262, 294575, 54688, 86045, 244002, 2643, 112331,
    117200, 4025, 194335, 179148, 102123, 103647, 214835, 250331, 88528, 280802, 299107, 274814,
    249353, 203847, 118858]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [22, 69882, 47949, 92299, 192608, 47155, 74690, 28313, 59007, 165445, 173473, 203141, 51653,
    35532, 25405, 100214, 20402, 206335, 48378, 79243, 50801, 217460, 95821, 282, 301, 25595,
    70193, 38852, 51716, 27370, 70083, 48038, 141176, 207711, 50760, 104155, 136219, 171834,
    223599, 25665, 129304, 32387, 130477, 184920, 39374, 36458, 183636, 74633, 108582, 138142,
    33509, 129590, 249729, 28562, 257649, 50833, 9686, 95918, 228286, 198726, 80549, 151058,
    48104, 145281, 128240, 231806, 25689, 198805, 46213, 185640, 198755, 218192, 204622, 76016,
    48520, 60021, 217676, 1260, 70812, 145296, 116120, 156699, 76141, 52878, 797, 1289, 52859,
    21153, 85617, 204135, 219279, 912, 181842, 95726, 9772, 21655, 145373, 79200, 47295, 173768,
    102816, 85447, 217568, 76159, 245971, 1532, 85365, 82863, 71697, 100341, 76962, 22190, 94507,
    8964, 120646, 3151, 71258, 39980, 71804, 54265, 53173, 144617, 27778, 157913, 96124, 163400,
    75416, 175307, 254014, 259588, 218495, 94690, 47793, 117300, 35277, 182304, 297720, 158438,
    33008, 103497, 12694, 96205, 61862, 219310, 84925, 96209, 83424, 60743, 100479, 151259, 4789,
    60906, 92547, 151887, 110482, 143064, 21811, 61273, 142892, 10370, 265550, 205013, 141378,
    54348, 110614, 198081, 29242, 197070, 91550, 121449, 2237, 131418, 74770, 71377, 235010,
    30093, 145822, 1837, 181695, 157802, 116461, 146175, 11197, 137095, 206086, 119127, 61512,
    246362, 94214, 11216, 231487, 22402, 30193, 10601, 237609, 152197, 173968, 48858, 35996,
    41269, 219573, 36810, 72073, 277305, 41313, 197217, 53830, 3662, 138643, 37423, 188348, 2644,
    249880, 100915, 12194, 245136, 232402, 205792, 124484, 62544, 211305, 138437, 232527, 224868,
    222381, 33924, 130811, 179044, 81143, 146442, 112438, 40949, 21628, 14010, 169128, 249901,
    86084, 36045, 34382, 219708, 193748, 81163, 213628, 169473, 246021, 37095, 265295, 211978,
    101017, 37784, 87378, 217687, 81191, 12929, 116212, 145544, 38877, 96285, 4772, 138512, 26147,
    100653, 304503, 131299, 204671, 207089, 129827, 169526, 110685, 208057, 246093, 271451,
    301203, 235037, 85887, 248601, 21915, 204746, 80638, 53087, 219440, 289874, 184862, 97149,
    112242, 3675, 29827, 13865, 165858, 212638, 86561, 237806, 63246, 61646, 199108, 131527,
    124441, 62459, 49003, 165547, 63918, 141647, 109474, 237697, 77323, 112420, 72222, 72984,
    252747, 12572, 63945, 154401, 145869, 237009, 71583, 156525, 235589, 22820, 96734, 131761,
    112619, 96799, 103519, 204192, 96812, 241272, 265582, 120815, 155372, 37134, 286273, 13660,
    55557, 163784, 47811, 46497, 4620, 175419, 141266, 74934, 274218, 305210, 291318, 172003,
    121482, 97216, 158295, 213594, 55082, 141611, 121765, 96566, 239488, 111672, 193490, 102158,
    222462, 131738, 62718, 306341, 34366, 41477, 49086, 246167, 216927, 141662, 306286, 138460,
    30617, 138865, 231031, 324371, 141810, 236825, 319369, 143245, 258887, 14315, 310881, 205226,
    208844, 98073, 194115, 196418, 252560, 266846, 326077, 108696, 305245, 264094, 322678, 232914,
    148089, 106175, 159578, 65290, 250133, 98584, 326084, 106228, 159718, 42394, 310946, 307809,
    326108, 179528, 209100, 173610, 323526, 154220, 65675, 159803, 301272, 204211, 203730, 170018,
    91922, 159998, 214949, 322808, 246629, 233218, 289258, 286122, 226128, 296736, 176706, 112980,
    269647, 250440, 295620, 6150, 56435, 298080, 192993, 310993, 236308, 133296, 306981, 311022,
    276830, 309381, 125839, 307003, 304703, 190845, 250534, 258106, 274934, 211493]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [323860, 311076, 271358, 130132, 136404, 140412, 153274, 175030, 92049, 261115, 320024, 195230,
    133689, 311111, 173024, 297140, 276951, 235653, 318243, 282071, 261035, 117589, 279253,
    313834, 238566, 275922, 318271, 31168, 16409, 250938, 143378, 135589, 288449, 226556, 174391,
    279137, 113705, 201511, 38154, 326112, 195444, 259393, 137703, 282117, 184233, 197535, 299461,
    228671, 67929, 7380, 122287, 215517, 316677, 264650, 293601, 287965, 311182, 78744, 114559,
    179824, 294049, 17119, 226989, 155896, 161637, 241225, 44404, 7783, 317770, 134500, 119521,
    284042, 244518, 265984, 221067, 243258, 312652, 24736, 114659, 305719, 247324, 210213, 121139,
    195835, 179867, 187831, 212018, 44550, 311214, 295965, 293638, 271142, 114767, 171074, 179891,
    149837, 247466, 180563, 178143, 31520, 58459, 295491, 304172, 308067, 68955, 262881, 58470,
    289737, 262911, 227438, 293785, 326140, 106860, 212884, 211734, 312729, 322611, 299595,
    302841, 307377, 127766, 309779, 265074, 101449, 245335, 180077, 101475, 311310, 183338, 19195,
    107070, 287501, 69389, 101532, 222141, 319430, 35475, 291787, 115496, 202874, 216857, 104016,
    268135, 19348, 107180, 307834, 102002, 92236, 302960, 171637, 306212, 285828, 107271, 321736,
    221492, 288592, 102303, 91020, 150572, 216196, 268480, 58676, 253245, 289853, 272173, 100032,
    45513, 150609, 288226, 58785, 295150, 118096, 178844, 308117, 183549, 156352, 185569, 118133,
    100200, 256337]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [8092]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 4, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8092]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 4, -3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [81883, 79159, 39165, 240044, 25234, 35870, 35183, 49813, 39182, 20205, 69934, 25312, 35842,
    92699, 20322, 35154, 51565, 28333, 115919, 192649, 20161, 204289, 207890, 82776, 185593,
    20473, 217024, 115903, 47130, 45750, 109897, 8330, 51981, 51693, 92306, 150812, 153982, 32752,
    198530, 8695, 198566, 74797, 231905, 82660, 76694, 93317, 32672, 36408, 248226, 241887, 70755,
    9960, 145396, 35639, 102841, 207809, 59223, 48559, 71691, 145086, 102591, 59888, 96092,
    184468, 26061, 109987, 74863, 52913, 70591, 102037, 151868, 311373, 221719, 25895, 146077,
    85770, 230978, 131233, 143796, 158400, 249846, 116783, 22958, 116057, 76120, 59730, 85588,
    9010, 25866, 258738, 1914, 96292, 221613, 198902, 131288, 231996, 218219, 77268, 10703,
    184517, 40790, 72162, 50258, 79452, 146413, 116672, 37645, 263211, 120598, 128392, 213601,
    76317, 104864, 41470, 156543, 158135, 41064, 185975, 9205, 245993, 9218, 39581, 48476, 82947,
    168072, 38806, 1375, 168829, 28745, 108900, 83096, 224510, 168448, 60844, 172156, 185075,
    92506, 82491, 141347, 156724, 137243, 54288, 120084, 248096, 152121, 104652, 100530, 224244,
    224343, 40565, 120290, 171902, 217281, 54659, 117135, 314198, 199612, 232388, 168495, 55003,
    112305, 208655, 287119, 102945, 37501, 12430, 21995, 22714, 197104, 249921, 104856, 199356,
    260497, 40994, 104915, 152596, 22056, 254100, 97632, 218567, 46173, 104946, 11597, 63977,
    75581, 152737, 119080, 311416, 307865, 64458, 250029, 5248, 191740, 300641, 276421, 244626,
    325084, 319686, 235278, 15090, 266957, 176694, 125766, 221941, 293267, 42807, 297866, 195163,
    170507, 88675, 143343, 220550, 302445, 250792, 254978, 201471, 164726, 16379, 78679, 312303,
    272891, 238648, 56885, 312091, 45285, 284565, 227725, 299633, 19395, 323413, 46961, 312123,
    107219, 307435, 301582, 307451]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 4, -3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [8092]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, -5) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8092]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, -7) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [154532, 198450, 123734, 47306, 27325, 75037, 82202, 192678, 32312, 173693, 35593, 203224, 1322,
    52648, 9934, 311444, 76818, 168767, 9676, 76844, 71068, 207726, 156659, 9784, 211318, 75539,
    82322, 400, 145143, 184090, 59620, 1897, 212514, 21554, 59860, 60412, 102863, 124016, 198972,
    213104, 104232, 231828, 103275, 105255, 206440, 236964, 146448, 23637, 102162, 203463, 51048,
    12829, 94732, 316811, 257837, 264057, 104306, 218846, 65307, 305173, 98756, 193013, 16117,
    317640, 250923, 56904, 234550, 234575, 108454, 178552]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, -7) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [28286, 25487, 123734, 25380, 27325, 25820, 236045, 75037, 79221, 102606, 82826, 145234, 156659,
    28343, 9676, 91302, 60157, 173693, 60412, 9784, 400, 102649, 223014, 248628, 52648, 174734,
    211318, 193840, 158459, 184090, 1322, 21554, 52440, 244422, 198972, 21788, 49604, 231828,
    104663, 158058, 30406, 129378, 257004, 236964, 204347, 83271, 146448, 72291, 112585, 124817,
    51048, 316811, 257837, 208867, 104306, 305173, 76365, 16117, 303186, 99674, 108454, 275661]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, -5) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [81883, 27232, 47080, 28286, 35856, 39182, 20205, 20161, 35842, 35154, 20322, 51565, 69934,
    25380, 51693, 35593, 69982, 70008, 115919, 47130, 59223, 79221, 20438, 75898, 204289, 130381,
    76825, 39235, 145234, 173459, 92306, 74797, 79627, 49552, 96022, 173693, 185619, 82776, 9960,
    60157, 21519, 59781, 47626, 156659, 82660, 25820, 115903, 102606, 116229, 205879, 91302,
    102841, 213539, 71189, 59997, 154790, 26061, 35639, 59730, 145622, 28749, 174734, 96092,
    25411, 184468, 9010, 70591, 168368, 75199, 175209, 261552, 286541, 110875, 120084, 86209,
    49604, 10711, 63769, 2577, 208515, 199707, 310602, 9218, 52486, 52338, 212514, 25866, 168829,
    244422, 311373, 110472, 21788, 138295, 218219, 213485, 219335, 135397, 152121, 172016, 228403,
    224343, 288787, 154749, 185095, 10266, 124081, 171888, 48916, 219676, 240822, 249415, 30406,
    36023, 76317, 249846, 102463, 222982, 112585, 63977, 97708, 120836, 37832, 208405, 83974,
    21338, 21350, 27655, 50141, 168072, 154825, 39506, 131288, 205781, 137243, 23032, 54306,
    131233, 21949, 100325, 86280, 2515, 3600, 86058, 217542, 175471, 216364, 232388, 86541,
    246106, 102945, 34310, 37501, 193840, 50258, 225032, 79452, 152420, 97465, 111747, 124815,
    260497, 228435, 40994, 122191, 130017, 138808, 254100, 124817, 282856, 246317, 142563, 55480,
    118369, 96893, 5119, 83890, 152737, 311418, 223721, 324089, 257837, 250029, 208867, 5248,
    23814, 78429, 14785, 300641, 148223, 65564, 244626, 76365, 233083, 15090, 98862, 251953,
    293267, 88528, 233559, 260545, 28041, 311528, 153215, 250649, 170507, 324812, 250762, 277574,
    250790, 264502, 149061, 259986, 43906, 284734, 312303, 252929, 135601, 155826, 252690, 303186,
    162226, 162250, 215888, 287447, 31516, 285739, 210528, 219091, 68905, 298455, 99351, 323413,
    45446, 231717, 293907, 307451, 310446, 228805, 255987, 297549, 128167, 228839]
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 4, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8092]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8092]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 8, -3) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [79159, 25234, 240044, 39165, 192649, 123734, 109897, 51981, 49813, 25487, 236045, 32752,
    231905, 217024, 33271, 153982, 82826, 223014, 9676, 207809, 198530, 241887, 203266, 20473,
    59106, 185593, 48559, 145086, 36736, 219290, 269262, 230978, 248628, 22958, 1322, 85588,
    21562, 258738, 198902, 172181, 206026, 104864, 41470, 156543, 158135, 47205, 245993, 52405,
    45955, 70443, 38806, 1375, 33612, 1914, 102037, 151868, 221613, 138908, 82491, 231996, 54288,
    120290, 158058, 168495, 287119, 40790, 111169, 263211, 152596, 51048, 158459, 230961, 64458,
    104306, 164282, 191740, 305173, 325084, 319686, 125766, 164648, 195163, 88675, 143343, 254978,
    267345, 272891, 238648, 56885]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25234, 39165, 28302, 25271, 115807, 32752, 236045, 51981, 109897, 476, 217065, 8498, 27435,
    27457, 1124, 123592, 20473, 49813, 39742, 198530, 82826, 1269, 47408, 54249, 156938, 59106,
    223014, 247956, 70443, 207992, 241236, 198902, 120427, 52374, 9540, 21562, 156824, 38806, 863,
    172181, 63161, 263211, 104864, 109876, 33271, 35660, 47205, 1025, 123146, 39673, 52405, 29431,
    93367, 71083, 45955, 77130, 52826, 9340, 33612, 59793, 102591, 218689, 124193, 138908, 274033,
    86824, 129945, 253963, 128262, 10200, 120290, 23298, 242077, 246287, 12665, 105373, 51048,
    158459, 241644, 269322, 230961, 225561, 108207, 220115, 184371, 220291, 317604, 254978, 99943,
    192564, 234792, 58819, 273738]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 8, -1) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [28286, 25234, 75791, 38703, 69934, 35856, 49813, 198450, 74569, 39182, 27325, 20322, 51693,
    35842, 92699, 20254, 47130, 142192, 183654, 33228, 38852, 59075, 25779, 217024, 33271, 198530,
    50760, 32752, 82776, 236918, 109897, 244575, 306323, 253919, 294986, 100263, 240082, 193971,
    248628, 39235, 130981, 51981, 39262, 130381, 108752, 74797, 28520, 118160, 183664, 1375,
    21439, 47177, 184090, 9676, 9218, 21134, 48054, 60117, 20829, 9237, 52486, 70443, 115990,
    9205, 100721, 102841, 22160, 39413, 96078, 224154, 245993, 102816, 59597, 85617, 212514, 1592,
    168072, 154801, 21562, 38806, 28617, 120646, 184468, 1269, 207992, 197212, 59914, 273759,
    145544, 48476, 28745, 130489, 213549, 59931, 38741, 25689, 45955, 36620, 168385, 85432,
    249769, 163203, 104501, 243862, 156659, 207964, 82660, 181828, 277492, 243872, 39837, 79655,
    110348, 145281, 71189, 1322, 80533, 36736, 80208, 70574, 9934, 229243, 31955, 76797, 96205,
    165707, 61073, 172016, 124635, 10689, 289012, 254014, 96213, 269262, 205951, 101696, 21722,
    198902, 26449, 92547, 102864, 131406, 131288, 34008, 137243, 199457, 72604, 110645, 168102,
    229507, 169526, 169243, 61068, 71377, 174875, 79897, 130567, 80608, 251894, 246360, 63085,
    241943, 22402, 190733, 111284, 86862, 171902, 23240, 72405, 108900, 173726, 169202, 60754,
    71258, 76194, 268533, 175419, 100653, 2018, 144617, 146805, 146824, 93440, 212125, 165853,
    61988, 110915, 120290, 30227, 180782, 168856, 48883, 55003, 179116, 124744, 72831, 61646,
    96566, 135470, 119260, 193498, 77321, 62718, 72976, 12665, 105373, 121823, 157017, 208593,
    141662, 155374, 104946, 124858, 228362, 135386, 185699, 145955, 60699, 246203, 207360, 50184,
    54265, 253963, 219335, 72589, 85754, 95220, 92762, 301203, 29591, 191208, 219612, 100778,
    32861, 11426, 53774, 217542, 112242, 158058, 97199, 54924, 232388, 63803, 4894, 182153,
    249415, 194257, 3855, 197643, 30481, 197662, 129009, 49016, 123667, 21995, 36019, 79906,
    102158, 249921, 83795, 152474, 104856, 107729, 26937, 111814, 104864, 266452, 311614, 104193,
    104915, 37732, 156559, 245495, 103052, 154196, 96804, 48699, 54108, 83341, 206684, 169490,
    51048, 158459, 120815, 118369, 11597, 146622, 101046, 269320, 271929, 120836, 12885, 4651,
    41145, 135501, 119080, 203481, 110472, 40011, 53173, 93583, 110875, 116845, 128403, 157839,
    53689, 53711, 163547, 172047, 116515, 175451, 100800, 29705, 97009, 297697, 163607, 172068,
    234972, 135886, 36968, 223687, 102942, 229384, 63144, 144526, 184862, 117135, 166753, 212638,
    144531, 103316, 217171, 105192, 221762, 33870, 27891, 214395, 254068, 121528, 137261, 121765,
    50258, 79452, 137958, 111169, 263211, 122191, 111952, 147336, 13586, 136282, 208620, 129459,
    241644, 139077, 12956, 182117, 33853, 22602, 242165, 107858, 48673, 166578, 63856, 236151,
    87024, 4117, 107906, 197104, 235005, 40936, 232277, 152596, 248568, 245814, 105698, 324371,
    316811, 164186, 98038, 286586, 64469, 322768, 143279, 14323, 98073, 64531, 257837, 319475,
    250029, 252560, 206239, 142603, 33032, 5319, 254220, 276395, 42122, 186362, 132460, 283384,
    109120, 176156, 64967, 325571, 282907, 147869, 14687, 254299, 194577, 311710, 282802, 287512,
    290369, 301010, 104306, 314398, 23814, 14785, 42265, 311517, 322896, 186508, 238131, 5595,
    292912, 139589, 167522, 181217, 223179, 223207, 273410, 220109, 326108, 220115, 209100,
    300641, 301125, 23957, 257940, 169911, 256927, 65574, 42488, 254469, 242583, 246548, 287684,
    87907, 87937]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [148334, 203730, 170018, 93172, 139619, 311773, 133020, 92653, 139753, 42660, 311783, 300427,
    172888, 191997, 320082, 279537, 261997, 160201, 212656, 223247, 262007, 250337, 229009, 66205,
    175012, 133224, 233317, 66252, 112867, 56287, 326154, 312528, 192988, 125724, 176694, 130649,
    238192, 125766, 192032, 220291, 308761, 179628, 262129, 297866, 262175, 133296, 248458,
    238310, 230781, 324186, 298201, 215289, 113361, 6812, 43525, 296245, 198266, 166344, 195163,
    92045, 324812, 88675, 143343, 263501, 311831, 223031, 263293, 265314, 67070, 277574, 260696,
    296685, 133689, 250790, 286437, 308205, 254978, 16219, 78636, 286462, 67234, 149061, 164726,
    133810, 16308, 324553, 187254, 275922, 209819, 312303, 277843, 126432, 273819, 294671, 82371,
    170721, 299438, 267414, 323891, 289465, 173184, 174472, 161254, 244684, 252494, 113983,
    113999, 206278, 57114, 119428, 122877, 299457, 219129, 309671, 260092, 314457, 291761, 89499,
    57510, 184755, 223253, 317703, 190180, 245941, 255174, 244204, 311858, 283941, 281088, 273010,
    260129, 292294, 311905, 311936, 179778, 114513, 117797, 142086, 277182, 313055, 7606, 121111,
    7660, 24594, 311965, 179824, 167070, 288006, 201835, 317770, 308342, 234100, 244262, 187787,
    262601, 153495, 243302, 173224, 149543, 155921, 306644, 255429, 247373, 262639, 265186, 17599,
    308037, 304103, 210261, 114842, 177815, 258456, 187866, 263576, 260310, 143713, 308375, 17673,
    68449, 161877, 76577, 266270, 50644, 44842, 17875, 178007, 119954, 273243, 308425, 94084,
    104362, 171291, 115106, 215874, 18099, 259475, 90557, 270682, 195987, 294250, 215888, 185272,
    309371, 99225, 165240, 227403, 298288, 326169, 18524, 308067, 312072, 262897, 127500, 298817,
    181403, 165264, 305054, 228771, 213513, 188091, 259227, 173413, 210654, 35412, 99467, 325525,
    295760, 90774, 270895, 181481, 122996, 267843, 312091, 287478, 265050, 127766, 202800, 245335,
    101475, 107070, 245862, 101509, 19244, 121358, 123035, 312110, 202885, 288816, 234637, 313258,
    294964, 118042, 162761, 308472, 206304, 81833, 323413, 202991, 185317, 153819, 92236, 312123,
    301582, 188910, 19712, 107303, 288592, 285019, 91020, 192559, 312139, 312155, 69685, 102030,
    285900, 38683, 150609, 165389, 156354, 156370, 325733, 150753, 45679]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [81883, 25269, 92299, 81895, 20120, 39165, 47072, 28302, 20161, 20205, 51565, 47155, 203143,
    204289, 173473, 206549, 58993, 188, 35551, 48378, 51653, 301, 206335, 100214, 27285, 59106,
    141176, 304243, 59501, 247, 184920, 39374, 31790, 20653, 293038, 79627, 79221, 85134, 36408,
    95826, 35532, 1124, 156824, 192608, 59223, 25820, 247956, 48104, 231806, 21519, 51911, 9960,
    52584, 21487, 52374, 54249, 76141, 46213, 203389, 100438, 137139, 174734, 26399, 311373,
    207711, 245971, 9942, 47205, 48559, 9686, 71697, 173693, 932, 104663, 22479, 240248, 109876,
    52405, 154790, 47416, 173768, 21683, 25866, 797, 217568, 60157, 241887, 128240, 165822, 31985,
    206026, 230978, 76317, 116214, 27655, 212091, 100357, 102591, 175209, 96098, 3238, 102052,
    22272, 143064, 61290, 29242, 83527, 10170, 40558, 124081, 71473, 173968, 3662, 303777, 62388,
    147110, 242077, 224868, 222381, 179044, 14010, 154138, 12743, 294135, 55442, 12773, 81191,
    30625, 63705, 21338, 224136, 151130, 142845, 21350, 154825, 52826, 22190, 168368, 124193,
    60906, 138908, 172181, 2095, 129945, 138295, 138330, 155249, 119005, 21949, 96236, 224343,
    86280, 240156, 13230, 3637, 3675, 63769, 129363, 41695, 82023, 218495, 30406, 55082, 37501,
    285327, 166227, 53944, 48957, 13928, 219483, 143642, 4170, 239488, 137277, 168401, 33924,
    222462, 13992, 34366, 219508, 63945, 169128, 228435, 22056, 246167, 96799, 97632, 124817,
    282856, 246317, 216927, 142563, 208368, 286273, 63977, 272272, 83890, 230961, 258887, 208875,
    98184, 64722, 64783, 132599, 182451, 274465, 296126, 220001, 78428, 257456, 76365, 153011,
    139663, 91922, 295620, 293267, 6150, 295273, 94900, 312215, 250649, 170507, 140412, 259986,
    238648, 279137, 252690, 303186, 157394, 262964, 302841, 265074, 207617, 101449, 99674, 27206,
    107113, 128907, 311595, 216857, 69416, 279067, 171637, 292720, 302591, 115611, 253245, 192564,
    234792, 69804, 108531, 150725, 273738, 167993]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 4, -1) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [27232, 123592, 165445, 20402, 282, 32658, 27435, 108582, 70900, 50815, 240923, 8597, 59207,
    36458, 249729, 48522, 144386, 47970, 33509, 29431, 85447, 241236, 21039, 25913, 92531, 59730,
    28887, 224210, 59936, 39649, 39742, 59781, 120427, 74633, 26053, 116229, 49552, 52338, 145622,
    33612, 110069, 26128, 48424, 61862, 219310, 258738, 4789, 157913, 102885, 63161, 86755, 63691,
    45734, 178983, 94507, 1114, 1025, 39673, 9540, 52878, 185685, 95726, 39708, 96344, 184546,
    104652, 49604, 175307, 163357, 116197, 208515, 138643, 12192, 48641, 40766, 117272, 175787,
    193840, 225032, 111747, 204347, 83271, 32994, 172628, 199765, 33369, 225561, 325971, 108207,
    273565, 164355, 291991, 15090, 56428, 153215, 326016, 43621, 221317, 212439, 255987, 135250,
    58785, 58819, 216222, 271025, 251858, 128167]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, -1) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69882, 240044, 35154, 165445, 141193, 207890, 115919, 50815, 79585, 28313, 20402, 108582,
    92306, 145234, 144386, 70900, 70276, 204100, 400, 33509, 76694, 102649, 36458, 26061, 116229,
    207726, 48520, 207809, 39742, 158400, 91177, 217063, 102606, 49552, 204622, 52878, 60412,
    156699, 121731, 196897, 26128, 61862, 219310, 258738, 157913, 131233, 146415, 63691, 185593,
    74633, 94507, 59730, 76962, 95726, 9784, 39708, 82491, 231996, 197003, 49604, 2515, 12192,
    32074, 225030, 147122, 83271, 199356, 306341, 146448, 12572, 112585, 83868, 169473, 265582,
    46173, 108696, 305173, 325084, 319686, 15090, 266957, 113340, 99663, 275661, 265118, 202874,
    271196]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, -3) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38, 240044, 136944, 45726, 27274, 28313, 207890, 31672, 108582, 45763, 32658, 144386, 141193,
    50815, 203224, 204100, 94171, 33509, 21674, 404, 70276, 45746, 145143, 110069, 59936, 70083,
    280352, 129601, 219310, 151809, 115919, 39589, 70900, 85344, 71016, 60412, 157913, 167243,
    158400, 63691, 91177, 74633, 1114, 92531, 207726, 85365, 9340, 9727, 185685, 143608, 258738,
    168448, 138474, 22241, 82491, 197003, 143796, 104652, 102800, 36921, 12192, 2710, 276742,
    82315, 146415, 46173, 12829, 322763, 82130, 192912, 326180, 313963, 176338, 15090, 266949,
    326202, 113340, 195016, 113397, 7085, 212439, 99663, 210793, 313707]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, -3) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38, 136948, 20216, 123592, 45726, 165445, 172, 32658, 207890, 8597, 280352, 47264, 59207,
    70276, 144386, 70900, 400, 94169, 45746, 240923, 33544, 1114, 26053, 120427, 21674, 82912,
    30000, 85344, 85367, 185685, 100382, 129601, 241236, 110069, 258738, 102800, 54657, 116197,
    26284, 192689, 1025, 39589, 9540, 29431, 92531, 116229, 21366, 49552, 207726, 9340, 60412,
    131354, 22241, 96344, 39989, 128327, 120467, 49604, 40236, 146242, 36921, 175313, 181900,
    102885, 117272, 2847, 147122, 146415, 120774, 72360, 49656, 78287, 146685, 55681, 82130,
    108278, 195016, 295045, 174389, 267860, 99663, 300401, 210793, 19348, 256521, 325696, 58819,
    216222, 128218]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81883, 92299, 81895, 240044, 39165, 20161, 51565, 20205, 35154, 28313, 203141, 204289, 48378,
    206335, 58993, 100214, 115919, 76694, 45746, 50815, 35551, 188, 51653, 144386, 203224, 31672,
    232, 92306, 207890, 31790, 85134, 70083, 94171, 185593, 207703, 36458, 184401, 59381, 107452,
    28333, 59375, 184920, 39374, 204100, 108582, 214142, 36479, 35532, 145143, 223014, 120002,
    39649, 91177, 70276, 123609, 100341, 21487, 231806, 74633, 48559, 151058, 48104, 35629, 22958,
    85365, 9784, 221593, 39742, 51450, 70063, 71697, 79929, 241887, 60412, 116120, 59936, 59261,
    400, 51867, 102649, 9960, 76141, 38877, 60157, 35238, 121739, 230831, 38728, 95821, 59223,
    245971, 9942, 1532, 207726, 173693, 207809, 102591, 265279, 116212, 9686, 54248, 145396,
    52913, 204622, 8964, 25866, 797, 9727, 156699, 258738, 166627, 311373, 96092, 22241, 82491,
    50041, 218219, 213104, 141378, 157913, 104652, 10557, 104232, 48858, 158400, 83868, 173768,
    70812, 116057, 59730, 1897, 46213, 59860, 218253, 219310, 249776, 185745, 102863, 77420,
    102037, 108817, 138512, 60844, 124016, 61290, 268751, 230978, 143796, 120467, 228403, 155276,
    224343, 231828, 188348, 13865, 2720, 147040, 167243, 55347, 147110, 145018, 72162, 146413,
    22714, 236964, 136835, 33924, 117410, 76317, 41477, 158135, 203463, 62849, 46173, 81189,
    41598, 63691, 63705, 27657, 85588, 145086, 49996, 300550, 60906, 77195, 231996, 2095, 138295,
    265550, 85770, 246245, 186029, 173968, 30261, 119166, 11315, 120717, 129970, 100661, 117009,
    180947, 11451, 112239, 199612, 82023, 163678, 208655, 218487, 12192, 102945, 55082, 276742,
    53918, 53944, 276537, 82315, 87014, 83744, 62388, 13928, 219483, 4170, 13461, 104829, 211305,
    116672, 141647, 39029, 222381, 222462, 123258, 146448, 14014, 235588, 156543, 145872, 249864,
    22056, 96799, 83324, 97632, 142573, 265582, 218567, 12829, 286273, 30617, 37784, 311416,
    87710, 91819, 87732, 254184, 192912, 280549, 237152, 307738, 319505, 249448, 274465, 176338,
    305173, 182506, 307809, 310615, 325084, 319686, 132901, 15090, 132996, 160013, 266957, 286122,
    6013, 295620, 82157, 326202, 42893, 326214, 193013, 113340, 250649, 170507, 148893, 16161,
    250863, 250923, 326231, 241204, 272891, 312318, 238648, 267738, 319301, 193142, 202594,
    213974, 45166, 74239, 207617, 27179, 108454, 45285, 290658, 69389, 202874, 244545, 282420,
    156193, 46961, 307451, 312353]
private theorem eq33 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69882, 22, 28302, 35183, 47155, 25820, 301, 79585, 165445, 206549, 145234, 173473, 293038,
    223599, 59501, 33534, 26061, 1289, 141176, 82826, 248226, 102606, 48520, 20402, 109987, 82947,
    143064, 104663, 165858, 41470, 145869, 33509, 36408, 47205, 74863, 52648, 165822, 100479,
    1696, 10353, 146077, 131233, 151579, 191243, 23195, 3662, 3675, 40790, 239488, 137277, 302877,
    224868, 72222, 306341, 12572, 260497, 124817, 14978, 76365, 176706, 42807, 312215, 130132,
    326241, 282071, 259986, 279137, 56885, 303186, 101449, 234575, 99663, 275661, 102002, 171637]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69882, 22, 32254, 79159, 69940, 35183, 47155, 33454, 165445, 32312, 47306, 192649, 8478, 82202,
    153982, 311444, 192608, 175137, 168767, 192678, 26061, 248226, 109987, 48520, 218654, 143064,
    25895, 75539, 260497, 41470, 74863, 82947, 39538, 52648, 84835, 52440, 100479, 151809, 1696,
    198917, 185075, 288966, 72559, 131233, 152121, 40561, 37447, 40790, 131527, 62459, 12430,
    224868, 12513, 120590, 12572, 145869, 40365, 204196, 169473, 55494, 170133, 176706, 300808,
    324451, 282071, 43842, 279137, 56885, 234575]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69882, 22, 74537, 28302, 32254, 45726, 78, 69940, 35183, 20096, 93, 59239, 206549, 47306,
    165445, 141193, 27274, 82202, 8478, 79831, 33296, 280352, 223963, 173473, 27285, 190979,
    145223, 25959, 51911, 33534, 52584, 213635, 219327, 75539, 142845, 39589, 145637, 47408,
    109987, 131354, 3125, 33761, 151809, 1696, 198917, 185075, 72559, 10943, 22272, 94480, 54552,
    219557, 151579, 191243, 23195, 2592, 63401, 12513, 109679, 312402, 308615, 257989, 300234,
    234575, 273314, 19387]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [25269, 28302, 20120, 45726, 20096, 69940, 224027, 47155, 206549, 27274, 301, 25820, 145223,
    173473, 198616, 293038, 141193, 150839, 70900, 27285, 223963, 190979, 280352, 203389, 110069,
    141176, 95826, 247956, 52584, 25642, 25959, 104663, 51911, 39589, 1124, 145637, 47416, 100365,
    104475, 137139, 145319, 3125, 151809, 175209, 52374, 198714, 30000, 213635, 165822, 131354,
    72559, 10943, 22272, 143064, 123446, 23157, 54552, 151579, 191243, 23195, 86280, 163357,
    36921, 3675, 242077, 63945, 124817, 282856, 41609, 256121, 76365, 280102, 7085, 279137, 99663,
    171637]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [81883, 38, 20120, 240044, 39165, 20096, 20216, 20205, 69940, 32254, 51565, 20161, 28302, 27274,
    136944, 224027, 45726, 204289, 203141, 206549, 58993, 51603, 35551, 188, 173473, 31672,
    207890, 144386, 32658, 32694, 45746, 203224, 59036, 28333, 51450, 45771, 185593, 94171, 85134,
    70083, 82194, 108582, 204100, 400, 231895, 115974, 280352, 223597, 27285, 51867, 145143,
    272328, 95717, 20539, 70148, 104475, 71016, 102591, 110069, 110019, 21487, 95131, 51911,
    85344, 151087, 31923, 79929, 60412, 222637, 288254, 21674, 9727, 52206, 51879, 109876, 9942,
    9298, 48559, 247956, 198714, 52584, 173772, 76141, 85365, 118250, 185685, 145319, 108800,
    265279, 182012, 190718, 157913, 96634, 224136, 52405, 9540, 145637, 9686, 25959, 21683, 52826,
    25866, 165822, 218253, 33761, 185745, 166627, 198917, 22241, 231996, 110482, 94480, 281592,
    53305, 2720, 142721, 55347, 158400, 4255, 236170, 138726, 236964, 222462, 117410, 62849,
    46173, 26992, 142845, 39589, 27657, 1126, 21366, 35629, 9960, 46195, 52847, 213635, 207726,
    196323, 145947, 131354, 249776, 168448, 138474, 175209, 124016, 74916, 86145, 228888, 22272,
    143064, 129943, 199443, 189292, 79873, 85770, 197003, 230978, 154720, 96313, 54552, 104232,
    228403, 219557, 151579, 96236, 102800, 191257, 120717, 179270, 71530, 163450, 97084, 158534,
    313503, 97216, 251935, 93694, 186051, 76288, 102945, 232402, 53918, 121758, 53936, 248828,
    82315, 93748, 87014, 55360, 4060, 138683, 37065, 87333, 13928, 37612, 63401, 22714, 37625,
    39029, 117382, 111969, 63567, 265582, 218567, 208368, 73051, 41609, 63705, 13752, 316900,
    317039, 172732, 281711, 280549, 98184, 237152, 281714, 238084, 196486, 109679, 256907, 291755,
    176338, 200438, 204380, 160009, 200776, 266957, 15432, 281859, 281921, 76397, 238637, 312318,
    238648, 262964, 167128, 45100, 45164, 49326, 322332, 183338, 307405, 251637, 118921, 123048,
    127843, 244545, 282420]
private theorem eq38 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 4, -3) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25269, 92299, 81895, 47080, 301, 51653, 141176, 50815, 31790, 203389, 115919, 95826, 52339,
    100357, 59936, 35532, 247947, 70900, 94473, 22479, 81191, 192608, 28494, 247, 59223, 25820,
    129601, 116120, 166692, 104671, 41695, 100925, 12192, 167243, 219483, 242077, 274390, 64722,
    274465, 193013]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, -5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27252, 81895, 35154, 78, 198473, 115919, 51653, 59131, 50815, 47306, 247947, 59936, 93, 70683,
    22958, 35238, 116120, 52177, 59223, 70888, 94473, 219327, 179057, 53406, 206749, 37423, 81189,
    35532, 70900, 70812, 145396, 116057, 145086, 212504, 265550, 111263, 53653, 36875, 38843,
    80654, 2592, 167243, 219483, 50119, 158681, 23609, 199415, 64508, 274390, 272534, 82157,
    193013, 250612, 234575]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, -7) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25269, 27252, 101, 198473, 47080, 78, 192608, 47306, 74599, 247947, 180616, 8672, 59936,
    206749, 28494, 70888, 94473, 35238, 52177, 10965, 53406, 72895, 81189, 35532, 70900, 232072,
    212092, 28769, 212508, 219327, 39989, 21596, 11004, 196378, 30189, 38837, 80654, 138570,
    72726, 72787, 167243, 207337, 77706, 158681, 23609, 199415, 274390, 282578, 272534, 164520,
    181600, 250612]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, -7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25269, 27252, 101, 58945, 78, 47080, 172, 301, 192608, 95826, 204553, 180616, 247947, 247,
    70900, 94473, 100357, 203389, 218645, 72895, 81191, 28494, 121694, 52468, 129601, 212504,
    269239, 39989, 21596, 11004, 138295, 196378, 30189, 38837, 80654, 72726, 41695, 72787, 62441,
    77706, 199415, 274390, 272534, 186663, 195016, 295045, 49310]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, -5) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 20120, 47080, 25269, 28302, 20205, 20161, 27274, 20216, 45726, 136948, 101, 206549, 31728,
    115839, 203141, 172, 131, 35551, 32658, 109788, 33544, 27285, 59036, 404, 59207, 70276,
    173473, 129782, 301, 25595, 25820, 94169, 32729, 45746, 109876, 192608, 144386, 207890, 247,
    107442, 204529, 79627, 51911, 47264, 9155, 95826, 85136, 52003, 76141, 185593, 667, 92371,
    280352, 145637, 79221, 204551, 245081, 36400, 70900, 85344, 85558, 70148, 198714, 1126, 52584,
    207726, 156828, 10020, 224136, 1114, 30000, 52339, 110069, 110019, 288254, 20539, 48559,
    110212, 9873, 252462, 287164, 59843, 27744, 80387, 9942, 142845, 247956, 21674, 54249, 8960,
    203389, 185685, 129601, 20923, 189033, 180790, 52206, 80424, 21350, 52405, 9540, 29433, 21366,
    198775, 212091, 46195, 1667, 100357, 100382, 102591, 60412, 82684, 131354, 175209, 46026,
    39989, 53305, 110883, 143796, 189317, 120467, 219440, 124085, 22479, 102800, 240248, 208534,
    30406, 239488, 36830, 51879, 192689, 21338, 21219, 39589, 249174, 82912, 47416, 52468, 21683,
    118250, 932, 165822, 157687, 168448, 124193, 32496, 22241, 77893, 204144, 110463, 128327,
    22272, 138295, 63044, 129957, 61396, 290796, 206514, 3491, 10518, 11210, 96313, 119005, 21949,
    29046, 151579, 41252, 163357, 104663, 245428, 120107, 175313, 199789, 120707, 107781, 117009,
    169610, 240156, 63769, 2720, 101732, 232244, 117272, 104810, 49003, 204898, 146415, 81097,
    2888, 12773, 46173, 27646, 81191, 26992, 55673, 164029, 13752, 3078, 92531, 50141, 168368,
    102043, 138908, 228888, 143064, 92847, 129945, 230978, 110685, 305210, 291318, 27797, 34038,
    111265, 54552, 96236, 86280, 40236, 36921, 75437, 216404, 130431, 116969, 97084, 158536,
    237108, 180298, 97159, 3675, 219676, 41695, 53856, 100937, 186051, 285327, 53944, 248828,
    229415, 182302, 188361, 26844, 62441, 194335, 4255, 168401, 12445, 12467, 111717, 120774,
    55442, 122221, 54115, 78287, 73051, 41609, 230961, 82130, 307884, 280549, 272500, 240845,
    132599, 296126, 318870, 301898, 204380, 139663, 125436, 144249, 325752, 15357, 186663, 160306,
    195016, 295045, 67286, 272016, 238637, 303186, 325391, 7260, 57255, 44046, 316642, 293539,
    281164, 183025, 177533, 270331, 326266, 325279, 238873, 255328, 84594, 7832, 46774, 227252,
    101309, 99307, 180907, 115302, 239859, 99663, 307405, 210793, 19340, 319036, 284196, 19354,
    313707, 69416, 185031, 312161, 325696, 135273, 234792, 69804, 302604, 216222, 212370, 128218]
private theorem eq43 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 4, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [81883, 204280, 39165, 123592, 204289, 25468, 58993, 58945, 198472, 95803, 59106, 31790, 51565,
    102545, 120427, 8623, 47205, 21487, 48378, 240923, 29107, 85134, 198512, 52374, 173768, 32788,
    9340, 71771, 61290, 228202, 1025, 121694, 116229, 28580, 60906, 102052, 49604, 199822, 142276,
    40260, 147122, 218717, 64722, 274465, 263112, 250396, 262116, 254769, 258649, 49310, 322332]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [81883, 240044, 20096, 39165, 81895, 92299, 204289, 69940, 58993, 188, 108582, 59106, 45763,
    28494, 31672, 31790, 204100, 59223, 203224, 21487, 51565, 70083, 52374, 35629, 173768, 85365,
    31923, 9727, 104475, 95717, 249776, 33761, 157913, 158400, 245971, 9298, 9686, 46213, 71016,
    196323, 138474, 124016, 82491, 197003, 232402, 82315, 13928, 219483, 117410, 64722, 274465,
    176338, 91922, 266949, 238648, 45100, 101449, 322332]
private theorem eq45 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, -3) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [81883, 240044, 20096, 39165, 27252, 58993, 204289, 25468, 58945, 32254, 188, 45771, 8333,
    51450, 47145, 51565, 31672, 203224, 51948, 8623, 28494, 82194, 247947, 115974, 39672, 173768,
    21292, 204100, 9298, 9512, 9727, 104475, 100440, 196378, 157913, 158400, 72895, 85130, 70083,
    121694, 35629, 31923, 71016, 180616, 196323, 33761, 269239, 138474, 82491, 21596, 197003,
    22480, 102945, 232402, 82315, 77706, 63445, 218567, 147370, 98082, 42370, 176378, 46609,
    238648, 211805, 49310, 322332, 251637]
private theorem eq46 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204280, 39165, 32209, 228145, 25468, 27252, 123592, 58945, 102545, 47145, 59106, 118946, 32706,
    120427, 32320, 198512, 206990, 8219, 228202, 74713, 8623, 203365, 51647, 95803, 8333, 48378,
    240102, 1025, 21292, 28494, 148, 51450, 85130, 240923, 9298, 39672, 29107, 33788, 158400,
    72895, 97453, 92412, 9512, 52374, 121694, 28580, 28895, 39905, 138474, 196378, 174881, 146144,
    119129, 22480, 239384, 123434, 172364, 29312, 299141, 199822, 142276, 296902, 188459, 40260,
    40740, 83207, 237414, 238446, 242966, 57384, 289550, 258649, 322262, 49310, 24964]
private theorem eq47 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, -1) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [25271, 47080, 32209, 47949, 20161, 49813, 27335, 20322, 25316, 123592, 32658, 131, 25380,
    48378, 206549, 35121, 107442, 59207, 297, 95803, 27435, 8297, 247, 79221, 59106, 269, 28507,
    35652, 150799, 51879, 228202, 118596, 25405, 32320, 25913, 50762, 85134, 45746, 213531, 47970,
    47264, 204551, 236920, 136223, 136641, 197449, 48357, 229174, 100231, 50791, 306323, 33467,
    154010, 230879, 304243, 130381, 198566, 9540, 70443, 20675, 240923, 39262, 1124, 52859,
    100721, 249172, 1632, 168829, 28617, 142837, 247956, 92531, 70900, 47416, 52584, 52405,
    203353, 52374, 154788, 21350, 25689, 198805, 21152, 1114, 1025, 59834, 9198, 283441, 28950,
    150972, 80222, 185071, 288254, 54249, 204135, 154827, 237484, 110069, 116045, 60282, 59843,
    39742, 48104, 110276, 21219, 116229, 244790, 212091, 1065, 1592, 22190, 221580, 9340, 230412,
    60198, 181828, 296841, 972, 294275, 33631, 8960, 218191, 230391, 217132, 100357, 137139,
    27521, 120434, 241236, 277479, 189033, 245971, 84818, 33660, 60157, 70574, 174734, 35664,
    1079, 102591, 932, 155085, 79200, 39581, 156824, 96064, 224210, 50827, 9205, 124580, 271209,
    168382, 175209, 138908, 26449, 252755, 110614, 208165, 10266, 10729, 86280, 146261, 22479,
    318447, 102885, 60104, 224136, 131144, 104608, 102864, 76194, 1762, 10941, 235712, 128327,
    248252, 41206, 268751, 207389, 137299, 93440, 26534, 119005, 21949, 131470, 169040, 86862,
    40236, 171888, 23232, 10793, 54637, 61149, 163527, 207360, 96213, 218689, 223392, 141498,
    274033, 110464, 228888, 286541, 241902, 173756, 168959, 224441, 61342, 224291, 121449, 27797,
    261638, 46297, 146131, 4853, 2418, 37260, 63085, 26222, 190733, 289012, 154749, 180782, 55820,
    168856, 116197, 179249, 172434, 224569, 157964, 204813, 3637, 41695, 242050, 124357, 62292,
    2847, 123677, 179148, 81097, 12675, 71771, 131406, 131290, 129945, 216329, 61396, 116891,
    29591, 121482, 77270, 47385, 166573, 240248, 54657, 181900, 96325, 75437, 142259, 129980,
    11341, 29312, 96989, 55887, 199822, 199544, 172068, 163448, 107781, 3600, 244002, 54924,
    303777, 34245, 234985, 188488, 30406, 124404, 232420, 101732, 108944, 63856, 120740, 211264,
    188361, 111642, 62441, 147122, 62541, 5022, 242077, 50281, 197104, 205116, 282772, 185957,
    118797, 152459, 158793, 111836, 63945, 199684, 93773, 37693, 103497, 245465, 249846, 193748,
    138808, 49656, 235090, 72433, 124193, 129957, 305210, 246093, 10127, 2290, 174875, 235037,
    34038, 212561, 11197, 168471, 110848, 172364, 78009, 36952, 54688, 268347, 144221, 184189,
    117048, 224629, 208515, 100937, 37491, 63246, 285327, 101823, 48943, 242165, 48673, 236945,
    290742, 152253, 26844, 194335, 35269, 204921, 249813, 62582, 103461, 97415, 132067, 168429,
    108011, 204937, 112438, 154138, 32994, 228435, 266452, 97541, 49058, 146509, 112589, 41030,
    91717, 22056, 103519, 294135, 108062, 93531, 61823, 12773, 141672, 51048, 86755, 13661, 73051,
    132029, 37817, 91746, 119288, 87165, 112042, 146685, 46525, 138865, 182243, 13740, 230961,
    83387, 61886, 83424, 222718, 199527, 223687, 229384, 93124, 158335, 53856, 37526, 192869,
    263456, 138945, 22635, 79432, 22666, 34329, 179040, 13531, 112420, 97565, 172628, 41064,
    97632, 282856, 29920, 55442, 13586, 121826, 199765, 129463, 12929, 203481, 252285, 175844,
    319775, 218293, 87425, 297614, 237899, 208773, 64306, 143217, 159048, 191542, 189749, 304518,
    278235, 166831, 105729, 73209, 164186, 324403, 87768, 109074, 325555]
private theorem eq48c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [94779, 307884, 312472, 320848, 216530, 263876, 309955, 34524, 194556, 109640, 254222, 181120,
    64722, 186362, 64915, 257441, 152879, 182451, 65025, 290369, 214888, 132668, 303865, 326077,
    46552, 104306, 14785, 311517, 299318, 139589, 314778, 65347, 167522, 310690, 182493, 297929,
    312488, 326277, 302310, 242566, 190743, 246548, 304586, 326300, 141876, 214931, 258851,
    301990, 176571, 5927, 289258, 263112, 283677, 310249, 194757, 244935, 212395, 303104, 214049,
    125677, 88327, 73611, 285454, 125697, 223990, 298071, 119342, 306891, 293267, 307499, 287778,
    294148, 298942, 56478, 160495, 6315, 311805, 281962, 27061, 300782, 15789, 113174, 319527,
    66709, 326319, 269877, 176998, 326331, 193029, 24346, 177037, 80088, 280960, 312215, 315381,
    215289, 311528, 296245, 198266, 66897, 197296, 258185, 253781, 170507, 326016, 43621, 312590,
    67084, 261115, 277574, 133732, 140504, 173114, 249051, 207594, 166372, 250875, 121030, 164726,
    311121, 133810, 16428, 135585, 288449, 279232, 247073, 248616, 265842, 273819, 7155, 137868,
    212005, 173139, 267398, 271110, 315319, 309142, 307108, 312599, 177447, 296305, 164843,
    325391, 16684, 284483, 286874, 38195, 270139, 188703, 325328, 277102, 114202, 264608, 7606,
    179799, 121585, 308949, 255328, 311965, 241225, 290607, 134506, 239746, 177639, 279864, 81647,
    7832, 244518, 290057, 144053, 221080, 127039, 114659, 302653, 276577, 46653, 283336, 161748,
    312683, 247379, 308998, 68316, 229158, 136542, 90085, 247417, 263564, 317011, 134635, 258464,
    121945, 202344, 312061, 178007, 115064, 294789, 243485, 101295, 68717, 282284, 213256, 288093,
    171366, 222858, 167739, 259453, 313891, 272068, 270680, 18381, 320776, 262822, 99225, 285739,
    18477, 326140, 184259, 189134, 213834, 296629, 297448, 127629, 157394, 257559, 45011, 302506,
    18817, 45064, 188164, 272144, 150106, 178266, 216047, 227575, 222907, 221317, 288568, 265364,
    322264, 304902, 202800, 107018, 101475, 275626, 245862, 196149, 302524, 302740, 291787,
    307672, 202885, 288816, 210793, 216826, 319036, 167961, 107113, 218473, 268133, 19348, 192519,
    213898, 202991, 324047, 74342, 178643, 234673, 302960, 69541, 162852, 292720, 210976, 196259,
    19712, 173645, 207683, 101647, 51405, 48281, 312161, 192564, 69789, 58819, 45571, 287286,
    247905, 302604, 183596, 108531, 216222, 303499, 150738, 100192, 45658, 298383, 74510]
private theorem eq48c450 : m48c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1) (c48c0
  ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [38, 204280, 8108, 27232, 28302, 58945, 55, 136948, 47155, 101, 228170, 32257, 203143, 38711,
    51589, 49455, 172, 266590, 92352, 45726, 25807, 51693, 8359, 141204, 76728, 31682, 59075,
    217503, 32729, 120427, 51716, 33271, 468, 109876, 204529, 217461, 108577, 120002, 130477,
    8597, 35913, 31750, 32706, 47187, 129121, 240102, 100244, 222330, 168669, 45734, 244575,
    145453, 60116, 228180, 116000, 222162, 85161, 144460, 145610, 52338, 272323, 131018, 60411,
    197471, 118304, 49527, 211908, 877, 277492, 9819, 52148, 221535, 39673, 21683, 308138, 310098,
    122300, 180790, 47205, 9316, 151224, 116352, 102741, 48589, 145582, 82942, 80533, 60216,
    59914, 151130, 198697, 9218, 102727, 100418, 9121, 9143, 818, 235873, 33612, 80483, 235739,
    146970, 224553, 184164, 230262, 154779, 224154, 203328, 3090, 49552, 30000, 82252, 32788,
    21562, 52665, 71697, 168041, 4789, 60893, 80846, 10914, 231995, 86824, 294004, 77455, 13008,
    144633, 211334, 50065, 232025, 77496, 151527, 110804, 246360, 152188, 45916, 10767, 274115,
    278019, 124864, 100798, 142276, 117024, 86045, 265401, 258879, 224611, 62220, 199590, 102945,
    3856, 124370, 175494, 4025, 224802, 152259, 107932, 186125, 178991, 35626, 110315, 70830,
    122323, 151777, 21438, 28749, 206706, 207161, 50155, 91401, 171880, 204144, 141347, 51188,
    197085, 138295, 11049, 77994, 61938, 26201, 271246, 271897, 110763, 188307, 129151, 130567,
    72654, 157816, 119129, 184546, 169016, 53606, 152149, 123639, 146233, 147530, 196361, 154391,
    268085, 23306, 163547, 141515, 95332, 93619, 214413, 95356, 97084, 237090, 116993, 138621,
    214237, 136817, 117065, 141567, 120557, 183721, 2570, 79981, 167306, 55965, 96495, 216432,
    124917, 224656, 147065, 241952, 41768, 218005, 118777, 235087, 138681, 26853, 37598, 13932,
    179300, 29897, 83217, 4170, 36013, 50999, 193840, 96567, 72189, 72875, 294581, 75540, 237550,
    79906, 103480, 144555, 232265, 211395, 97453, 109472, 4393, 204347, 105315, 326346, 23782,
    159026, 284626, 293050, 101155, 34502, 324256, 64756, 257882, 64945, 193552, 280615, 264050,
    225614, 220001, 326355, 139581, 257615, 98598, 88170, 299693, 245021, 121556, 325349, 88528,
    193908, 269793, 56493, 280802, 133421, 264333, 222957, 157150, 16037, 306364, 251107, 57023,
    217626, 79761, 304785, 210123, 304818, 201770, 134495, 222075, 267505, 312776, 161994, 118858,
    307351, 99112, 293769, 312811, 249487, 310347, 212272, 196024, 212990, 289750, 213513, 222120,
    255899, 99534, 181441, 275849, 69227]
private theorem eq49 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 4, 3) (1, 0, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [8122, 203134, 69907, 141152, 213921, 323, 51569, 28313, 118149, 150902, 138011, 33414, 74713,
    59223, 224057, 59157, 8430, 212071, 151137, 69934, 31728, 92372, 184467, 47717, 52416, 95726,
    9452, 110046, 76939, 49939, 70460, 71208, 123146, 47398, 198715, 118212, 22160, 110131, 35683,
    158345, 63852, 27457, 95821, 20653, 245081, 92412, 102361, 223830, 212514, 85582, 145622,
    240176, 28626, 21771, 259506, 232012, 169521, 10416, 2204, 119040, 294575, 224579, 137338,
    93142, 53814, 163657, 277346, 240822, 2643, 122639, 40766, 214835, 125732, 274814, 265716,
    304665, 170914, 299971, 95083, 299787, 311224, 325951]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, 7) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [203134, 69907, 82181, 51565, 323, 28286, 192608, 59223, 28313, 59157, 25820, 224057, 59406,
    9452, 69934, 51653, 204289, 31728, 8430, 20656, 95726, 59931, 95821, 184467, 47717, 59620,
    22160, 76852, 110046, 20653, 71208, 198715, 223830, 76141, 50141, 77130, 240156, 158345,
    237807, 63852, 197648, 27457, 102606, 212514, 145622, 300550, 77909, 11684, 259506, 29226,
    2204, 124081, 22487, 239384, 80898, 124300, 180298, 93142, 53814, 3662, 240822, 40766, 96552,
    184194, 21995, 216458, 214835, 307934, 125778, 164626, 95083, 258390, 299787, 311224, 106868,
    325951]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, 5) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [20120, 75791, 35870, 51565, 228145, 51569, 8623, 211137, 69934, 59223, 25820, 129782, 198528,
    198512, 74713, 20653, 82776, 31728, 184943, 95826, 138142, 59931, 25779, 80387, 116783, 52468,
    48054, 79929, 21487, 197648, 206982, 245993, 151137, 45955, 76141, 183664, 22160, 228249,
    2104, 144474, 175286, 8558, 9942, 198627, 102363, 212514, 35683, 22241, 93583, 152015, 40128,
    260667, 185095, 104663, 239384, 10779, 219612, 169552, 169610, 240156, 180298, 93142, 232244,
    55360, 199307, 117272, 21995, 26910, 214835, 244143, 265716, 292039, 299383, 326380, 68080,
    101410, 316893, 196106, 218948]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, 5) (1, 0, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [8122, 203134, 69907, 75791, 141152, 211137, 228145, 25779, 150902, 129782, 74713, 33414, 59157,
    51569, 59222, 25820, 31728, 203207, 92372, 184467, 110131, 59931, 8389, 8422, 198512, 47398,
    198715, 52468, 175286, 239384, 142192, 20652, 70460, 8558, 9942, 120279, 245993, 71208,
    116783, 102606, 47717, 102363, 151137, 228249, 142866, 280403, 35683, 21771, 10416, 163823,
    259582, 216427, 188459, 180298, 277346, 240822, 2643, 122639, 55260, 199307, 117272, 184194,
    26910, 232473, 13482, 147182, 193272, 302288, 214835, 244143, 274814, 265716, 304665, 68080,
    299787, 214075, 311224]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [8108, 28302, 27232, 35856, 38703, 20120, 51565, 75791, 28286, 69934, 198472, 58993, 47155,
    173473, 204289, 203143, 192608, 59223, 172, 33228, 35551, 120427, 27285, 51911, 20472, 109876,
    33271, 183654, 198530, 25820, 51693, 109897, 130477, 240102, 20825, 8597, 69985, 20653, 52486,
    253919, 222330, 95826, 82776, 85161, 47205, 9218, 31728, 8729, 26053, 1269, 45955, 59931,
    85558, 224154, 33612, 29431, 76141, 71697, 47741, 277492, 20539, 110315, 21683, 168072, 79929,
    130487, 151058, 145281, 80533, 185619, 181852, 308138, 82660, 79275, 52148, 120336, 163203,
    45734, 49552, 21134, 82252, 183664, 21562, 9934, 77886, 22272, 110685, 110989, 240156, 63161,
    3662, 218495, 151130, 3090, 85367, 32788, 3110, 52826, 207992, 21487, 198902, 4789, 10914,
    172181, 206026, 93583, 143064, 138295, 253963, 144474, 244809, 119129, 27862, 185095, 152188,
    104663, 173968, 246106, 310602, 55480, 31790, 71189, 21338, 22160, 50141, 28749, 165822,
    50155, 60906, 46026, 144633, 152020, 291318, 71377, 11786, 130567, 251894, 246360, 101772,
    49604, 172016, 124635, 131479, 278007, 219612, 124864, 95356, 32861, 141567, 93142, 79981,
    240822, 102945, 197648, 147110, 83217, 4170, 75540, 280439, 144555, 204347, 222462, 263211,
    248323, 13992, 26973, 124815, 12665, 222982, 158823, 12715, 12743, 96812, 116725, 246324,
    94390, 292838, 91734, 5119, 11608, 12956, 188401, 9942, 212514, 28887, 156659, 96344, 230429,
    260764, 146824, 171993, 184546, 241943, 120503, 111284, 23298, 95332, 100798, 240571, 142276,
    120722, 169610, 180298, 217542, 120557, 219676, 2644, 186051, 146356, 232244, 119247, 87024,
    235087, 13915, 37598, 13928, 117272, 104810, 63364, 193840, 119260, 21995, 152420, 224868,
    82043, 4393, 105315, 40936, 77321, 253745, 47694, 102463, 96734, 216927, 37106, 158459, 81191,
    83890, 73081, 72374, 135501, 228362, 3078, 75646, 250029, 33367, 252568, 286090, 64756,
    282907, 132599, 147869, 274465, 321314, 220001, 257615, 257456, 280735, 181217, 273410, 76365,
    291991, 141928, 66097, 299693, 73493, 197260, 244143, 66292, 250396, 262116, 56428, 295620,
    295273, 125778, 88528, 43006, 284655, 269793, 88576, 258121, 177245, 271358, 187173, 324812,
    140412, 292098, 276202, 263594, 254978, 295045, 149061, 122813, 174389, 164744, 113705,
    242966, 278570, 267414, 323891, 243016, 279158, 137703, 7260, 219129, 277214, 313639, 322745,
    262599, 24736, 155921, 243314, 17507, 212018, 90078, 24774, 304103, 44669, 285710, 260310,
    300156, 188067, 316893, 245670, 150380, 171637, 293877, 121626, 253205, 102030, 272173,
    150710, 292549, 150725, 298911]
private theorem eq54 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 4, 1) (1, 0, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38, 81883, 228145, 136948, 203173, 92299, 204111, 51589, 92352, 79627, 35593, 150913, 28313,
    8803, 8623, 168669, 74797, 476, 47187, 27457, 95726, 118304, 55, 51653, 35905, 48589, 59781,
    32729, 39235, 59997, 76852, 107509, 272323, 259506, 156938, 146970, 199590, 217503, 71208,
    39673, 145610, 102727, 9121, 92719, 52338, 48522, 77130, 25866, 151777, 21438, 82942, 59793,
    131018, 60411, 76797, 80846, 141347, 86824, 294004, 77455, 211334, 29689, 224611, 62220,
    62255, 124370, 96495, 50999, 237550, 186125, 54135, 5166, 323980, 324256, 64783, 184371,
    250235, 88170, 193908, 94900, 194004, 311224, 212990, 325951, 99534, 275849]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, 3) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [81883, 39165, 92299, 136948, 35593, 35842, 100214, 79627, 47130, 206335, 20205, 213926, 282,
    141176, 249729, 184920, 173459, 20402, 468, 74797, 168385, 94169, 48522, 70997, 35532, 95726,
    213549, 118304, 59781, 51653, 115903, 59997, 9960, 128240, 29242, 39235, 116214, 184468,
    145373, 48054, 102841, 52338, 154801, 107509, 197212, 36736, 36620, 76797, 3238, 163357, 9676,
    102727, 144177, 145622, 52878, 48589, 82942, 92506, 86824, 53146, 116826, 144617, 10200,
    71473, 254014, 53711, 29689, 82634, 62220, 199590, 208532, 100915, 205792, 111169, 163770,
    306286, 120815, 286273, 22121, 208635, 81272, 64783, 23814, 273565, 307809, 220115, 300641,
    323526, 23957, 322074, 170018, 117470, 112867, 56287, 193908, 94900, 194004, 153215, 250649,
    67035, 170608, 238648, 113692, 323413, 286015, 91020, 297516, 135223, 256521, 271025]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 8, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38, 204280, 81883, 39165, 228145, 20216, 136948, 101, 8623, 213926, 198450, 45726, 100214,
    59036, 198512, 240082, 47187, 94169, 33544, 52468, 213549, 21324, 400, 39235, 192689, 116214,
    32729, 9960, 102727, 60117, 207726, 102841, 85344, 154801, 29107, 116158, 197212, 155098,
    102043, 22241, 311385, 3238, 100653, 54265, 146761, 144617, 72604, 29242, 120290, 71473,
    163357, 53711, 29689, 237108, 124709, 50999, 96566, 111169, 23814, 15357, 112867, 56287,
    248458, 101410, 99534, 258649, 218948]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, 1) (1, 0, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38, 204280, 228145, 20216, 136948, 213926, 45726, 101, 184943, 8623, 198450, 32729, 468,
    198512, 58945, 142192, 168669, 59036, 25807, 129691, 32706, 80387, 129782, 92352, 35905,
    217503, 94169, 245081, 118304, 47187, 204529, 102363, 52468, 48589, 60411, 79655, 55, 9143,
    9155, 21439, 272323, 197471, 53146, 146761, 163357, 265401, 199590, 199307, 141204, 92412,
    39673, 9316, 35626, 102727, 85631, 151777, 102743, 180790, 155098, 60493, 22241, 80846,
    212098, 54359, 63050, 229507, 188307, 151527, 53711, 141515, 2570, 72815, 124370, 40640,
    229415, 105192, 55360, 50999, 96567, 186127, 30558, 324256, 245021, 248458, 299952, 308292,
    304818, 212272, 212990, 165264, 296650, 101410, 282393, 99534, 258649, 218948]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 8, 3) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38, 204280, 38703, 228145, 20120, 75791, 25468, 35856, 28286, 28302, 69934, 58945, 20216,
    102545, 20204, 45726, 136948, 198450, 25820, 173473, 59075, 198512, 120427, 213926, 33271,
    82776, 172, 35551, 234886, 109788, 33228, 33544, 109876, 101, 203141, 59036, 142192, 404,
    74713, 198528, 8623, 95826, 20652, 31728, 32729, 51899, 204529, 36408, 52148, 85558, 32706,
    240102, 110212, 163203, 192608, 94169, 47187, 20825, 59931, 277492, 20472, 25595, 192689,
    129782, 130981, 198714, 145637, 130489, 21324, 35905, 45734, 80387, 50022, 52486, 70510,
    96567, 245081, 224154, 9512, 1269, 52468, 21379, 52339, 183664, 21439, 116158, 232025, 3491,
    239384, 75540, 245993, 92412, 9676, 47284, 49552, 21134, 145536, 45955, 102841, 32788, 9155,
    85631, 21562, 52826, 102743, 197212, 180790, 110463, 172181, 138295, 287099, 188307, 151527,
    119129, 251894, 96313, 237528, 131479, 163357, 104663, 245428, 123434, 219612, 120557, 2644,
    103316, 229415, 197662, 50999, 49003, 204898, 21995, 4393, 21338, 9942, 121694, 82912, 165701,
    21683, 28895, 29107, 207992, 155098, 102043, 232081, 22241, 144617, 253963, 144474, 53305,
    110875, 146805, 72604, 168102, 63050, 229507, 110685, 291318, 174889, 11210, 37288, 241943,
    10216, 35702, 41252, 219440, 224372, 185095, 124085, 10767, 175313, 23306, 230254, 53711,
    216404, 116969, 299141, 97074, 158514, 158536, 142276, 138621, 117009, 102942, 169610, 54902,
    180298, 217538, 2570, 4894, 72815, 186051, 40260, 217171, 93703, 40640, 232244, 55360, 138681,
    77626, 199307, 117272, 135470, 124484, 82043, 30558, 204347, 105315, 132599, 106179, 204380,
    66097, 66205, 186663, 160306, 43006, 248458, 88576, 130917, 238446, 307030, 140325, 242966,
    299952, 270104, 7260, 44046, 316642, 288720, 68162, 101309, 294242, 215888, 165240, 212272,
    165264, 213513, 188091, 173413, 296650, 99534, 258649, 115302, 196093, 239837, 218948, 267843,
    287478, 19295]
private theorem eq59 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 4, 1) (1, 0, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [27232, 8108, 211137, 228170, 198472, 51565, 138142, 8597, 206990, 118304, 92352, 51693, 102363,
    76141, 80533, 76728, 47205, 3090, 110315, 82942, 131018, 308138, 175286, 240156, 124709,
    119245, 122159, 141204, 207905, 48726, 39672, 35626, 102727, 21292, 9143, 168072, 4789,
    156874, 10914, 231995, 27762, 40128, 48820, 38837, 274115, 217326, 188459, 183721, 63161,
    83217, 97453, 109472, 324256, 64756, 250396, 277182, 322745, 298623, 291513]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, 3) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [27232, 198472, 51565, 138142, 731, 58993, 70276, 1353, 51981, 31790, 39235, 85161, 240082,
    76141, 80533, 79655, 92371, 59695, 207726, 168072, 308138, 21487, 61290, 172003, 240156,
    63803, 124709, 147110, 47205, 39672, 21292, 1375, 76797, 131354, 60906, 100653, 54265, 128303,
    206514, 130567, 120467, 40558, 120290, 102800, 63161, 219676, 3771, 208534, 102945, 72831,
    83217, 63364, 121765, 224868, 77321, 147869, 296126, 112867, 250396, 262116, 220308, 321814,
    260098, 277182, 322743, 188067, 282340, 243640]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, 1) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [27252, 207888, 198472, 148, 118946, 8389, 20512, 203365, 1353, 145173, 70276, 206990, 207726,
    95717, 47145, 240082, 280352, 51647, 31790, 29433, 168072, 80533, 2130, 63803, 119245, 121765,
    72895, 2888, 109472, 51450, 141204, 207905, 84814, 39672, 46195, 198686, 20923, 76797, 131354,
    39905, 100653, 54265, 196378, 206514, 189317, 120467, 26651, 49604, 102800, 212145, 296902,
    217326, 188459, 124709, 40740, 23553, 146415, 34341, 97453, 147869, 296126, 109215, 237414,
    273905, 279627, 201108, 7175, 277182, 322743, 180568, 99307, 282340, 58556, 310847, 267860]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [45681, 211137, 228170, 118946, 228180, 50745, 231882, 8389, 138142, 731, 76728, 104457, 104535,
    145173, 20512, 206990, 3090, 102363, 203365, 80533, 76797, 199621, 51693, 84814, 280352,
    39672, 102727, 59695, 21292, 2130, 175286, 22480, 122159, 51450, 141204, 9316, 35626, 198686,
    207305, 207726, 9143, 212514, 131354, 39905, 156874, 118585, 27762, 196378, 189317, 207423,
    40128, 120467, 172310, 10738, 274115, 212145, 217326, 188459, 63161, 3771, 124709, 119245,
    83217, 23553, 63364, 2888, 97453, 109472, 12445, 324256, 64756, 240845, 296126, 279627,
    201108, 7175, 322743, 298623, 310847, 69225, 310372, 284216]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38, 204280, 8108, 8122, 28302, 228145, 20120, 75791, 25468, 58945, 55, 78, 45726, 20204,
    136948, 228170, 203141, 172, 51569, 198450, 49455, 25820, 92352, 211137, 468, 198512, 8359,
    20652, 82776, 95826, 141204, 101, 76728, 94169, 31682, 228180, 74713, 120427, 32729, 31728,
    8389, 8558, 8623, 104449, 25779, 217461, 198528, 204529, 80387, 36408, 144460, 52468, 32706,
    45734, 47187, 129782, 51693, 245081, 206990, 118304, 192608, 39672, 21377, 80533, 35905,
    192689, 50022, 198714, 145602, 9143, 60411, 59931, 142192, 31750, 120279, 9512, 116783,
    102363, 102727, 151224, 310098, 180790, 70510, 92412, 121694, 9316, 3090, 47284, 32788, 9155,
    277492, 10897, 232025, 239384, 10779, 96567, 75540, 21338, 1511, 198627, 27564, 77819, 30000,
    151137, 48054, 100418, 122323, 52665, 82942, 228249, 163476, 231995, 77455, 13008, 138295,
    144474, 50065, 287099, 229507, 188307, 119129, 54556, 131479, 175286, 217326, 188459, 224621,
    314193, 3662, 4025, 214395, 50999, 49003, 124484, 72181, 301850, 4393, 30558, 48726, 35626,
    9121, 1667, 21562, 9090, 151777, 21439, 102743, 207992, 83399, 155098, 46279, 22241, 171880,
    156874, 268533, 230429, 2104, 11049, 222208, 61938, 156741, 207423, 48820, 136754, 104663,
    10738, 154391, 38837, 23306, 274115, 230262, 75440, 216404, 116969, 95332, 54902, 180298,
    217538, 136126, 2570, 124917, 40260, 224656, 49619, 93703, 40640, 55360, 138681, 26853,
    199307, 117272, 121764, 135470, 26910, 232473, 102121, 224868, 12462, 218717, 23609, 204347,
    105315, 324256, 64756, 5498, 88170, 298471, 197260, 244143, 279627, 320482, 307549, 15708,
    324915, 265716, 244156, 6751, 130917, 238446, 140366, 57019, 299952, 233867, 304818, 326380,
    68080, 234100, 297815, 298623, 243568, 289750, 222567, 69225, 196100, 218948, 302538]
private theorem eq64 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 4, 3) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [27232, 69907, 141152, 33271, 118151, 266576, 118190, 38711, 8597, 47155, 51589, 150902, 59075,
    70460, 217503, 36370, 108577, 222330, 92372, 116000, 52148, 122300, 47398, 110131, 131018,
    308138, 10914, 197563, 240102, 151130, 184467, 101695, 203262, 102606, 49527, 20838, 110315,
    91401, 35683, 77994, 163823, 224553, 219612, 94659, 163580, 142276, 144121, 122639, 225000,
    41768, 193842, 103480, 147182, 214835, 220001, 299693, 325349, 274814, 137705, 7260, 299546,
    255899]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, 7) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [27232, 20216, 35870, 38703, 33271, 141152, 28286, 213926, 35551, 59075, 266576, 51899, 47155,
    8597, 109876, 108577, 122300, 217503, 120002, 130477, 222330, 52148, 116000, 240102, 131018,
    308138, 69934, 38711, 49527, 110315, 10914, 11715, 291318, 241943, 208270, 185095, 224553,
    219612, 142276, 124370, 220001, 204380, 144024, 7260, 255899]
private theorem eq66 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 8, 5) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [20216, 35870, 38703, 28286, 33271, 118151, 213926, 35551, 70456, 51899, 109876, 145173, 404,
    173473, 50745, 240102, 110212, 52148, 219241, 76797, 145637, 21292, 22480, 219612, 217311,
    51450, 84814, 1269, 198775, 198686, 85631, 110106, 21324, 39905, 91401, 93583, 143064, 118585,
    291318, 163823, 245428, 142276, 120557, 197662, 109111, 240845, 132597, 296126, 204380, 7175,
    212866]
private theorem eq67 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [39162, 35870, 38703, 141152, 118151, 38711, 213926, 91177, 70460, 224074, 705, 51899, 79256,
    35586, 36370, 118190, 51450, 116000, 120002, 122300, 50747, 20694, 145637, 198775, 110106,
    219612, 234971, 147182, 82841, 8898, 47398, 203262, 21292, 110131, 143064, 118585, 11715,
    206749, 53447, 169243, 291318, 146111, 163823, 208270, 22480, 23253, 122639, 41768, 193842,
    103480, 111730, 109111, 204380, 57362, 255899, 276473]
private theorem eq68 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 8, 7) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,4,3) (1,0,1) R05.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,4,1) (1,0,1) R05.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,4,1) (1,0,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,4,3) (1,0,1) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,4,-1) (1,0,1) R05.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,4,-3) (1,0,1) R05.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,4,-3) (1,0,1) R05.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,4,-1) (1,0,1) R05.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 29 dirs17 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo3.R05.PosY
