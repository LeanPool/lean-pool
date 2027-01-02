/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.PosY
/-- Packed bitset 0 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask0 : Nat := sunMask% [
  "555dd56e6ee644ccccfffffff6fee6444dc44efccce54cf4644cc5444cc44d4ec464fccc5f5df5ffffff54",
  "4cf4f44cf4444cc4444dd4666eff666eff444fffffffff6efeffdccfff46fefff54eff4c4effffffff454e",
  "ffc4feffdfdg10/44efff55fff444efff44effffffff6f6e76444c5cfffffff4fc54cccdfc66fe76cdcffc",
  "666e7f445c744dfc54ffffff5f5d55ffffff444c74f4ccf4ffffff444cd4444c47666e6f444c4dffffff44",
  "fc456f4df546fc47c54cf7446c45454c45454c45f4df4d5f5d55ffffff444c65ff4cf7444ec5444cc554fd",
  "4c66ff664cfd6cffffff44fd4564fd44fffffff7fff6ffffff44fd4465fdf54cfd5fdffd55ffffffccfdec",
  "f4fdf455fdf544fdc4e44d45ffffff644c4dfffffff4fe45644d4566fc45e5fcf5644c45fffffff54c4564",
  "fc4d7f5d75ffffff644c65f44ff76e4ccf666cc54fcc446fee664fcc4dg12/4fcdf4cffdc4efccff4fccf5",
  "4fdc446fee67cfdccc5fdd5g15/ddf54fccc44ffec4755f55666f66644f4cffffff64ff44f44f44f6ff44f",
  "54ff4eccfcdffffff654f44e4df4c7fdf55ffffff744f64f45ff4666fe664ffc4444d64ffffff644c6dg12",
  "/555d7566fe66c74cf4444c65f4fc644d4c6444fc7c5f7f75ffffff646d6cf44cffccccec755df55f5d55f",
  "fffff55dfddg12/777f7777ff77d55dfddfddfd555d5f5f5d5575dffddf5d5dffffff555d75f55df5555fd",
  "5555ddf446ccc666efe646ceeffffff4cfcce44edccf6fccce56cff446ccdffffff456cccffffffdffdfdf",
  "fffff4f6ceff4ecfcf4eecc44fcce555d557f7f7f555d7dffffff55ffd7ff5d555ffd75ffffff775d55555",
  "dd5777f7755fd5f5ffd75ffffff555d75f75df5fddfdd575df5cdccfcffffffddcccfffffffcdfcccddcdc",
  "ccffecccdccfccfcccdcdeccecdcccceffeeedfddddffffffcdfcecfddcfccdfcccffffff557d55ffffffc",
  "cccccffffff44fc44464d44f7fd55c54cf4444c45cfcccc676e6644dc4cdfddddg13/4ccff444cc6c44fc4",
  "d5fdf5ffffff5fdd7dffffff55fd7555dd7557fd7fd5ddf57fdd7555dd757fff775dfd7d7fdd75ffffffdd",
  "ddfdf5dff5fdddf575ddf5ffffff66fe6f4cfe6cffffff64fe6454ff6446fec4c5fefc44ff47ffffff57ff",
  "5555ff5fdfff55ffffff44fe64fcfefcf6fee645ffcg109/cffcffeeeefedcecfcffffffcdfcfeecedfcce",
  "fcfefdeefcccecfdccecfffffffffcfcfcdffdfdg13/eecfeeeeefeccedfcg108/4c4c466e6e664c4cccff",
  "fffffcfc444e4fc44efd44cd4cf44e4c454c4ff44d4d644cff5c5f5d55ffffff4c4c74fe4cf44c4cd4ffff",
  "ff4c7c466e7ee6g12/4dfc46ffffff4ffc44cd5cf4ffffff4e5c544fdd645dfd5d5fdf55ffffff4f5c64fc",
  "5df64c5cf4g31/efefef66f767ffe76ffffff766e77f76e76776e767ffe7e7fff77ffffff76fe76fefefef",
  "eeeff766ff64f7c4cff6e6e4f6cccffffff5ffd7dcfefcc4ffc4ccfecfcdfeced4ffc4cff7d5f4fff4e5f7",
  "d5dffffff6f6ceeffecfe4feccf4ffdccc4ccf666fef644ccfeffffff64fdf44fcdfcfffffffdccf576eef",
  "766eef667eef6ffffff5fddf5g13/4ccf555dff5ffffff44cc4c66ee6e64cccfffffff4cfc5c44cdec46fc",
  "cdffffff44cc4d44cc4c45ec4c44dcdcffdd5dffffff54cf6cf4cdfc44cccc45ccec4c4f64fffffffc4f6c",
  "ffffff4cff6ccccfec4eff65cd4fff4d7f65ffffff4dfff46cdfec5f5f75ffffff4c4f64fc4ff4fffffffc",
  "4fe4544c46666ef74c4cceffffff44fc44444d4446fcf4c54cf4444c45444cd44d4c4444dc4c5f5d55ffff",
  "ff444cf4f44cf4444cc4644cc4d57f57ffffff557dfdffffff77ff77ffffff57ff55dd7df5557d5555fd55",
  "5f7d5f55ff5d5f7d55ffffff55fd75ff7df55d7df5757dd5555f5fffffff555f5fffffff55ff5f555f5f57",
  "ff5fd55fffdddfdfffffff555fff55df5fdfdfdg14/55fff77ffff55fffff54e5f666e7f44ce7fffffff45",
  "fe7ff46f5f46ff5fc54eff444f5ff44e5fffffff44dedf5f5f5fffffff544e7ff44fff444edf4f4eff"]

/-- Packed bitset 1 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask1 : Nat := sunMask% [
  "555dd5666ee6444cccfffffff6fee6444dc446fcc4c54cf4444cc5444cc4454cc444dccc5f5df5ffffff54",
  "4cf4f44cf4444cc4444dd4666eff666eff444fffffffff66feffdccfff46fefff54eff444effffffff454e",
  "ff44feff5f5g10/44efff55fff444efff44effffffff6f6e76444c5cfffffff4fc54cccdfc66fe76cdcffc",
  "666e7f445c7445fc54ffffff5f5d55ffffff444c74f44cf4ffffff444cd4444c47666e6f444c4dffffff44",
  "fc454f4df546fc47c54cf7444c45454c45454c45f4df4d5f5d55ffffff444c65ff4cf7444cc5444cc554fd",
  "4466ff6644fd4cffffff44fd4544fd44fffffff7fff6ffffff44fd4445fdf544fd5f5ffd55ffffffccfdec",
  "f4fdf455fdf544fdc4644d45ffffff644c4dfffffff4fc45644d4566fc45e5fcf5644c45fffffff54c4564",
  "fc4d7f5d75ffffff644c65f44df7644ccf644cc54fcc446fee664fcc4dg12/4fcdf44ffd44cfccff4fccf5",
  "4fdc446fee67cfdccc5fdd5g15/ddf54fccc44ffcc4755f55666f66644f4cffffff64ff44f44f44f6ff44f",
  "54ff4eccfcdffffff654f4464df4c7f5f55ffffff744f64f45ff4666fe664ffc4444d64ffffff444c6dg12",
  "/555d7566fe66c54cf4444c65f4fc64454c6444fc7c5f5d75ffffff444d64f44cffccccec555df55f5d55f",
  "fffff555f5dg12/777f7777ff77d55df5ddddfd555d5f5f5d5555ddfd5f5d55ffffff555d75f55df5555dd",
  "5555ddf446ccc666efe446cceffffff44fcce446dccf6fcccc56cff446ccdffffff456cccffffff5f7dfdf",
  "fffff4f6ceff46cfcf46ccc44fcce555d55777f7f555d5dffffff55ff57ff5d5557fd75ffffff555d55555",
  "d55777f7755fd5f5ffd75ffffff555d75f55df5fddfdd555df5cdccfcffffffddcccfffffffcdfcccddcdc",
  "ccffccccdccfccfcccdcdcccecdcccceffeeedfddddffffffcdfcecfddcfccdfcccffffff555d55ffffffc",
  "cccccffffff44fc44444d44f7fd55c54cf4444c45cfcccc676e6644dc4cdfddddg13/44cff444cc6444fc4",
  "55fdf5ffffff5fdd7dffffff55fd7555dd7557fd7fd5ddf55fdd7555dd7577ff7755dd7d5fdd75ffffffdd",
  "ddfdf5dff5f5ddf555ddf5ffffff66fe6f44fe4cffffff44fe6454ff6446fe44c5fef444ff47ffffff55ff",
  "5555ff5f5fff55ffffff44fe64fcfefcf6fee645ffcg109/cffcffeeeefedcecfcffffffcdfcfeccedfcce",
  "fcfefdecfcccecfdccecfffffffffcfcfcdffdfdg13/cecfeeeeefeccedfcg108/4c4c466e6e664c4c4cff",
  "fffffcfc444c4d444efd44cd4cf44c4c454c4ff44d4d644cff5c5f5d55ffffff4c4c74fc4cf44c4cd4ffff",
  "ff4c5c466e7e66g12/4dfc46ffffff4ffc44cd5cf4ffffff4c5c544d5d645dfd5d5f5d55ffffff4f5c64fc",
  "5df64c5cf4g31/efefe766f767ffe76ffffff766e77f76e76776e767ffe7e7fff77ffffff76fe76fefefef",
  "eeeff766ff64f7c4cff6e6e4f6c4cffffff5ffd7dcfefcc4ffc4ccf6cfcdfeced4ffc4cff7d5f4fff4e5f7",
  "d5dffffff4f6c6effecfe4f6ccf4ffdcc44ccf666fef644ccfeffffff44fdf44fcdf4fffffff5ccf576eef",
  "766eef667eef6ffffff5fddf5g13/4ccf555ddf5ffffff44cc4c66ee6e44cc4fffffff44fc5c44cd6c46fc",
  "4dffffff44cc4d44cc4c45cc4c44dc5cffdd5dffffff54cf6cf4cdfc44cccc45ccec4c4f64fffffffc4f6c",
  "ffffff4cff64cccfec4eff65cd4fff4d5f65ffffff4dfff44cdf6c5f5f75ffffff4c4f64fc4ff4fffffffc",
  "4fe4544c46666ef7444c4effffff44fc44444d4446fcf4c54cf4444c45444c54454c4444dc4c5f5d55ffff",
  "ff444cf4f44cf4444cc4444cc4557d57ffffff557dfdffffff77ff77ffffff57ff55d57df5557d55557d55",
  "5f7d5f55ff5d5f7d55ffffff55fd75ff7df5557df5557dd5555f5fffffff555f5fffffff55ff5f555f5f57",
  "ff5fd55fffdddfdfffffff555fff55df5fdfdfdg14/55fff77ffff55fffff54e5f666e7f444e5fffffff45",
  "fe7ff44f5f46ff5fc54eff444f5ff44e5fffffff44de5f5f5f5fffffff544e7ff44fff444edf4f4eff"]

/-- Packed bitset 2 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask2 : Nat := sunMask% [
  "g32/efffffffdffffffdffffffffcccefffffffffefeffddfdg20/cccfffedg39/7g24/dg11/dg10/7g17/",
  "eeeg10/eg23/effeg11/dfffffff6fffdg14/7ff7g25/effdeg15/eg11/cfdffeffffffdg16/dcg16/ddfd",
  "g27/cg12/effffffefffffff6fdfdf7ff7ffffffff7fff7g15/dg11/dd5g19/7fdfffefdceg123/eg23/dd",
  "g22/eg54/efffff6ffffffffeffffff6f7fffffdfff7ff5g26/dfd5g10/7g14/eg35/77f7ffffffff7fff7",
  "fffffff7fd75g14/7ff7fffffff7fd7g16/dg33/77f7ff7ff7ffffffdg17/dffffffff7ddg10/d7fffffff",
  "f7ffdffffdg10/effeffffeg15/eg11/7g18/dg11/dfdg55/7ffffff7g22/77ff5g17/5fffffff7g161/7f",
  "ffff7ff5ff77g11/dfdg15/dfddg57/dfdffff7ffffffff7fff5ffffffffddf5g14/ddf5ffffffffddg11/",
  "dfffffdg11/eeffffe6efffffffffefdffff7effffdg23/ddg11/5g22/eg130/eg11/cffffeffefffdffff",
  "fffdg21/efefffdg21/eeeffffeffeg140/7g11/7g11/5fffffddg11/ddfffffffffddg30/eg36/dg10/de",
  "fffffdg10/dg20/eg65/77f7g57/effeg15/dffffeffeg11/dg39/dg10/edfffffdfefffffffffefefffff",
  "efffffff6fffdg17/dg15/efeg11/5g19/7g25/eeg10/efdf7effef7ffdg14/6ce4cfffffffffeffffdfdd",
  "fffffff7dg10/ececfffeefeg16/6g15/eg32/dg20/dg29/efffffffeefffffff6ffffffeffeg11/dfffff",
  "fff4fdfffdfdcffffffff5fdffffffff7g11/74fffffefceg25/7g14/5ffffff5g15/ddg10/ddg10/d7g35",
  "/7g20/7ff7ff77g29/dg22/7g18/eeg15/7fefff76ffff7fffff7g11/6feg11/effff5g10/7g11/6feffff",
  "eeff"]

/-- Packed bitset 3 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask3 : Nat := sunMask% [
  "g56/cfceg38/cfcfffedg39/7g47/7g17/eeeg10/eg26/eg19/6fffdg43/efffeg139/7ff7g62/7g157/dg",
  "93/effffffff7g68/eg35/7ff7g20/7fd75g25/7fdg17/dg33/7ff7ff7ff7g56/7ffdg15/effeg155/dg18",
  "7/7fffff7ff7g15/dfdg76/dfdffff7g22/df5g26/ddg17/dg29/efdffff7fffffdg59/eg142/eg41/eg34",
  "/eg382/7ff7g57/effeg23/eg62/eg20/eg13/7fffdg67/7g37/efffffffff7ffdg15/cf4g10/eg15/7dg1",
  "1/cfcg93/dg29/eg16/efffffffffeg20/eg49/dg26/7g14/5g46/dg57/7g78/eeg15/7fefff7fffff7g17",
  "/6g13/eg15/7g22/"]

/-- Packed bitset 4 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask4 : Nat := sunMask% [
  "g32/efffffffdg15/eefeg15/dfdg21/effffedg39/7g36/dg10/7g17/eeg11/eg23/effeg19/7g18/7ff7",
  "g29/eg125/eg13/7ff7g42/5g19/7fdffffffeeg123/eg23/dg84/6ffffffffeffffff7f7fffffdg33/dfd",
  "dg25/eg35/77f7g20/7ff77g14/7ff7fffffff7g19/dg34/7f7ff7ff7g33/7ddg10/dfffffffff7fffffff",
  "dg10/effeffffeg15/eg42/dfdg107/dg169/7fffff7ff7g33/dfdg58/dfdffff7g39/ddfdffffffffddg1",
  "1/dfffffdg17/e6eg11/dffff7fffffdg36/5g153/eg11/cg11/dg29/efefffdg21/efffffffffeg275/eg",
  "16/dg86/7ff7g57/eg23/effeg83/efffffefffffff7fffdg47/7g19/7g25/eeg10/efdg10/dg14/efeg11",
  "/eg16/dg11/dffffffefeg86/dg29/efffffffeefffffff7ffffffeffeg20/6g17/5fdffffffff7g20/dg4",
  "1/dg34/ddg68/7g36/dg22/7g19/eg15/7fefff77ffff7g17/6feg11/effffdg24/effffffff"]

/-- Packed bitset 5 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask5 : Nat := sunMask% [
  "g27/eeeffffdefffffffffcfdffffffffcfccffdfddfffeg16/eg11/cdcfffffdg10/eg15/efefffcfffff",
  "7fffff5feg16/dg22/66eg15/45g11/effeg13/6fe7efcfffeg11/cfffffffcfd7cg43/47fd6ffffffffeg",
  "16/eg13/dfffdfdfffffffffdfdffffddg34/effffcfffff6ff6effffeeg13/6ff6ff6ff4ffffffff7fff7",
  "g15/dg21/effeg10/dfff7ffd7g112/77g33/ddg28/edcg46/eg20/4ff4ffffffffdfff5g13/dffddfcdfc",
  "dg13/e6f6fffffffff6feff4ffdfffff77g25/5ff7ffffffff7g11/dfd75fffffffdfffdg14/7f7g14/55f",
  "f7g31/7fffff7ff77fdfffdg16/dg35/dff5ffdfffffffffeffeg19/4ffcffffffff5g21/dg37/6ffeffff",
  "f77g33/d7g15/7fd7fffffffdg18/7f7g11/dg10/efeg28/ceffffdffdfdfdfffffffffdcefffffffffeeg",
  "16/eeg10/dcffffffff7ff77g28/dff7ff57f5fff5ffffffffdfdffffffffddfdg32/55fd7g25/7fffffff",
  "f7ff7ff7ff7fdf5fffffffdfdf5g11/dg26/dg18/eeg16/efeffff6effffdg23/dg23/7g11/eg118/eg23/",
  "eg11/dfffffeg10/edfffffffffcfefdg184/dg15/5ffffdddg48/77g22/7g12/7fffff7g10/7g27/7g11/",
  "7g65/7f7g44/77ff7ffffffffeefeg23/efffdfffffffdg38/6eg10/edfffffffffefefffffefeg23/efff",
  "ffffdfcfdg61/6g35/7ffdg14/ecf4ffffffffeg17/7ff7fffffffffcfcff7dffffeef77g25/cffeffffff",
  "7g19/dfffdg19/e6g16/c5fe7f6ff6fffeg16/6ff6ff6ffeffffffffdfffdg13/dffdffefffdg26/6fdff5",
  "7fc7f7ff77g19/7g11/7ff5ffdfdf5g10/57fffdfffdfffdg16/7fffffffff7dg45/7ff7ffdg17/ddfffff",
  "dg34/5fffff7g23/7fffff7fffff7fffff5g11/ddg11/dg16/7g12/dfffffffff"]

/-- Packed bitset 6 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask6 : Nat := sunMask% [
  "g133/eg11/7g47/6eg16/67g11/effeg13/6fffefcfffeg11/cfffffffcfffdg43/67ffeg62/dg40/dffff",
  "ffffeeffffeeg16/6fffffeg12/7g40/eg166/ddg206/dg23/dfdfdfffffffdg77/7ff77fffffdg16/dg35",
  "/dff7g12/effeg19/5ffcg77/77g33/d7g15/7fdffffffffdg43/eg31/efffffffffdfdg21/eg17/eg11/d",
  "fffffffff7ff77g28/dff7ff57fffff7g22/dg32/5ffdg46/df5fffffffdfdfdg57/eg17/efeffffeeg28/",
  "dg35/eg142/eg11/dfffffeg10/eg10/cfeg186/dg22/dg208/7f7g45/7g112/efefffffefeg23/effffff",
  "fffcfdg61/6g35/7g18/ef5ffffffffeg20/7fffffffffefdff7dg44/7g23/dg38/7ffff6ff6g20/6g41/e",
  "g32/dff7ffeff7ff77g34/dffffdf5g15/dfffdg20/7g80/ddg40/5g112/"]

/-- Packed bitset 7 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask7 : Nat := sunMask% [
  "g117/eg15/efefffffffff7fffff5feg39/66g16/67g28/7ff7g18/dfffffffffdfdg43/57ff7g112/eeff",
  "fffeg16/6fffff6g12/7g207/ddg28/edcg175/dg23/dfdfffffffffdg36/dg34/7fffff7ff77fdfffdg16",
  "/dg35/dff5g35/4ffcffffffff5g59/6ffeffffff7g50/7g10/dg43/eg31/eg51/eg21/7ff77g28/dff7ff",
  "57f7fff7g22/dg32/5fff7g34/7ff7fffffffdf5fffffffffdfdg77/effffeeg28/dg35/eg154/dg17/dff",
  "fffffffdfffdg416/7f7g45/7g112/efefffffefeg23/efffffffdfcfdg61/6g35/7g18/ef4g26/7ff7g14",
  "/7dffffeff77g35/7g43/eg17/c5fe7f6ff6g20/6ffeg14/dg27/dg31/7ffe7f7fff7g19/7g14/dffdfdf5",
  "g10/dffffdfffdfffdg97/ddg40/5g112/"]

/-- Packed bitset 8 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask8 : Nat := sunMask% [
  "g47/dffffffffcfceg38/cdcg16/eg15/efefffffffff7g47/7g17/eg12/effeg13/6fffefefffeg11/dff",
  "fffffefffdg43/efffeg142/7g12/7g207/ddg101/5g12/5g20/dfddg16/7g50/7ff7ffffffff7g13/d7dg",
  "11/dg16/7g50/7fffff7ff7ffffffdg52/dg15/effeg22/dg30/dg98/7ff7g190/dff7ff5ff7g12/dfdfff",
  "ffffffdfdg71/7ffffffff7fff5fffffffffdf5g38/dg38/effff7fffffdg23/dg23/7g11/eg142/eg11/d",
  "g16/edg11/efdg416/7f7g57/eefeg23/eg11/dg50/edg17/efeg23/eg11/dg97/7ffdg15/cf4g26/7g12/",
  "cfcg38/eg33/dg37/effefffffffffeg38/dg23/dg34/cg26/7g14/5ffffff5g15/dfffffffdg27/dg45/7",
  "ff7g27/dg64/7g11/7fffff7g24/dg16/7g12/dfffffffff"]

/-- Packed bitset 9 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask9 : Nat := sunMask% [
  "7ffff7g19/efeee5cffd67efeeeg12/5c4cc5g25/e6ffffc4cf4dd4dc45c6dd6ffffffefeeg14/eefefffc",
  "ffff46feg20/d55fffcffeg15/66efff77fffedfffff64effffffffefeef6g13/6fe7eecfffe6ffe76g12/",
  "447c757dfdf5g36/447cd4g109/6ff6efffffeg13/6ff6f76ff66g18/77ff7f77fff77fff7g20/6fff6f7g",
  "11/6ef77g19/6fe7f75ff57e6fc55g19/57d5565fc5dg12/ef6efff76ff7ef6ddf66fcd56fee66efeef7g1",
  "8/6ffff6dfffccg12/4fdcf57ffff7cfdcdcg20/ddf5fffffffffec4g11/6g12/e6ff6ef4ff4g25/75df55",
  "e5df4cg13/77g15/66fff666ff66g24/55ff7776ffe6g15/d6f7f7ff745fd7eg12/e66g15/7f7df77fff77",
  "g24/77ff7777ff77g18/5f5f5575dffdg20/dff5d5ffd5555fdf6eeeefefeeg14/eefeefccffcff7fccg19",
  "/5dfdfdg25/cecfdf7ffef54fccf7ffff7g29/77ffff5g12/555ff7f77ff755g24/5ff5fddffdffffffffe",
  "efeg29/effffeeg15/eeg11/eeg15/efffffffeffffeeffffff77ff77g19/7ffff57ff57f7fd5dg12/dfdd",
  "df777f77g25/5ddffd5fdf7d55ff7fffff7g19/7ff7f55ff7f57fdg14/57fff57fff777fff7g20/7fffffd",
  "ddfd75ddf5g25/efffefcff67deffcg19/5fffd77fff7g14/efffffcfffcffffe75dffcg115/efeefeg12/",
  "effeffeffffecefcfeg12/ccecfffffffffdfefcg23/eefeffefeeffeg108/7ffff7g19/efefeffffff6ff",
  "f76g12/6efff77fff77g25/efeg14/7fff77fffff7g16/7fffffff5ffdf5g12/dffd555fff755dfd5dg14/",
  "7ffffd7df7df7df5g31/efffefefffeg19/7fef777fffffffefeg15/eg19/6ffffffffeefeg16/7fefffee",
  "4fff4cg20/7d5g19/ef6effffecfecfedcf5ffdddeefefeeffefeg18/cffffeg56/dffddfdffdfffffff6e",
  "f7fefeeg14/eefeffc4ffffc6fdcg13/c5cd4ff5fdffc5dcdg14/6effff5ddffd5cdcff5ddfffeef66g18/",
  "eeff6eccffeeeeff65g18/dffff5efdfecg12/ee6ffffe4ff6fffffffc4fe4fffeefefeeg14/efffefefff",
  "ffeffeg14/efeeffdfdddfdfddg14/efeefffdccfdffefeffdddddf7ff77g19/7ff7fffffffd7ff5dg12/5",
  "5ff5fff7ddf5dff7dg20/7df5df7df57d7ddd77ff7g23/7f77ff7f57ff7g19/75ffff55df7g20/55g10/5g",
  "29/7g10/d7g17/55fffffffffdfdg16/77ffff55fffd5ffffdfffff"]

/-- Packed bitset 10 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask10 : Nat := sunMask% [
  "g34/deg20/cfcg39/cdccfffdg10/eeg15/efefffffffff7g65/efeg10/effeg13/7fffffefffeg19/6fff",
  "dg43/efffeg109/6ff6eg19/6fffff6ff7g56/efffef7g122/77g34/dg52/dfdg43/eff5g33/dfcdg31/ef",
  "ffffffff7g25/7ff7g22/d7g10/dg35/dg33/7ff7ff7ff7g30/dg25/7ffddg14/eg25/dg60/dg107/dffff",
  "fdg115/7ff7g29/5ff7ff7g15/dfdg74/7ffffffff7g24/5g38/dffdg35/effff7fffffdg54/cffffeffff",
  "fdg136/efffffffefffdg16/edg11/efcg35/eg221/7g52/77g38/7g64/7g60/eefeg23/eg57/efeffeg18",
  "/efeg23/eg59/dfffffdfffffff6g25/efffffffff7ffdg15/cf4g10/eg28/cfcffffffffeef77g25/eg71",
  "/efffffffeefffeeg46/eg11/dg24/cfdfffffffffddfffff77g19/7g14/5g17/5g12/dg26/7dfdg43/7g3",
  "0/dg64/7g11/7g17/7g12/dg28/7g10/"]

/-- Packed bitset 11 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask11 : Nat := sunMask% [
  "g27/efefdffdeg20/dffdg26/effffffffcffddddffffdg26/efefffcfffff7g31/eg15/66g16/6g29/7g1",
  "5/7g15/dfdg43/5fff7g119/eg13/eff7ffeff6g74/eg23/efeg11/dg29/cg17/eg10/7dfffefffffffff7",
  "g34/dg28/ddcg23/dg43/4ff4g33/dfcdg14/7g16/6fffffeff6g26/5ff7g23/7ffffffffdg18/eg20/7g3",
  "1/7fffff7ff77g25/dfffdg25/5ffd5f5ffdffeefeg26/cffcg56/efffdfffffff6ffeffffff7g49/5fff7",
  "fffffffdg27/7fdfffdfffffffffeg31/eg51/efffffffeg13/7ff77g19/7ffffffff5ff7ff5g62/5dff7g",
  "34/7ff7fdg19/5g37/dddfdg35/effff6fffffdg54/cffffe7fdffdg148/dg15/dfdfffffffffdfffdg256",
  "/77g22/7g12/7g16/77g26/7ffffffff7ff7ff7g113/7g109/efefffffefeg23/eg59/dg13/6ff7g32/7g1",
  "7/5ff5ffffffffdg17/7g17/5fffffeff77g35/7g28/eg14/e7ffffffff7fffffffc5fe7ffffeg90/dg13/",
  "7fff7g19/7g14/dg17/dffffffffdfffdg23/7ff7ff5g34/7ffffffff7g30/dg34/5g112/"]

/-- Packed bitset 12 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask12 : Nat := sunMask% [
  "7g24/efeff5cfffffefeg14/5f5g28/e6ffffe6effdf4fffddfdg27/efeffffffff76g31/eg16/7fffff7g",
  "10/eeg28/7g10/7ffff7g12/dffff7g42/dffdg135/eff7f7efff7g30/7fff7g145/6fee6eefeeg20/efff",
  "ffdfffceg12/7g11/efdddeg20/dg46/4ffdg31/efdf4g15/7g15/eefffff6ff6g25/55fff776ffe7g16/7",
  "fffffff7dff7g13/eg23/7fff7g31/77ff77g24/7ddg23/dff7ffffd7fdffdf6eeg28/cg70/dcffdf7g53/",
  "55g10/7dg24/dff7g121/7ff7g20/7g11/7fd5g51/dffffffdffffdg33/5fffffd7g16/57fff7ffffff7ff",
  "f7g27/dg34/efffefefff7deffcg29/7g20/cfffeffffefddffcg136/effeffffecffcfeg12/ddg11/dfef",
  "eg31/eeffeg108/7g24/efefeffffff6ffff6g17/7g31/efeg42/7g29/7g11/7g15/7fffff7fffff7g34/e",
  "fffefefffeg33/efeg15/eg19/eg28/7fefffff6fff7g43/ef6fffffeefeeg11/effeffeffeg20/cg61/dg",
  "16/eff7g20/efefff4fffff6fdeg14/5ff7ffffffffdfcg15/efffffdg11/dfdfffeef7g19/eeg10/eeg28",
  "/eg18/e7g16/ccg112/7g23/7g10/dfffdg25/7dg24/7ff7ff7ff7fdfddg31/77ffff57g28/7fdf7g21/5g",
  "10/dg112/"]

/-- Packed bitset 13 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask13 : Nat := sunMask% [
  "g30/deg22/deg29/efffffeffffdfffffdeg40/57g53/7g11/eg45/7g13/7fff5g42/dffffdg109/6ff6g2",
  "0/6ffff76fff7g19/7ff7g32/6fffef7g11/6ff77g19/6g10/e7ff77g42/effffff7g11/effff6fff66g24",
  "/6ffff7fffffdg12/6ffff7ffffffeffffcg23/dg10/ecg11/eg13/efffefeffdg35/ccg31/efffef7ff67",
  "g24/77fff7g22/6g25/eg53/77fff777ff77g29/dg23/dd7ffddffffdfeeg28/ceg63/dffffffdeffdg42/",
  "dg53/dfffffdg115/7ff7g20/7fffff7ffdff7ff7g50/7ffffdg36/7ffff57g22/57fff5g31/7fffffffff",
  "dg31/efffefffff7dfffdg50/efffcffffefdfffcg139/efffffcg17/ceg15/cg23/eeffffefffffeg108/",
  "7g35/7g17/7g58/7g30/dffffdg16/75g10/ddg24/dffffdg35/eg25/7fff7g11/eg35/eg30/efffffeg47",
  "/eg11/eg41/cg64/ddffffdfffffffeff7g20/effffe6ffffe7g16/efff6fffffffeg18/efffff7fffffff",
  "feg11/76g24/ceffffefff75g24/effffeg13/efffffefffefffffffefffdg109/7ff77g19/7g11/7ff7dg",
  "29/dg23/dfffffdfffffff7g28/77ffff57g53/7g124/"]

/-- Packed bitset 14 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask14 : Nat := sunMask% [
  "g12/dffdddg12/eeeffedfffdg13/eeccceg12/dffdfdffffffdfddfdffffffcececcceedfffeeefffefeg",
  "26/57g34/dfdg28/eeeg13/edf7dfdg12/eeeffeg19/6fdf5g12/5f5df5g14/cdfcfffffffffdfcg109/6f",
  "f6efeg17/6ffff76ff77g19/6ff6g18/7g13/6fffe77ffffffffeee6ef67ffffffff7f7ffffffff6feffff",
  "ffffe7ff7g31/7f7fffffffff7ffffff66fff7e6feffeeeff6fff66fffefffffdddg12/6feff6dg17/6ffe",
  "f6g12/5fdg17/ddfdffefeecffeccffff7ffefffeff7f5ffffffffefffdfe7f7fffffdg27/dfceffdfddff",
  "ffffffdg16/efffe6feff7g24/777f77g21/d67fffffffffdff5f7f77ffffff7ffdffffefffffefeffffdg",
  "14/dfffddg12/7f7f7777ff7g30/ddf7d5dfffffffffdfff77dfd57ffddfffddfefeefefffffeff7dfffff",
  "fffdffcff6feffffffdg44/5ffdffffecfcg29/dg41/dg17/dg11/dfffffdfffffdfffffdg108/77g10/df",
  "ffdg14/7ff7ff7ff7g13/dfdfdfffffffffdfffdfdfdg14/7dg27/dffffdfffffff7fffd77ff7g19/57df7",
  "5g12/7fdff5ffffffdfdffff7dffdfffffdfffffdfffffffeffffdfff7dfffffff6fffd7fff77dfffdg29/",
  "dfdffff5g11/dfefffcf6ffeedfffcg124/dg11/cffefeffecffdg14/dffdg11/efcdffdg15/eeefeeeeef",
  "eefeffeg108/7ffff7g24/7ffff7dg17/5g15/df5g11/5g28/7fefeg14/dffdffffffffcffddg16/cf4g10",
  "/dd5fff55ffffff5ffdfdff7dfe4e7efcg46/7g14/7ff77g48/effffeg26/effecg59/cfeg10/7fffffeff",
  "fedg12/7fffdeffffeg18/66g16/5ffff5g13/7fffd57fffdffffff67ee6g10/ddfffffffdefcfd66effe7",
  "7ffdg13/cfcc4cffffffeffcdcffdffdffffff7fdffdf7ddfd4ecdcccffcfcfeef76g24/eeeffe4fff7g25",
  "/effffc7fff77ffffffffdffdfe4ffeg12/76fe66fefefffffddffffffff7ffff6f6f76g32/ddff7f5d57f",
  "fffff7ffdffff4cg11/ddfffff77ffffffdf7dfdfffffff7g11/7ff7g29/dd5f7d5g15/7ffd5f7dfdfffff",
  "f77g12/7fffffffffdfffff777fff57g30/dfffdfdg16/75fff77ffffdfffffffee7ffefeffffff7ffffff",
  "ff7fefff76f7f67ff5g14/64e5fffffffffdeffffdfdfffffff7fdffff64fff6f4effffffff"]

/-- Packed bitset 15 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask15 : Nat := sunMask% [
  "g40/dg17/eeg17/dg22/efeg108/eg39/eg19/7g21/7g17/cg150/77ff7g20/7ff7g18/7g13/6fffef7fff",
  "fffffeeg125/dg12/7ffffeg59/dffffefefffceg16/5ffffffffeffffffff7fffffdg35/dg61/77ff7g23",
  "/77g17/7g46/ddg12/7fff7f77ff7g30/dffffdg14/7fffff7ffdg18/eg18/7g64/cg244/dg14/7fffff7f",
  "f7g35/dg48/dfffffff7fffd7fff7g19/77ff7g18/5g13/7fffdg28/7g12/d7fffffffffdg36/5g17/cfff",
  "feg385/7g29/7g59/eg22/eg10/ddffffdg18/efeg50/7g14/7ff7g84/eeg82/eg13/7fffdfffffeg41/5g",
  "13/7fffdf7g26/dg12/dg10/dg17/6g18/dg17/dffffffeffffeg36/6fff7g50/eg41/7ffff7fff7eg48/7",
  "g40/dg58/dg68/7g59/7g26/7ffffffff7fffff7ffff67ff5g14/6ff7g17/dg14/6g16/"]

/-- Packed bitset 16 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask16 : Nat := sunMask% [
  "g12/dffdg20/dfffdg15/ccceg36/dfcfcfdfedg11/eg26/57g65/eeeg14/dffffdg13/efffeg19/6fffdg",
  "47/eg138/76ff7g20/7ff7g32/6fffef7g127/efffffdddg12/7g62/dfdg23/effff5ffffffffefffdfeff",
  "7fffffdg27/dfceg31/efffeg30/77ff7g22/d77fffffffffdg14/7ffdg17/dg14/dfffddg12/7fff7f77f",
  "f7g30/dg24/d7ffdg18/eg27/dg53/cfcg29/dg41/dg35/dg132/dfffdg14/7ff7ff7ff7g15/dfdfffffff",
  "ffdg51/dffffdfffffff7fffd7fff7g19/77fff5g31/7fffdg24/dfff7dfffffffefffdffff7fdfffdg50/",
  "efffcffffeg130/dg11/cfffffffecffdg17/dg11/efcg23/eeeefffffeffeg162/7g29/7g47/dg11/cffd",
  "g17/cfeg10/ddg12/dffdfffffdfeceg65/7ff7g84/ecg59/cfeg20/eg13/7fffdfffffeg55/7fffdd7g26",
  "/dfffffffdffefff6fffff7ffdg15/cf4g10/eg16/dffff7ffffcecfcg38/effff4g34/dg14/dffffeg32/",
  "dg18/eg32/dg37/dg16/dfdfffffff7g14/7g30/dg27/dg32/dg11/57g30/dg48/eg15/7feffffffff77g1",
  "7/6feg10/deg14/7fdffff6ffffef4fffffffff"]

/-- Packed bitset 17 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask17 : Nat := sunMask% [
  "g12/dg18/effffdg18/eg28/dg12/effffdeg11/eg95/eg15/eg18/eeg23/6fff5g17/dg17/cg11/cg109/",
  "6ff6ffeg22/76fff7g19/7ff7g32/6fffef7ffffffffeef6ff67g10/7ffffffff6g10/e7ff7g43/7ffffff",
  "7fffffeffeffeffff6fff66g11/dg12/6ffff7g18/6ffff7g35/dg10/ecffff7g11/5ffffffffefffffeff",
  "ffffffdg29/cfffffdg26/effffeffff7g24/77fff7g22/6g17/7fffffff7g15/eg19/dfffddg12/7ffff7",
  "77ff7g30/dffff5dg17/dd7ffddg30/dfffffeg64/dg229/7g29/7fffff7ff7g35/dg14/7g28/dffffdfff",
  "ffff7fffd77g22/57fff5g17/dg13/7fffdfffffdg13/effffdfff7dfffffffefffdfffff7dfffdg29/dff",
  "ffffdg13/efffcfeffeedfffcg325/7g53/7g29/7g47/dg11/cfffdg18/dg10/ddffff7fffffff5g10/ede",
  "fffcg65/7g84/cg59/dg12/7fffffeg17/7fffdg24/66g35/7fffdd7fffdg10/6g25/eg23/efff6fffffff",
  "eg45/7g25/eeffff4fff7g25/eg24/eg128/77ffffffdffffdfffffff7g11/7ff7g29/ddffff5g18/ddg11",
  "/77g28/77g59/7g20/7ffeffffffff7ffffffff7g10/e7ff5g14/eff5g17/dg14/6g16/"]

/-- Packed bitset 18 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask18 : Nat := sunMask% [
  "g31/eg23/eg41/efffffeg11/eg95/eg35/efffeg19/6fff7g17/7g17/cg121/7fffffeg23/6ff77g19/6f",
  "f6g18/7g13/6fffef7ffffffffeef7fff7g10/7g74/6ffffffffeffefffffffff7g29/7g23/7g46/eeg16/",
  "dffffffffeg14/dg72/7g25/7ff77g22/77g17/7g46/ddg16/77f7g33/dg19/7fffff7ffdg102/dg229/7g",
  "29/7fffff7g53/7g33/dfffffff7fffdf7ff7g20/7ff7g18/7g13/7fffdg19/effffffff7ffffffff6fffd",
  "fffff7ffffdg29/dffffff7g11/dfefffcf6ffefffffcg330/7g29/7g112/dg29/ddg17/dfffffefeg69/7",
  "g83/eg73/7fffffeg47/6g35/7fffdf7g39/dfffffeg22/6g12/cg17/dfffffdg11/cg31/eg59/eg141/dg",
  "52/ddg23/dg136/7ffffffff7ffffffff7ff7ffdg14/7ff7g32/6g16/"]

/-- Packed bitset 19 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask19 : Nat := sunMask% [
  "542d4072e62a51151ffffffff62622545d54f337735544445004005c0f0051151154044f52ff0ff0151f54",
  "0f6f5e04f0d35511513511676e32409650511f1fffffffe6f632fc9f9a73f715f10610404610g12/cf9ed8",
  "c8ff9ff05f1ff44f3f4a0f10c0cf10500654ddfdd951d55151575ffffffff77773f77773d35571f9dfd951",
  "5d595f5751f175f1535551fffffff1f55g13/d1fd515155f1ff7f7fffdf15f1ff1ffffffff77f33ff5f11f",
  "35f13f15f1ff9dfd9ff7f3ff1ff1ff15f51f15ffff1ff1ffddfbfff5f57f1ff33f15f11ff3fb36aa7227b3",
  "73fffffffee66666e7767ffffff6ba6226e27a2eeaeaa7b3f336f6666ee2f2ffa363f6e262fffffffea672",
  "fffffff442eff44f45f57555ffffffffe267f44151f53151f410c1f42061ffc061f51151f40045f40ff3ff",
  "0141f44263f4a05fff045ff72263f666ee664e4c4fdfddg13/6475c4dffddf5775d54464f56f6ef65575d5",
  "ccecdc546fcffcfcdf4466ef4ee4fcc475d4g12/5fff6555ff5g13/44ff45f77f55456f4fccefddffffff7",
  "5ff5d466f45447f4ff47f5ff46f6f4f6f5fc66f4754ff57442c2ffffffffd9dbfffffffe6ff26441d245b1",
  "db5732eaf411c264c0e24511df7d1fd75400f2fffffff450e2g13/7f0c644f6e4644c6c4dfdfdfffffffe6",
  "66664457467777774546444cf64fffffff5557574446c444cf4ff4565fffffffffcedcc4574455f644442f",
  "00408f0077ff7ffffffffeafaaf41f0f7f3f33410f04600f004c0f2855ff75444f44400f0ff01f1fdf9fbf",
  "4a0f14f04f00500f0f452c0040840051351g19/db9d9961f40f622f224c0f02511515404442408f2fff14f",
  "fcc862fca8410f04f0050450fccecfcccccfcddddffffffffeeeefefcddfcffffffcdccfcccccfccfdffcd",
  "dddfdeeeeffcccffffcdcffcfceffcecffcdfddfdffffff44fd104ffc1051f55fffffffe6f6334cf51053f",
  "51141f41060fc10ffffff51f51144f45c46ff5ff8fc9f44f63f4ff451d0f51051f410773f33ffffff733f3",
  "g13/df555f53151155555573f733ffffff513f31511751711ffff11d1fdd9fbf7b37b3d95511d99d996efe",
  "ff48f4855ff5ffffffffeef6f7fcf585dbfd9df9f4cfcef4f74cfea55ff59f6af6e7cffffff8f49ffdf7bf",
  "4af4ddc9f585f9fc95g108/553d1540840c5515fffffffff626264f15f457151743f40e4406044c0f06511",
  "f35404444424f0ff9f51f44ff2g14/084045d3ff15995f1d99dg11/7f35d1ff15f15f15915f1d9fdf95d1f",
  "f15d7df15995f9595fffff15ffdd1fff5b15f1d9f5ff5915f34c2c404c84f0db9ddfffffffee2e62ffffff",
  "5f1d516bef624a0440cc06445f1551ffffffc90f6ff8145f5d177f4a04d0c845405d1551fefe32ffe676fb",
  "373g10/efffeb73aff77f7fb2632fa2632fe2636fbbf33fef676fe2f3ffebebfff26ffff3632ff6732faaf",
  "beg13/1351fffffffeeb6224435005335114574c47337334f3602513f31407440c8bfffffffff44362fca3",
  "c10c075125f3410ffffff4fc400g12/ef2623cfdf885f1511cf8c884f04004f0640g12/4f0f0fff1c1f4f0",
  "62f4f0412efff665f151fcceca8eadc88d9fd9g11/bbccdd88ffdf9bc9cc88c8cc88ccee8cf9dd99c8ccc8",
  "c8cf8g14/bdd99ebefafdcccccf42c14608401551d1fffffffe626f2f415f05395f1632722400420cd0f04",
  "5515ff44f444f04f2ff0141f452f2f4e4454ffffff500400442c204484005d151fffffffe626f2ffffff77",
  "15f1470640440400cc8e88ffffff662662c40f0ffc9cff44062f4ff450c4f50854444454ff0b40ff0f73g1",
  "1/6ff23g10/bb41ff81f0ff01ffffff51ff5f40ff4151ff1ff0ff1f57ffff4aff11f2ff1172ff23552c8f5",
  "6c4c4g13/626aad415a2df35915104805444c4dc0f8f5155915004c150ff8ff1f59fffffffde04d0d04f80",
  "508480d56f0257ff44711f1ffffffff72f22551f00db9f99dbcf8fdb8f8a5d2f00711f91730f40510f4ff5",
  "1f1f5f0f2f5f1f10d9cf88518f01ffffff4084f05115ffffffffe726f26f37f25f15f94554f54006f8ee8e",
  "f8ffffff4004ff42fffff014ff4416fffe04f0c0f5f05024f0"]

/-- Packed bitset 20 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask20 : Nat := sunMask% [
  "542c0072a62251151ffffffff626225455447337335544445004005c0f0051151150044f50ff0ff0141f54",
  "0f2f5a04f0d15511511511662e3240861051171fffffffe6f632fc9f9853f711f10610400610g12/cf8ed8",
  "c8ff9ff01f1ff40f3f4a0f10c04f10500610ddfdd951d55151555ffffffff77773777773535551d9dfd951",
  "55515d5751f155f1515551fffffff1f55g13/d1f5515155f1f77f3fffdf11f1ff1ffffffff77f33ff5f11f",
  "35f11f15f1ff9df99ff7f3ff1ff1ff15f51f15ffff1ff1ffddfbfff5f55f1ff11f15f117f3f336aa6227b3",
  "73fffffffee66666e7766ffffff6b26226a2622eeaeaa7b37336e66666a2f2ffa363f6e262fffffffea672",
  "fffffff442cff44f45f55555fffffffe6263f44151f53151f41041f40041ffc061f51151f40045f40ff1ff",
  "0141f44063f4a04fff045ff72263f666ee644e4c4ddfddg13/4475c4dffddd5575d54464f46e66f65575d5",
  "cceccc446fcffcfcdf4466ef4e64d4c465c4g12/4fef45557f5g13/447f45f77f55456f4fccefcdffffff5",
  "57f55446f45446f4ff47f5ff46f6f4e6f5fc46f4554ff45442c2fffffffd99dbfffffffe6fe26441d24531",
  "d35632e2f400c244c0e24511df551fd75400f2fffffff440e2g13/5f0c244f6e4444c644dddfdfffffffe6",
  "666644574477777745464444f64fffffff555755444644444f4ff4565ffffffffecedcc4474454f644442f",
  "00408f00777f7fffffffeeafaaf41f0f7f3f33410f00400f004c0f0055ff55444f44400f0ff01f1fdd9fbf",
  "4a0f10f04f00500f0f442c0040840051151g19/db9d9941f40f622f224c0f00511511400440400f0fff14f",
  "f44062f4a0410f04f0050040fccecfcccccfcddddffffffffeeeefefcddfcffffffcdccfcccccfccfcffcd",
  "dddfdeeeeffcccffffcdcffcfceffcecffcddddfdffffff44fc104ff41051f51fffffffe6f63244f51053f",
  "51141f41040f410ffffff51f51144f45444ff5ff8fc9f44f63f4ff410c0f51050f410773f33ffffff73373",
  "g13/5f555f53151155555573f733ffffff511f11511551511ffff1151fdd9fbf7b3733d15511d99d996efe",
  "ff48f4855ff5ffffffffeef6f7fcf585dbfd9df9f48f48f4f54cf6855ff59f6af6e74ffffff8f49ffdf7bf",
  "4af495c8f585f8f485g108/553d154084045115ffffffffe626264f15f453151541f4044004044c0f04511",
  "f15400444400f0ff1f51f44ff2g14/004045d3df15995f1d99dg11/7f35d1ff15b15f15915f1d9fdf95d1f",
  "f15915f15915f1591fffff15ff5d1fff5b15f1d9f5ff5915f14c2c404884f0d99ddfffffffee2662ffffff",
  "5b15516b2f624804404c06405f1551ffffff480f4ff8145f5d177f4a0450c84540591551fefe32fee676fb",
  "373ffffffffef6fffe3732ff77f7fb2632fa2632fe2632fb3f33fef676fa2f3ffabebffe26ffff2632ff67",
  "32faaebag13/1351fffffffe636224435005335114574447337334f3600513f11403440c8bfffffffff443",
  "62f4a3410c075005f3400ffffff4f8400g12/ef2622cf9d885f1511cf8c884f04004f0600g12/4f0f0fff1",
  "41f4f062f4f0410eff7665f151fccec88c8cc88d9dd9g11/bbccdd88dbdf99c9cc88c8cc88ccce88d9dd99",
  "c8ccc8c8cf8g13/dbdd99eaefaadcccccf42c0040840051151fffffffe626f2f415f05315f163262240040",
  "04c0f005115ff44f444f00f0ff0141f440f2f4e4454ffffff500400442c0044840055151fffffffe626f2f",
  "fffff5715f1450400440400cc8e88ffffff662662440f0ffc9cff44062f4ef410c4f50054444444ff0140f",
  "f0f73g10/e6ff23fffffffbffbb41ff01f0ff01ffffff51ff1f40ff4151ff1ff0ff1f55ffff4aff11f0ff0",
  "172ff23542c8f54c4c4g13/626a25415805f15915104805444c45c0f8f5115915004c050ff8ff1f59fffff",
  "ff5a0490d04f80500480552f0055ff44511f1ffffffff72f22551f00db9f99d98f8fd98f885d0f00511f11",
  "510f40510f0ff11f1f5f0f2f5b0f10d9cf88510f00ffffff4084f05115ffffffffe626f26f37f25f15f145",
  "44f44004f0cc8ef8ffffff4004ff40fffff014ff4406fffa04f0c0f5f05004f0"]

/-- Packed bitset 21 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask21 : Nat := sunMask% [
  "g116/defeg13/efefefcfffef7fffdfffefdg20/dffcg13/44g16/67ffeffffffffddg15/7ff7g18/dff7f",
  "7fff5ffdg43/57ff5ffffffffdg16/7ff7ffffffff7ff77fffffffddfffff7f7g41/77fddg13/eeg13/efe",
  "6ffeffeg12/7g21/efeg13/efeeg11/7fffffffffeg47/cg11/dg23/6g11/6g18/ddg20/cffcffffddffff",
  "ffffcfef5g13/cfcdcg13/cfeeg10/df4g115/effeg26/cffecg13/dffeffdfffdfffffffdfffdg14/efeg",
  "15/dffdffff77g25/dfffff7ff77fffffdg13/dffdg35/55f5ffdff6eff6ffffdg20/4ff4g12/4fe6f67fd",
  "fffdfdfffdg32/7f55g10/77fffdg29/dfdffffffff7f77ff7fdffffffffdfdg15/dg14/ddfffffffeeeg2",
  "7/cfffcfffffffffdfdfceffdffffffffdffdfeeeg17/eg11/dfffffffff7ff77g19/7ff7ffffffdf7ff55",
  "fffff5ffff55g16/dg29/57g10/77g28/7ff7ff7dfffdf5fffff7fffffffdfffdg35/dg15/eg21/dffedg2",
  "8/dg20/dg14/eg124/dg25/dfffdf7fffdfffd7ff5g13/dfdfdg13/dg21/7g109/efe6eg21/e6eg10/5fff",
  "fffefefe4ffdff5dfffffdg34/7efdffddffff77g35/7fffff7ffffffff7f7g27/7g11/7ff7g34/effcffc",
  "g15/7f7fff7f5ffffffffcfecg14/4fe6fffffffff7f5fff7g112/eeeeffffeeeg19/effccfffffffffcfc",
  "fccecdffffffffddddg43/6eg34/7g11/c4ffffd7f5ffffffffcg17/57f7g14/55fdff7ff77g19/7g11/7f",
  "df5ffffffff7f77g31/ddg16/55ff5f6ff6fffffcg14/6ffeg20/eff65fffffffdffdffeffcdg28/55f7ff",
  "e7f7feffffecdg14/7feg11/dddfffdf5fdeeddffffdffdfdfdfcedfdg31/cffddg28/7g21/dg10/ddg40/",
  "5g112/"]

/-- Packed bitset 22 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask22 : Nat := sunMask% [
  "g119/eg13/efffefcfffff7fffffffffdg23/eg13/64g16/67ffeg25/7g21/dg11/dg43/77g52/dg53/dg1",
  "4/eeg16/6fffffeg12/7g40/eg11/7g57/dg11/dg35/7g48/ddg10/eg17/edeg27/df6g115/effeg26/dff",
  "eeg13/dffeffdfffdfffffffdg18/efeg23/77g31/7ff77fffffdg16/dg35/55f7fffff7g29/5ffdg12/df",
  "ffffffdfffdg52/77g33/dg10/7f7fff7fdffffffffdg32/ddfffffffffeg31/efffffffffdfdfdeg11/df",
  "fdfffeg17/eg11/dfffffffff7ff77g29/df7ff57fffff7ffff5g17/dg29/57g43/7ff7ffffdf5g53/dg37",
  "/dffedg28/dg35/eg150/dfffdfffffffffdg17/dg176/7g11/dg11/5g47/7ffdffdffffff7g35/7fffff7",
  "g10/7g27/7g11/7ff7g40/dg15/7f7fff7f5g11/dg33/7g112/efefffffefeg22/dcfffffffffcfcfefeg1",
  "0/ddddg43/eg47/e5fffff7f5ffffffffeg18/7f7g14/75g44/7ffffffff7f7g50/d5fffffffefffffeg14",
  "/6ffeg20/effeffffffffdffdffeffcg29/55f7ffeff7feg23/eg11/ddffffdf5fdeedfffffdffffdfffcg",
  "101/ddg40/5g112/"]

/-- Packed bitset 23 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask23 : Nat := sunMask% [
  "g137/eg56/6g17/7ffeg25/7g24/7fffff5g46/77g28/7g11/7fff7fffffffdffffff7g44/7ffdg31/efff",
  "ffeg50/efeeg81/dg54/ddg20/dffcffffddffffffffdfef7g33/eeg10/df6g118/eg29/eeg13/dffeffdg",
  "30/efeg56/7fff7g59/7f7g14/dg20/dffdg20/dg61/dg29/dg10/7ff7ff7fdg52/eg27/dg17/ceg11/dg2",
  "4/eg173/dfffffff7fffffffdg77/dffeg190/dg29/dfffffffffdg218/dg50/dg60/7g29/7g11/7ff7g40",
  "/dg15/7fffff7fdg39/7fffff7g114/eeg29/eefffffffffcfefceecfffffffffdddg92/c7ffffd7g28/77",
  "g16/57g42/dg10/7g53/5fffffffefffffdg38/effe7fffffffdffdg36/7f7g13/ddg14/7g13/ddffffdff",
  "fdffdfffffdffdfdg39/dg107/dg112/"]

/-- Packed bitset 24 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask24 : Nat := sunMask% [
  "g133/efefefffffef7fffffffeg39/76g16/e7ffeg25/7g30/5g46/57g139/efffffeg50/efeeg21/eg59/",
  "dg23/eg11/eg18/dg21/dffeffffddg44/efeeg12/6g118/eg26/dffeeg19/dg30/efeg56/7fff7g22/dg3",
  "6/7f7ffffffeg28/dffeg20/dg42/7g18/dg29/dg18/dg51/eeg27/dg13/dg41/eg45/7g11/7ffd7g59/7g",
  "51/dg93/dffeg400/eg23/eeeg10/dffffffeg55/dg45/7g14/7g29/7g11/7ff7g34/effdffeg21/7fdg39",
  "/7fffff7g114/eeg29/eefffffffffcfeg14/dddg45/eg52/dg29/77g16/57g106/55fffffffeg20/6ffeg",
  "32/dffdg36/7f7g13/dg15/7g13/ddffffdg12/dg44/dg65/ddg40/dg112/"]

/-- Packed bitset 25 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask25 : Nat := sunMask% [
  "g133/efefffcfffff7fffffffeg39/66g16/67g28/7ff7g27/5g46/57ff7g119/eg13/eff7ffeffeg50/ef",
  "feg105/7g11/7g49/dg29/deg27/df6g115/effeg26/dg23/dg11/dg18/efeg15/dg40/7ff77g22/dg35/d",
  "7f5ffdffeeffeg25/4ff4g20/dg56/7g53/dffffffffdg32/dfffffffffeeg31/efffffffffdg16/dg24/e",
  "g11/dfffffffff7ff7g32/7ff57g28/dg30/7g40/7ff7fffffffdg93/dffeg29/dg35/eg154/dg27/dg176",
  "/7g11/5g62/dffdfffff7g36/7g16/7g27/7g11/7ff7g62/7g10/dg17/7g18/7g112/efefffffefeg23/ef",
  "ffffffffcfeg14/ddg45/6g53/dff5ffffffffcg17/7ff7g14/5ffffffff7g98/d5ff7feffeg20/6g35/df",
  "fdg35/d7f7ffe7f7g38/dffffdg12/dffffffffdg68/7g32/ddg40/dg112/"]

/-- Packed bitset 26 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask26 : Nat := sunMask% [
  "g119/bg13/6f7fefffffag49/76g11/effefe7ffeffffdg20/77ffff7f7g15/d7fdfff57dg22/5dg20/15g",
  "113/7fffffffbbg15/7efffffeg29/bbg19/e66efffffffff6g41/dg17/eg11/dg17/dfffffeg11/eg18/d",
  "dg20/dfdeg14/cf6f7g27/ddffcf6eg12/7g118/ag29/aeg13/9ffaefdg51/eff7eceg22/eeg50/7g20/6f",
  "7ffffff7ffaffffdg14/effeefd5fag20/dg24/7g17/7ff7ffffffff7ecefffd9g47/dfffff9g15/7dfffc",
  "eeefffffffff6ff6f7fffffffeg45/ceffeg32/ceg130/7fbg46/7fffffffffdg56/dg18/7fdffeg20/dg2",
  "9/dg140/9g14/777f7fff7g15/d7fd7ffffdffdffbg16/7dff7g24/7ffbg21/7f7ff7ffbg13/9fffffd5ff",
  "7fdfdg39/95ffffffffbfffdg18/e6g19/bf7dffdf7d7fffffbg37/dffffffffbg45/7ff7ff7ff7ffffbg1",
  "7/bfff7g11/7ffffbg31/7aff575ag14/b77bfff77dg26/df7g10/7fffff7g115/bfffffbbg22/aag13/8e",
  "ecaffffdfffdd9g38/cdffeg118/bg39/7g34/dg18/5g28/7g23/efff3fffffffdg39/7f6ffffffffbffff",
  "ddg14/777bg20/dffdfff5fdffdfdbbg15/79g20/9g29/77ff7fdfffbg20/7ff7ffdf9g38/dfffbg108/"]

/-- Packed bitset 27 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask27 : Nat := sunMask% [
  "g119/bg17/eg56/6g17/7ffeg25/7g77/77g121/bbg16/efffffeg29/bbg19/effeg51/dg17/eg11/dg17/",
  "dfffffeg11/eg18/ddg20/dffeg14/cfef7g31/cfeeg12/7g118/eg29/eeg13/9ffeffdg55/edeg95/7f7f",
  "ffffffffeffffdg14/effeeffffeg20/dg24/7g17/7ff7fffffffffecefffdbg47/dfffffbg15/7ffffcee",
  "eg12/6fffffffffeg45/ceg35/ceg189/dg75/7fdffeg50/dg140/dg38/dffdfffffdg23/dg80/ddffffff",
  "dg39/ddg31/eeg19/bffdg12/bg37/dg60/7g29/7g11/7g37/bffdffbg14/b7fbfff7fdg26/dg12/7fffff",
  "7g115/bfffffbg23/aag13/8eecbffffffffdd9g38/cdffeg118/bg39/7g34/dg18/5g52/efff7fffffffd",
  "g39/7f6ffffffffbffffddg14/7g23/dffdfff5fdffdfdbbg16/bg20/9g107/dfffbg108/"]

/-- Packed bitset 28 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask28 : Nat := sunMask% [
  "g119/bg17/eg56/6g11/effeff7ffeg25/7fffff7g71/77g145/eg50/eefefffffffffeg148/dffeg14/cg",
  "35/cffeg161/eeg13/9ffeffdg51/efffefeg95/7f7ffffff7ffeg19/effeeff7g22/dg24/7g17/7ff7g15",
  "/dbg53/bg20/ceeg10/6ffff7fffffffeg45/cg36/ceg267/dg53/dg179/dg11/dg81/bg13/dfffffddfff",
  "fffdg39/ddg12/dg18/eg20/bg53/dg60/7g29/7g11/7g37/aff77fag14/bffbfff7g41/7fffff7g337/bg",
  "74/dg18/5g52/efff3fffffffdg39/7f6g168/7g46/dg112/"]

/-- Packed bitset 29 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask29 : Nat := sunMask% [
  "g137/efffffeg50/eg14/eff7ffeg26/7ffff7f7g15/dffdfff57g23/ddg20/55g145/eg50/e6fefffffff",
  "ff6g126/dg21/dfdeg14/cg35/ef6eg131/eg29/eeg13/dffeefdg51/eg136/effdg23/dg24/7g17/7g18/",
  "dg88/6ffff7fffffffeg45/cg36/eeg179/7g87/dffeg214/7g15/dffdfffffdg22/7dff7g49/7g27/d5g4",
  "6/d5g12/dg18/eg22/7dffdf7dg44/dg60/7g29/7g11/7g36/7eg22/7ffff77dg39/7fffff7g431/5g245/",
  "7g29/7g159/"]

/-- Packed bitset 30 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask30 : Nat := sunMask% [
  "g133/efffefffffeg49/76g14/efe7ffeg25/7g26/dfff5g25/dg20/55g139/efffffeg50/eeeeffffffff",
  "feg126/dg21/dffeg16/ef7g31/efeeg12/7g118/eg29/eeg16/eefdg51/eg101/7f7g35/dg23/dg24/7g1",
  "7/7g12/efefffdg70/7ffffeeeg10/6ff7fffffffffeg49/eg32/eeg265/7fdffeg210/7g22/d7ffffdg23",
  "/dg80/ddffffffdg39/ddg31/e7g22/dffdffd7g43/dg60/7g29/7g11/7g37/eg27/7fdg39/7fffff7g145",
  "/eeg15/eceffffffffdddg38/cdffeg212/5g28/7g27/7fffffffdg39/7f6g13/dg15/7g26/dfff5fdffdf",
  "dg18/dg20/dg60/7ff7ffdg40/dg112/"]

/-- Packed bitset 31 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask31 : Nat := sunMask% [
  "feffeefffffffff5dffffffff666f6f7fff6ffffffff74cefff4dffffffff777f7fffffffeffefff75dff6",
  "6feffff7f7ff7ff7fffffff7fffefff7f7g13/efefefffffeffffffff76g27/eg11/76fffff7ffffffff6f",
  "ffff7fffffffdfffffdffdffffffff7f7g18/dffffddffff7fff7f7g17/ddg144/7fff7g10/67feffffeg1",
  "0/6eeg14/7ff7ffffffff7fffff7ffffe66efffffffff6g126/dfffffddg14/5fdeg16/4f7fffffff7f7f7",
  "fffffffeffeffffddff6f6eg12/7g50/7g16/7g18/7fffff6fffff7fffff6ff7f7fff7f6ffeffffffffdg1",
  "1/7fff7f5ffe6g10/efffffe6g53/6fffffffdf7f7g14/77f7g15/7dg14/777f7g32/7ff7f5fff7feefeff",
  "dg23/dg23/dg24/7g17/7g16/dfdg35/5fffffff6g26/7dg16/6ff7f4fffffeeefffdfdg21/dfdg10/ddff",
  "fffcg29/dffffeeffffdg26/7fff5fffffffff6f6f7fdf5f6fffffffff4defffcdefffffffff7f7fffffff",
  "efffffffdfffffeg13/7f5fff7f7g42/75dffff7f7fffffff77ff7g14/7fdfffffffff77f7g41/7fdffe7g",
  "10/cffffffffdg38/dffffffffdfff7g115/df7fff5g11/7f7f7fff7f7fffffffff7dfffffd7ffdfdff77f",
  "f7g15/7dg20/5dff7g13/dfdg11/7f7fffff7ffffffff55fffffdfffd5ff7ff7g40/d5ff7feeefffff5f7f",
  "ffdfffffffffeeef7g16/effff5dffdd7f7g14/efeg15/dfdffffffffddff7g11/7g32/7ffffffff7ff7ff",
  "7fffff7ffffffff6g11/6fffff7ff7ff6fffffeg19/dg10/ef6g14/7ddffffff7ff7fd7g13/eg18/7fd7ff",
  "7ff6ff7ff6g110/efeg11/dg17/efffffffffdfdfffffcffdffdg14/effeg15/dg10/ccg112/6ffeffff7f",
  "fffffdffffffff6f6g16/5efffffeeffddfdg17/effffffff67eefffffdffffffff45g112/7fffffff5g15",
  "/777g16/55dffffddffd5fdg22/7dg11/d7fffffffddg14/7f5g11/77ff7f7fff6ffffffffdg10/d7ff7ff",
  "7ff7ffffffff6feg15/5g11/cff7g108/"]

/-- Packed bitset 32 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask32 : Nat := sunMask% [
  "g15/dg11/7f7g15/5fffff7g49/7g15/7g17/efefffffefffffffffeg39/76g14/eg19/dg38/dffff7g173",
  "/7g11/7ffffffeg10/6feg37/ee6efffffffffeg126/dfffffdg15/5ffeg16/6f7g19/eg11/6f6eg12/7g9",
  "2/6g11/6ffff7fff7ffffeffffffffdg17/dffeeg16/eeg53/efffffffff7f7g89/7f5fff7g31/dg23/dg4",
  "2/7g54/7g52/6ff7fffffffffeg27/dg19/eg34/eeg179/7f7g83/7fdffeg68/dg121/7fff5g13/7f7g15/",
  "7ffffffd7ffffdg44/5fff7g13/dfdg39/ddg46/ddg12/5g17/ef7g21/7dffdfff7g43/dfff7g11/7g41/7",
  "ff7ff7g26/7g11/7g36/eg28/7fdg39/7fffff7g115/eg29/eg17/cg50/dcg115/eg11/dg35/eg32/67g16",
  "/45g120/5g16/77g17/5ffffffdffd5fdg44/ddg14/7g14/7ff7fffffeg20/7ff7g14/6g32/7g108/"]

/-- Packed bitset 33 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask33 : Nat := sunMask% [
  "fffffefffffffffdg13/efffffeg101/efffffeg49/7eg14/eg58/dg28/ddg148/7g18/eg45/7ffffe66ef",
  "ffffffff6g126/dg21/5fdeg28/7g21/6f6g81/7g18/7fffff6g11/6ffff7ffffffffeffffffffdg17/dff",
  "eeg16/eeg53/eg139/dg23/dg24/7g17/7g18/dg93/6fffffffeg351/dffeg20/dg47/dg121/7fff5g13/7",
  "g24/dfffdfdff77g18/7dg20/5dg16/dfdg11/7g27/d5fffff7g40/d5g12/5fffffdg35/7fffdf7g45/dg6",
  "0/7g29/7g11/7g25/dg39/7fdg39/7fffff7g336/7g45/ddfdg26/77g16/ddg245/7ffff7g24/7g159/"]

/-- Packed bitset 34 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask34 : Nat := sunMask% [
  "g137/efffffeg50/efffff7ffffffffeg13/dg19/7g24/dffffffff7f7g17/dg149/7g10/effeffffeg45/",
  "7ffffee6efffffffff6g126/dg21/5ffeg50/6f6g100/7fffff7g22/7g11/dg17/5fffeg16/eeg53/eg139",
  "/dg23/dg42/7g16/dg95/cg35/dg91/7g17/7g29/7g23/eg112/7g46/dffeg68/dg119/df7fff5g13/7g24",
  "/dfffdffff77g18/7dg20/ddg16/dg41/d5fffff7g41/7g12/5fffffdg39/dg47/dg60/7g29/7fffff7fff",
  "ff7g65/7g35/7fffff7fffff7g145/eg20/dg47/ddg112/7fffffff7g45/ddg28/67eg15/c5g112/7fffff",
  "ff5g46/5g24/7dg21/dg29/7ffff7fffeg19/d7g47/dg111/"]

/-- Packed bitset 35 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask35 : Nat := sunMask% [
  "fffffeg23/efffffeg15/eg21/eg11/eg23/7fffeg21/efefffffefffffffff7g39/76fffff7ffffffffeg",
  "33/7g24/dffff7fff7f7g167/7g10/effeffffeg10/7g39/ee6g10/eg126/dg21/5ffeg16/6fffffffff7f",
  "7fffffffffeffeffffffff6f6g81/7g24/7g22/6ffeffffffffdg17/5fffeg16/eeg157/dfffffeffeg26/",
  "dg23/dg42/7g54/7g57/efffffefeg27/dg19/eg35/eg35/5g19/efffffffff5fffffefefffffffff7g23/",
  "eg159/dffeg59/dffffffffdg121/7fff5g13/7g17/7ffffffdg50/dg17/dg41/d5fffff7g40/d5g12/5ff",
  "fffdg10/eeg27/ddg17/efeg15/dfdffffffffddg59/7g17/7g11/7fffff7fffff7g65/7g35/7fffff7ffe",
  "ff7ffeg124/dg17/eg17/cffdg20/eg15/dg10/dcg112/6ffeg11/dg35/effdg20/effffffff67fffffffd",
  "ffffffffc5g112/7fffffff5g35/5g48/dfffffffffdg16/5g17/7fffeg19/d7fffff7g13/eg15/7g123/"]

/-- Packed bitset 36 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask36 : Nat := sunMask% [
  "7fff6effffff555d5ffffffff66e7655ff56ffff7ff5fcfeffffff5fff77555d57ffffff56g11/66f6ffe4",
  "ef6df5d57557ff7ffffffcffff6ff7g10/6fef6fffffe77fff7f5fefeg18/effefeg13/76ffffe7ff6cfff",
  "f6f6eff6ffffffdffdff5dffdffffffff7ff7fffffffd7fd7ffdg10/5fff7ff5fdg32/dfff5f55g120/eff",
  "e7g13/ee777fff67fffffffffefeg17/77fee6efeffeffffffffeee6fffffffffef6g115/66eeeeefecf6f",
  "ffddg13/65ffcfdfffdg13/7f7ff755ffd7ecedde546fcfffffffe6eeefffeeffdf7df7g17/77fff5g14/5",
  "ff4fffffffeg17/77ff7f66ef4ff47fcffffffff77fffff7fffef6fff74fff7f6ff6ffffffffddg15/45ff",
  "765fdff7f7g10/5dff7f77fff7f5ff7g13/efef6g13/7fdff77fff7ffffff7dfdfdffffffff77f77ffffff",
  "77ff77ddg16/555f5775dfdf55dfdg17/dfdfff5755ffff66ef6fffffff77g17/5ff4f7fff7fe5g10/5d7f",
  "7f55ff7g26/eefdfffff5f54efff6fee6ecfceffddffdg21/dfdg13/5dffdff77ff764cece54cfefffffff",
  "eeee6fffcf56ff4f47ffffffeeeeffcffffeddddg15/dg10/cdfdfeffffffdfffffddddffeeffffdfcg12/",
  "efffecffedffdffffffff77ff7feffcf65dfd5fffffffe7fef74dfff6d7fd57c5fcfeg12/7fff7765fc5e5",
  "7ffdfffffffeffffffffe57dffdf6d5fff6f7ff7g25/dfff7f57ddffd5fdg14/777f777fff7f755g17/7ff",
  "7dfddffdddfff7fffffdg18/efff7fdffc7dfffdffdg16/5fffdffeffefdg18/effdfdfffeffdg121/dffd",
  "57g10/77f775ffff757fd57d7fdffffffffddffdffffffff5fd5f577g28/5fff7g108/6eee7g20/eeef6ff",
  "ffff5fdd57fffffeffffffdd5f777f5ff7ffffffdd4feg14/ecedfffffff5d5ff7ffff7ffffff7g29/7g14",
  "/7f77ffff77ffff7fff7g11/7fffff7ff7ff7ff7g30/eefef6cdffceg20/7f575f7f7fe4fc6eg12/ef7e6f",
  "fefe57cf7d565f7ff6g108/eeeeefefdcfeddfddg13/efffeeffffffcdfcg16/dddfffffffdccfcg15/dff",
  "fefefefdccffef7ff7ffffcfff5fdfffffffff6feg15/7g11/dff5ff5fdfff4fccff5ffeffffffff7ff6ff",
  "fff5ffffffff5ffffe6ef6fefeffffd5f5fffffffe66g15/c7g10/ddffdfffffffe6ef6fffcfefffffffe6",
  "7fffffff5ffffffff44g112/7ffffdfddg15/77fffffffffdfffdfd5fdffffffffdd5fdfffffff75ddg22/",
  "5fd7ff5fd755dfffffffffdffff6f55g10/77f7777ff66dg17/dd7ff7755ff777cf6eddcfeg15/5f76ffef",
  "eefdfff7g108/"]

/-- Packed bitset 37 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask37 : Nat := sunMask% [
  "ffff7g20/7fe7ef7ff7effff7ffffdg12/7g26/76g12/ddfff7ff7g25/efefffffffff7fffffffeg23/eg1",
  "5/76g16/6g29/7ff7ffffffff7ff7g17/7g41/dff5g123/eg16/7fffffeg212/dffffffffdg26/dfddeg27",
  "/df7g37/5ff4g32/eefcg15/7g11/6ffff4fff7feff6g26/5ff7ffffff7g13/dff7ffffffffdg18/ef6g15",
  "/dff7ffff7g32/7ff77g19/dffdffdg32/d7f5fffffeef6g26/5ff4g20/dfffffdg38/dff6ffffffff7g50",
  "/dffdffffffffdffdg29/dfffffffffeeg83/eg21/7ff7g20/7g11/7fd57g57/df7f5fff7g34/7ff7fdfff",
  "ffdg53/dg39/dffeg29/dg35/effdg151/dg27/dg35/dg113/eeeg23/efeg10/77g14/7f7g45/7ff7ffff7",
  "g36/7g14/7f7g27/7g11/7ff7g33/efffdg24/7g10/cfeg17/eg16/7g112/eeefffffefeg23/efffffffff",
  "eg16/dg46/7ff7g50/dff5ffffffffcg17/7ff7g14/5fffffeff6g20/eg41/eefeg14/e7g16/c5g112/7g2",
  "3/7g14/dffffdg12/dffffffffdg30/7ffffdg32/7g32/ddg40/dg112/"]

/-- Packed bitset 38 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask38 : Nat := sunMask% [
  "g25/7fff7f7g13/dg15/ddddg20/77g17/7ff7g11/eg13/efefefffffefffffffffeg39/76g14/efffff7g",
  "25/7g35/dfdg186/eg10/efeg37/eeeefffffffffeg126/dg21/5ffeg50/7feeg12/7g37/5g54/7g11/6ff",
  "ffffff7feffeg26/dfffeg19/dg48/dg64/dffdg36/7fdfffffeeg28/dffeg20/dfffffdg48/eefeg92/6f",
  "f7fffffffeeeg27/dg13/dg41/eg45/7fff7g15/dg55/7fdfff7g45/dg91/7fdffeg68/dg215/dg113/eee",
  "g21/efef6g17/efffffffddff7ffdg40/ddff7g56/7ff7g26/7g11/7g36/eg28/7fdg28/eg10/7fffff7g1",
  "13/eeeffffefeg22/eefffffffffcg16/dddg38/cdffef7g83/7g17/dfffff6ffeg20/6g59/67g16/c5g11",
  "2/7fffffffdg15/7g19/dfffffffffd5fdg44/ddg59/7ff7ffdg40/dfff7g108/"]

/-- Packed bitset 39 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask39 : Nat := sunMask% [
  "ffffeefffffff77g10/67ff6f7fff6fffffffffefeg13/77ff7fffffff6g11/66ffffffff7ff7ff7ff7ff7",
  "g11/6ff7g10/efefefffffefffffffffefeg37/76fffff7ff7fffff6fffff7g16/dffffffff7g35/7g180/",
  "eff7ffffeg10/efeg17/7g19/eeeg10/eg126/cg21/5ffeg26/7g11/6ffeffffffff6feg51/5g29/7g24/7",
  "fffff7fffff6ffffffff7f6ffeffffffffddg16/5fff6g25/7fff7g38/dff7g11/7g13/77ff7g31/77ff7f",
  "ffffff7g27/7fdfffffeg11/7g17/dg23/d7ffff7g41/ceg58/dffffff7ff7fffffff7g24/6ff7ffffffff",
  "eefffffffeg19/dg55/eg21/7fffffffff6fffdfffffffff7fef7g15/cfeg17/7fffffff7g20/d7fffff7f",
  "ffff7f7g43/dg15/7fff7g29/7g41/7fdffe7g58/dffffffffdg125/57g10/7fff7fffff7g19/dg47/dfff",
  "7g109/eeeg21/eeef7g29/7g14/efeg30/7g11/7g44/7ff7g14/7g11/7fffff7ff7ff7g36/efeg26/7ff7g",
  "35/7ff7ff6ff7ff6g110/efeg11/dg17/eg57/dfffffeffffdcffff7fffffffefff7g11/6feg33/7g11/7f",
  "feffffffff7g23/6ffefffffffffdfdffffffff67g28/dg20/effffffff67fffffffdffffffffc5g112/7f",
  "ffffffdg15/77g18/dg46/dfd7fffffffddg14/6f77g16/7fff6g19/dfff7ff7ff7g10/eg15/7g10/dfff7",
  "g108/"]

/-- Packed bitset 40 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask40 : Nat := sunMask% [
  "7g11/777g10/6fff67ffff6g36/76g11/66ffffe6ef6ff7ff77f7ff7ffffffeg18/6feg38/effeg15/76ff",
  "fff7fffeg23/5g12/7g28/dg41/dfffdf5g125/7g14/ef77fffe7g30/7g149/66eeeeefeefeg19/5ffeg19",
  "/7g11/ecedde54efdffffffff7eeffffeg26/77g18/5g34/efeffff4g11/77g15/7efff7f6ffeffffffffd",
  "dg15/55fff7g18/ddg11/dg16/eg17/7fdff77g11/dfdfdg49/7ddfffd5dfdg24/7fdffff6eg10/77g17/d",
  "g22/5f7g43/df5cffff7g11/ddg40/5dg10/7ddfff55g18/dff7ffdg11/eeg70/eg12/efffffffeg12/77g",
  "10/7ffddfffffffe7fef76g41/77ffdfffffffeffffffffef7fffdf7fffff6g30/dg35/7fffff75dg23/dd",
  "ffffffff7g24/efff7fdffe7g36/dg18/effffffffeffdg124/ddg40/ddg11/dffdfdg30/dg112/eeeeg21",
  "/efef6g26/7ff7g14/6g16/eeeffffffff7f7g59/7g29/7fffff7fffff7g34/efefeg26/7ff7fffffffefe",
  "feg15/efffeffffff7ff77f7ff6g108/efeeffeffefffdg16/eg61/dfffffeg10/7g11/5g53/cffdff5g11",
  "/7g17/dfffffeffefffffffffdfdfffffffeeg40/eeefefffcfffffffffee7g16/c4g112/7g23/7g40/7dg",
  "24/7ff7ff7ff77dg17/57g15/77g34/7fffffddg18/7g10/dg112/"]

/-- Packed bitset 41 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask41 : Nat := sunMask% [
  "g108/6764fe6666f6fff9fb222ff228a0f2b9a8faffffff3131f3ff64f6b133f33020f22020f2ffecfefff",
  "ffff122f22426f22ff8f23db1f34fff4e44fff69bf9df03f14600f57689f9eeffffff19f1dffff146fff3f",
  "750f146ffffff91f957ffffff44f7f6ffffff0ff9460ff1f644664e4201f251f917402112c888fac14422f",
  "fffffd9999bffe44e7557f7502003602f02500882ffffffccaafa400f424f18025b119357755f1220f2137",
  "1131260fa576676133022fffffffb3113ff2f469bbbfbdeecce766f46123803ffffff1f22f25766f61f282",
  "afa30f6g12/1751170400160480330541b2g18/1513f33e2632adf89a141f12ffffff040ff20502f20f181",
  "20c00f244644f0014ffffffff00040ff0843f810f2fffffff11155fff240f1517ff50140f20050f104c0ff",
  "fffff0086fff4074fff1d1f09048fffffff6f4ef77d5df7766ff7644cf7654cf7fffffffdddffffecfff5f",
  "ff7feeff76f6ef7f44cf7ffffff755ff7ffffff6fccf76efdf764644f0000f619531f0f080710803781003",
  "6ffffff13311fff20061113ff100406a00026171917ffffff1113f7f002f6ffffff6c108744644ef6f4f6d",
  "fdddf464446555577676666ffffff555557ffecceffffff544446664446d5dd57g12/c4f646ff4c46fd55d",
  "744ff4e315ffb337f3b000f0afd9fbbfd0f2affffff111f1bff7f1b151ffb100f4e644f4g19/223f6a0f0f",
  "0f080f8a4566fe898afa1157f33113fb100ff20102f2ffffff11f3f3ff22f21153f31002f26202f2100afa",
  "fffffff113f3004ff20f0af60802f2c4646f4820f651f937402f364030f649206fffffff51bf37ff2026ff",
  "ffff5f2027623626f12826fffffff226f6d022664f282ef8f0a666654f2280f633f11722040f2208f62b10",
  "f6ffffff3f1197ff200e3313f7326006fffffffeccceffffffab8efee646462f4a063b1197c464ceff4ff7",
  "ffffff0001128888ba8d88aaffffff115113ffa012ffffff766666a000023119f3ffffff0202f3600242ff",
  "080a2a22a2ffffff5d57ffffffff5d77576c46f74d4667ffffff5d575fff6647ffffffdc46476f66675e4e",
  "47ffffff4e46ffcccecf4f4ecffc46c7ff646f8f4fffffffff0f408f0f403g13/1f511fff600f3f73ff5f4",
  "00f2f400f1fc80fffffff0ff2ff8fc2ff0f480f2f66afffffdf2002ff9f53f359131300f2320116f2fffff",
  "f113313ffea8b911ff316120220024210fa02g12/0402420f8b0228828244644e5454f65575576ff66644f",
  "476455466fffffff555d7fff4ce5557f754454664444f555d57ffffff4546fe555f576ffe6f4c45c6ccecd",
  "f2e41f299d99b2f72220840f2195133ffffff195113ff6f22995ff35848f2284802195d13ffffffd953f38",
  "84242ff591f094092f46c4ef80ff2f9dd9bf06403f80ffffb8caaffffffff1513ff24f2f11ff7f00402f54",
  "447f00cf2fffffff006faff2642ff0c0af8248f446e6f0f0ff2ffffff000822a888ba232a22ffffff19193",
  "3ff2a22111bf3180c2a220c22f009a2ffffff4f4ef6260f62ff08222a0ca25dff5f0200f2ffffff11b5131",
  "1113323262fffffff311f13ffa802111bf31f000260f00230080affffff22f2f20002420ff80208009245e",
  "66f0182f31fd313018203198f33018663ffffff119313ffaf03919fff51830b218203g12/03faf30182430",
  "f8a03898693f7f6fef2f2faf3f3fffaf22af2f23af7f22afffffff3f33bfff22af7fffbfff2abf2f22af3f",
  "b3bfffffff2fafaf6f66efffafafbf2aa546c4f1000ff13511f10400f1004bf11002fffffffd9999fff200",
  "f99dbff55f4ff76666ff22a2ffffffff01aff11f34fff0f0f7800afccfcceffffff155513150402040072f",
  "70422ffffff1f1113ff222f9d9bfbf44042244042140802ffffff0602f20422f22f2a220c008254664e100",
  "0ff1f551710000211113bff8022ffffff111113g18/b8888a554c46fffffff2f2f21012531f0a031c81865",
  "5f55f4465f61171130a2202002cb2f32222ffffff1371f3ff20031133f334280220a00f143802ffffff00f",
  "2f21133532f2a22082082g108/"]

/-- Packed bitset 42 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask42 : Nat := sunMask% [
  "g108/6464fe6666f6fff9fb222ff22020f2a9a8faffffff3131f3ff64f63133f33020f22020f2ffecfefff",
  "ffff022f22022f22ff8f23931f34fff4e44fff699f9df00f14600f17689f9eeffffff11f15ffff146fff3f",
  "710f146ffffff11f957ffffff44f7f6ffffff0ff9460ff1f644644e4000f251f113400012c888fa410022f",
  "fffffd9999bff64465557f7500003600f02500802ffffffc88afa400f424f080259119357755f1220f2137",
  "1131220f2566476132022fffffff33113ff2f029bbbfbdeecce766f46122803ffffff1f22f25666f61f280",
  "2fa20f2g12/155113040012040033050032g18/1513f3362232acf89a140f12ffffff040ff20402f20f081",
  "20c00f244644f0004ffffffff00040ff0043f010f2fffffff11151fff240f1117ff10040f20040f100c0ff",
  "fffff0006fff0064fff1d1f08048fffffff6f4cf7755df7666ff7644cf7654cf7fffffffdddffffecfff5f",
  "ff7f66ef76f6ef7744cf7ffffff755ff7ffffff6f4cf76cfcf744644f0000f61151170f000700003701003",
  "6ffffff11111fff20061113f7100006200006111917ffffff1113f7f002f6ffffff08008744644ef4f4f6d",
  "fdddf444446555577676666ffffff555557ffecceffffff544446644446555d57g12/44f646ff4c46fd55d",
  "744ff4e111ffb337f3b000f0af99fbbf10f2affffff111f1bff3f1b111ffb100f0a644f4g19/222f6a0f0f",
  "0f080f8a4466fe888afa1153f31113f3000ff20102f2ffffff11f3f3ff22f21113f31002f22002f2100af2",
  "fffffff113f3000ff20f0af20802f244646f4020f6517137402f364020f641202fffffff513f37ff2026ff",
  "ffff5f2027622226f02826fffffff022f64022664f2826f8f0a666644f2200f633f11722000f2200f62300",
  "f6ffffff3f1117ff20063313f7320006fffffffeccceffffffaa8afe6646462f08063b119744644eff4ff7",
  "ffffff0000128888ba8988aaffffff111113ff2012ffffff7666662000021119f3ffffff0002f3000242ff",
  "08022a22a2ffffff5d57ffffffff5d57574c46f74d4667ffffff5d5757ff6647ffffff5c46476f66675c4e",
  "47ffffff4c46f7cccecf4f4e4ffc46c7ff644f0f4fffffffff0f400f0f403g13/1f511fff600f3f73ff1f4",
  "00f2f400f1f480fffffff0ff2ff0f42ff0f480f2f62afdfffdf0002ff1f53f311131300f2320102f2fffff",
  "f111313ffaa8b111ff310020220020210fa02g12/0002420f0a0208028244644e4444f65555576ff66644f",
  "476454466fffffff55557fff4465557f754444664444f555d57ffffff4446f65557576ffe6f4c44c6ccecd",
  "f0840f299d99b2f62220840f2195133ffffff195113ff6f02195ff31840f2284002195913ffffff1953f30",
  "84242ff591f084092f4644ef00ff2f9dd9bf00403f00ffff98caaffffffff1513ff24f2f11ff3f00402f44",
  "447f00cf2fffffff006f2ff0642ff0c02f8048f446c6f0f0ff2ffffff0008228888ba232a22ffffff11193",
  "3ff2822111bf3100822200822f00822ffffff4f4ef6000f62ff08220808a255ff5f0000f2ffffff1111131",
  "1113323222fffffff111f13ff20021113f31f000220f002100802ffffff22f2f20002420ff80208009245e",
  "64f0182f31fd313018203018f33018223ffffff119313ffaf03119fff118203218203g12/01f2f30182430",
  "f8a03098293f6f6fef2f2faf3f3fff2f22af2f23af3f22afffffff3f33bfff22af3fffbfff22bf2f22af3f",
  "b3bfffffff2f2faf6f66efffafafaf2aa54644f1000ff11511f10000f10003f11002fffffff99999fff200",
  "f999bff54f4ff76666ff22a2ffffffff002ff10f24fff0f0f18008fccfcceffffff155113040002040032f",
  "50022ffffff1f1113ff222f9d9bfbf40002240002140802ffffff0402f20402f22f2a220c008254644e100",
  "0ff1f5113100002111133ff0022ffffff111113g18/b8888a544c46fffffff2f2f21002531f08031801825",
  "5f55f4464f6117113002002002032f32222ffffff1131f3ff20031133f310200220200f102802ffffff00f",
  "2f21133532f2a22082082g108/"]

/-- Packed bitset 43 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask43 : Nat := sunMask% [
  "g108/67e6ffe7e7fffffdffffffff7ef6g23/dg14/6efcg16/77ff6c6fff6ffdff7df5ffffffffdfffffdg",
  "11/77f7g23/ddffff7g14/d5fddg10/7ffffffff5fffdf5ff5g110/7ff7ffffeffe7f77ffffffff7f66fe7",
  "fffeg27/eefe7fefeg19/7f76fe7f6feg116/6e6efe5d6g15/7f7ffc5ffeg16/ddf5f5ffffffeefecc5cf5",
  "44ccffffffffee6fffcc7cfff5ddffdfcefffffffffcfff7f5fffffffffe66fff65g30/efffefeffff44g1",
  "1/7fffffffff6fcfff6efffff6f7effffffffddfdfffffff76ffffc5fffeg16/dfdff7ffffeffeecfffeg3",
  "0/6fd6ef7ff7ffffffffdfdddfffffff7777ff77g19/ddg13/7fd5ffd5dddg16/7dfff5dfffdf5ff6g11/7",
  "f7g39/5f7fffffffff6feg27/4fffdf6f6fff6fe7feddcfffddg11/eeffecdfffeg18/5g10/e6ee7fe544f",
  "feg12/cc4ffe6fffffcccffee6efefcde6fe77g10/77f7fffdg19/dg10/eeef6effeef57dfffffffffef6f",
  "edc6eee4f7deefcf4fe67ffffe7fffe77fddfffffff67fefe6g32/efefffffffffcdeffffffeffefeeffed",
  "e7ffffffffdfff7ffffffdg63/75fdg14/7fffffffdddg13/dddg15/7e6ffffdffeg31/7fffff5f5g10/e6",
  "fffdcdfcf5f4feffdefefffefffeg19/6g25/df7f7g15/dfcg15/cfcfff4fcfdf6f6fffffffffe5e6ffdf7",
  "7ffffffff67f6ff45fffeg16/dfdffffffffeeeece6cedcfeeeg12/4c76cecfefeefce7ee7ff7ffddd7ff5",
  "d7ddfffffff7ff7ff5g23/5f7fffffffff7dd5df5d5ddfffffffff7g15/5ddfffeeeeffefe7feg13/e66fe",
  "g26/7fffffeffeffffffff7g27/6f66fefefeefffeg16/effffffffeg21/7fffffefeffdefcffd6cg10/66",
  "ffff66ffff6feffce5efffffffcfcffeg44/5fffffffffeeccfef66ffeffffffef6efe6e6ffeff4dfe6f4c",
  "feffffffeffffeg18/6fffeg28/eefffffff7g11/eff7fe6ff6ee6fffee6ff7feefeeeffdfeffffffdffff",
  "fffffefffffffeg17/dfdfdfffffefeg19/effeffdddfdfcfcfcfcdcefffffffff7f6fff7f7fffffffffef",
  "6fff7g31/eeffef6eff7g11/efffffff7g11/7fff6efefd5cfffdfdfdffffffff66fffddffeg17/dfdg12/",
  "eefefff6feffffffffe7fffddffcfff4fcffc4feg109/77f7ffd5d7ff5fd5ffffffff7777g39/dddff55fd",
  "g11/7ff5d5fff5f5fff7dd5fff7f7fffffffff775g15/7ffeeg18/5ff7ffffeeee6fe4ef557ceeg12/5d77",
  "g11/4eeg108/"]

/-- Packed bitset 44 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask44 : Nat := sunMask% [
  "g108/67ffffe7g16/7eg40/eg23/7dg28/dg12/7g70/dfffdfdg125/7g16/e7fffeg31/7fffeg24/effffe",
  "g116/7ffefeg27/eg19/7g12/dffff5fffdg14/dffeffffffffdg16/7g18/5g34/effffffcg29/efffff6f",
  "feffffffffdg16/ddg22/dg12/dg40/7g11/dfffdffffffff7g40/7fffffddffdg26/dffff6g11/7g41/5g",
  "45/dfffffff7g11/ddg40/5g11/7fffff5dg16/dg28/eg19/dg41/dg15/efdfffeg13/7g10/7fffdffffff",
  "fe7ffff6g45/dfffffffefffffeg18/7g70/7dg16/7fffffffffdg229/e7ffffdg11/77ffff6g23/dg12/c",
  "ffcedcg16/ceffeecfffeefcfffeg133/efffeg145/dffdffdg101/efffefeg15/efefffffffffefffffeg",
  "30/efffeg49/effffeefffeeefffeeffffffeg95/efffffdg12/7fffff7g11/eg41/effeg14/eg47/effff",
  "dg23/dg30/effffdg12/cg113/7fffff7ffff5g11/77g41/dffff5dg16/dg12/dfffff7g29/7ffeg19/dg1",
  "7/ddg16/ddg124/"]

/-- Packed bitset 45 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask45 : Nat := sunMask% [
  "g108/67e6fff7f7g17/eg41/eg16/7ffffeefff6g38/7g23/ddffff7g15/5ffdg19/7fffff7g116/7g11/7",
  "g10/67feg38/eg24/6feff6g124/7f6g21/5ffeg16/dff7g12/cfdff74ffcffffffffef6fffef7effffdg2",
  "0/7g13/7fffedg41/57g11/7fffffffff6g12/6ffeffffffffdg16/e5fffeg31/dg36/dfff7ff7g12/dfff",
  "ffffff77g24/dg16/7fff5ffdg21/5ffffdf7ff6g11/7g41/7f7g11/eg33/7feg29/eg27/7g17/75dg15/e",
  "fcffeg12/eg10/eg19/dg19/dg21/dg13/efffffffefffdffffffff67fffffffffe7ffddg13/6g45/dffff",
  "fffeffffffffede7g12/7g70/75g16/7g43/6ffffdffeg37/7f5g11/7ffffeffcf7f4fffffeg118/7f7fff",
  "ff7g11/7ff7g21/dg14/df7g33/df7g110/eeeeg22/eeg28/7g17/7g27/7f77g58/7g10/dffffff6g11/66",
  "fffff6ffff6g78/dg14/ef7g11/7ffe7f7efeg108/efefeg11/dg17/eg17/dg39/dfffefefeffdcg12/eff",
  "f7g53/efefff7g35/eefeg11/dfffffffff6g47/efeffffffffe7fffffffcffffffffc4g112/7fffff7f7g",
  "16/77g40/ddg22/dfffffdfffffdffff7f7fffffffff7fdg15/7fffeg21/7g10/edffffffeg13/7ff7g11/",
  "7feg108/"]

/-- Packed bitset 46 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask46 : Nat := sunMask% [
  "g108/7ff7fffff7g86/7g35/7ff7g23/dfffff7g14/d5ffdg10/7ffffffffdfffffdffdg125/7g10/77g65",
  "/7ffff7g118/7f7fffff7g17/7fffdg19/dff5g32/7fffdf7dffffdfffdfdg28/7ffffdg54/7g22/7g11/d",
  "ffdg37/dg53/7ff7ffffffffdffddfffffffff77g23/dg20/d5ffdg21/7dfffffdg56/df7g39/dg19/dg45",
  "/5g17/5f7g15/dg11/dfdg12/7g17/7g23/dg21/dg17/dg13/dfff7fffff7ffff7g83/7g83/75g16/7g240",
  "/5g23/dg41/dg17/dffdffffffffdg16/7g41/7f7g60/7g17/7g136/7g17/7g11/77fffff7ffff7g82/77g",
  "15/7fffffff7ffffffdg92/7ff7ff7g27/dg74/dg10/dddg118/ddg17/7fffdg23/dg19/7g11/7fffddfff",
  "fff5ffffddg112/7fffff7dffffff5g10/77g70/dfffffddfffff7g11/dg41/7g33/df7g11/dg110/"]

/-- Packed bitset 47 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask47 : Nat := sunMask% [
  "g108/7g23/7g108/7g70/dfffffdg330/7g23/7fffffdg22/7g12/dffff7g18/dg11/dg35/dg77/7g11/df",
  "fdg37/dg12/dg160/7g41/dg41/7g11/7g12/dg17/dg22/5g17/7g17/dfffff7fffffdffffff7g11/7g77/",
  "dg11/dfffff7g10/77g10/77g70/7g83/7g17/7g179/7g35/dfffff7g35/7fffffdg23/dg12/dg22/5dfff",
  "fdffffffdg287/dg35/dg94/7g113/7g65/dg35/ddg10/ddg142/ddg22/dg35/ddg11/dg113/7g23/7g172",
  "/ddg124/"]

/-- Packed bitset 48 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask48 : Nat := sunMask% [
  "g108/67e6fef7f7f6g15/efefffefefffffff777fffff6f6g31/7fff6fe6ff66ffff67ff7f7fffffffdg19",
  "/7g15/dfddffff5ffffffff77f7ffffffffd5ffdffffffff7f7ffffffff5ffdff5ffdg112/77fffffff7ff",
  "f7f7ffffffff66f6fff6f6fffffffff7fffffff6g20/7g11/e6ffff66f6ff6efeg121/7f6g21/5ffefffff",
  "ff57f5fffff4ff5df7g14/54ffdffffffff6f6fffcffcffffdg23/dg10/7fffedfcg21/dfff7g14/7g11/7",
  "ff7ffffff6ffff7fffff7f6ffeff5fff6ddffdg12/7e5fff6ffffffdfffdfffffe6fffffffeefeeg23/7g1",
  "2/ecdff7ffeeeefffefeg15/dg14/ddfddg25/ddffdg21/ccfffdfdff66ffefffffff77g17/dg10/557fdf",
  "fffffffd7fff76ffeg31/5f7fff4d6g10/dg18/effeg13/5f7fffff6ffddfffffe66f6ffffff555g15/ccc",
  "ffeff6eff4c46f6e6f7fffff7fe77g13/5ff4df5ffffffff57fffffff5g21/5g11/7f7ffdcffff5ffdffff",
  "f5fe67f7fffffff67ff7g13/76ff6f6ffffff7ff7fffffefeffffff7ffff6g21/efefff6f67ffff77ff7f7",
  "ef6eg38/7f7ddffffef7ffffff7f6fe7ffffff7f7g15/6f6ef7ffffff6f6ef7fffffffdg18/6ff7cdffe7f",
  "ffffffdffdfffffeg19/5f5fdfffffffff7fffccffcf4f4fffffcff7g115/5f7fffff7f7fffffffff7f77f",
  "f7f7ffffff7ff7fffffffffddfff777ff7ffffff77g22/7ffffffdd7f7g12/7ffff7g11/e6ffff6fffffff",
  "f7g11/7ff77e6g21/ef6ffeffffff6ffffffe6ff6eefefffff7ffddfdg11/5f7g12/7ff7ffffffffddfff7",
  "g12/ddffdg25/5df5f7f7fffffffff7ffffdfffffffffeffffffeg10/57dffff6f7ff5ff7f666f7fffffff",
  "f4g11/6fffff66d7ff4efffeeg14/6g30/5f7dfffffff75f7ff77f7feefffffff7g10/effffeff7ff6ff7e",
  "f66f7cf6g108/6fefffffffff7fffdg13/4fffefffffff55dfdfffffefddffff77efeg25/cdcfef6fefffc",
  "dcg111/7eefeffdf6ff7g14/cff7ff4ffffffffddddfffffcffdddg17/eg10/e7eff5df7cfffffff7c44g1",
  "11/7fffff7f7fffffdd7ffffffff77g14/5755dg25/dfdfdg13/dfdfd7ffdff7ffddfffff7fff7f7f6f5f5",
  "g10/7df7f7f6f6fffffff775fffff6f7fd7ff7fffeeefffffff77g12/6f6fd77g10/64f6g108/"]

/-- Packed bitset 49 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask49 : Nat := sunMask% [
  "g108/67fffefff7feg15/efefffffeg15/eg39/eeffeeffffe7g32/7g23/dffffffff77f7g38/7g116/7g1",
  "1/7g10/67feg44/7g11/e6fffff6feff6g126/eg21/5ffeg16/cg33/ef6fffeffeg43/edg54/7fffffffff",
  "eg12/6ffeffffffffdffdg13/e5fffeg16/effffffffeeffeg115/dffdg31/6fffefffffff7g51/eg37/7f",
  "6g64/efffeffffff75g16/eefffeffffff7cf6ffeefffffffffeg19/dg19/dg39/eg15/e67f7fffffffe7f",
  "f7g14/6g20/effffffff7ffffeg21/eg17/7g92/7g11/7g31/7ffffdffeg37/7f5g11/7fffeeffcfef6fff",
  "ffeg120/7g17/7ff7g72/df7g32/7g25/7fff7f7g41/7fffeefefffff7fffffdg57/dg28/7df7g58/7ffff",
  "eg12/6g11/6ffffff6ffff6eg19/eg48/7f7ffeg18/eg10/eff7efe7f7efeg108/efeg13/dg13/efffeg17",
  "/efffffffffefeg27/dfffefeffffdcg112/effeg80/e7fffffffcffffffffc5g112/7fffffff7g84/dfff",
  "ffffffdffffff7fffff7fef7fdg15/7fffeg20/7fffffffeefffffff77g29/e7feg108/"]

/-- Packed bitset 50 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask50 : Nat := sunMask% [
  "g108/effffeg21/efefffefeg15/7feg37/effffeg38/7g23/dfffffffff7g508/eg24/dg30/7fffffffff",
  "eg12/effeffffffffdffdg13/edfffeg16/eeffffffffeffeg44/eeeeg103/6ffeffffffff7g17/dg23/dg",
  "42/7ffffd7g10/dg83/cg11/cf6fff7g28/edfdg17/dg39/cg15/eg15/7g14/eff6g53/eg17/7ffef6eg58",
  "/eg27/ef6eg10/7eg28/7fffedffeg51/7fffffffffef6fffffdg118/df7g17/7g27/ddffff77g40/dd7g3",
  "1/eeffffeg20/7fffff7g21/eg11/effffffe7ffefffffffff7fffffdg11/dg27/dg47/df7g18/dg39/dg2",
  "9/efffffffdfffeg65/7fffff7g21/efffffff7fffff7fffff7eg110/eg15/dg13/efffeg20/dfffff7eg2",
  "7/edcfffeffffffddg115/effff7g17/efffffeg22/dg29/7eg16/56g111/7fffffff7g84/dfffffffffdf",
  "fffff7fffffffff5f7g10/7dfffff7feg15/7fffd7ffffffffeg21/7ffff7g11/77feg108/"]

/-- Packed bitset 51 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask51 : Nat := sunMask% [
  "g108/effffeg29/eg17/eg41/eeg62/dg20/ddg31/dg449/dg15/dg23/dg40/eg121/eeeeg66/ddffdg21/",
  "eeffffffffeeffeg26/dg23/dffffffffeg97/dg83/ddfdg17/dg21/dg16/dg14/dfeeg32/eg53/efeg80/",
  "efeg25/eg47/ddg40/dfdfdg19/efeg124/dg47/ddg46/dg39/eg48/effffeg13/efffeg12/dg41/dg17/d",
  "fffdg28/dg58/dg17/cg11/eg11/eg63/dg29/effffefffffefffffefffcfeg108/efeg13/dg17/eg20/df",
  "fffffefeg25/cfffeffffffffdg116/eg28/cg17/dg35/eg17/dg182/dfdg15/dg14/dg15/dfdg17/efeg1",
  "9/dfffffffefeg21/efeg15/cfeg108/"]

/-- Packed bitset 52 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask52 : Nat := sunMask% [
  "g108/7ff7fffff7g86/7fffff7ff7g53/dg20/d5ffdg10/7ffffffffdffdff5ffdg112/77g11/7g71/7fff",
  "ff7ffff7g256/dg54/7fffffffff7g12/7g11/dffdg163/ddffdg22/dfffffdg58/7g39/dfffffff7g57/d",
  "g17/5f5g15/dg11/5f57g11/7g20/ddg19/dg21/dg16/dfffff5ffffffff5ff7g95/7g83/7g17/7g240/5g",
  "95/dg16/7g43/7g47/7g12/7ffddfdg56/ddffdg25/5df5g95/7g68/dg18/7g24/7fff7f7dg126/dg85/dd",
  "dg118/dg46/dg31/7fffdg12/d5g112/7fffff7f7g62/dfdg15/dfffffffdfffffddfffff7g11/5g77/7g1",
  "0/75g110/"]

/-- Packed bitset 53 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask53 : Nat := sunMask% [
  "57fffffaffffddffffcfffff40ffff4cffffd9ffff60g10/42g16/48fffff6ffff6effffc4ffff50ffffc8",
  "ffff46ff4ceefffeffffffc8ff8840ff2a5fffa853ff1950ff08ffffff43ff08ffffff6fff0848ff4df3ff",
  "3ffdfffd44ff6cffffffc8ff88fffffceffffeddffffdbfff9f1fff1c0fff8d1fff1c8g10/c2fff1ffffff",
  "6fffffd9fff9f7ffff6efff64ffff440fff4c8fff8ffff77fefffef7ff3ffaffaaf2ffa2f3ffaff3ff77fb",
  "ffaafffffff2ff22g10/62faff2af2ffaffefff6fffffff2ff26faffaa76ff66faffff77ff3ffaffbaf2ff",
  "2672ffe273ff33f2ff22ffffff72ff22ffffff7fff66ffff2af6ff3ffffffff6ffe672ff2ffaffaaf6ff66",
  "eaffff77ff7ffbffbb62ff23eaffab73ff3366ff22ffffffeaffaag10/a26bff2af2ffaf6efff6e6fff67a",
  "ff2feaffaa67ff66effffe75ff3ff9ffad61ff20efffa4f9ffb965ff65ffffff63ff20ffffff69ff2f6fff",
  "28fbff2fffffff65ff64ffffffe9ffa857ff55eefffe5fff1fddff9dccffecc4ff8455ff9dg25/dff044cf",
  "ffcf6ff2f5cg16/eeffaee6ff44eafffe55ff1fc8ffe8f0ff2051ff9151ff9140ff00ffffff4fff00fffff",
  "fe9ff004aff08ffffff4cfff444ff64cfff8ccfff8a46ff44ffffffddff9feaffaac0ff2240ff8671ff155",
  "0ff24fffffffag10/6ffff0c8ff48f2ff2f4cfff446ff6454ff44f8ff884fff5defffff5fff3fefff9f4ff",
  "fb1ffffb1dfff114fff11g18/efff51g10/3f4ffff54fff754fff17cfff995fff55ffffff55ff9ffdffddf",
  "fffff55ff9555ff1155ff51ffffff57ff1fffffff7fffb35dff19ffffbf5dfff557ff7555ff15ddff99f6f",
  "f66fafffef7ff3ffaffaaf2ff22f2fff2f3ff73faff32fffffff2ff22fffffffbff22fbff3bf2ff6ffefff",
  "ef6ffe6f6ffeefbffbbf7ff5ffbffff55ff1fd9ff9f51ff3f51ffdff1ff1f51ff1fffffff5fff1fffffff7",
  "fff1fd9ff9ffbff3f5dffff55ff7f51ff3ff9ff9f47ff44eaffff55ff1fc8ff98c0ff2040ff8affffffc0f",
  "f02ffffff42ff40ffffffe9ff8858fff8f2ffff4cfff664ff64f0ff1cg13/afffe55ff7fd9ff9970ff20d4",
  "ffa4dfff9b50ff00ffffffdaff8fffffff7fff115cfff8ffffff5cfff4f4ff74f0ff84d8ff8fffff64ffff",
  "feg10/aa5fff20ffffff5fff315fff00ffffff5fff00g12/dfff88ffff2fffffff5ffff47fff3edfff88ff",
  "ffffeafffe55ffffd9ff9940ff2f60ff8851ff1140ff00ffffff42ff0ffffffff9ff40c8ff8fffff7f4cff",
  "f644ff64c8ffacf8ff884eff44fafffe5dff1fc8ffabc8ff204fff807fffb348ff0fffffff4bff00ffffff",
  "6dff1049ff08faff2f4cfff44dff646aff2fc8ff8877ff77eafffe77ff3feaffab72ff3262ffa273ff3373",
  "fff3ffffff62ff66ffffff6bff226fff6af3ff3f6efff666ff6662ff27efffaf46ff4ceeffffddffdfccff",
  "cc44ff6effffff5fff5d44ffecfffffff6ff6cffffff7dff5dcdff4cf6ff6f4cfffc44ff6c66fffeccffff",
  "66ffc4g10/3fd8ff8848ff2448ff8151ff1940ff0ffffffffaff00ffffff6fff0048ff08f2ff2f4ffffc66",
  "ff66c8ff8cfaff88g16/bfeeffaa67ff2f66ffaf77ff3bfeff2eg31/6ff2f6efffe66ff6e66ff2fffffff4",
  "6ff6feafffff5ff1fc8ff8960ff31f4ffd573ff33ccffcfffffff42ff05g19/2ff2f5dfff575ff7540ff0d",
  "c8ff89fefff5eafffe75ff3fe8ffa868ff2060ffa075ff3161ff30ffffff63ff60ffffff69ffa468fff9f6",
  "ff6f6cfff464ff6568ff24f9ffb9ffff54fefffeffffffd8ff9c58ff3458ffd459ff15f8ff15ffffff5aff",
  "34g12/78ff1cfffffffcfffc5cff74d8ff14fcff9dg108/66ff66eefffe55ff5fc8ffc853ff73c8ffc851f",
  "f7142ff60g18/e9ffc848ff48faff6fffffff5fff7540ff45c8ffc847ff5fffffff5fffffcbff9f63ff2f6",
  "3ff8f51ffff61ff4g11/0ffffffffbff1f4dff4ff3ff2fffffff45ff6f45ff6ff9ffafffffffeaffff75ff",
  "1feaffaa63ff226fff8075ff5560ff20ffffff62ff00ffffff7fff00f8ff8af2ff2f6efff464ff64f4ff8f",
  "ffffff"]

/-- Packed bitset 54 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask54 : Nat := sunMask% [
  "57fffffaffffddffffcfffff40ffff44ffffd9ffff60g10/42g16/48fffff6ffff6effff44ffff50ffffc8",
  "ffff46ff4ceafffeffffffc8ff8840ff2a5fffa853ff1950ff08ffffff43ff08ffffff6fff0848ff09f3ff",
  "3ffdfffd44ff6cffffffc8ff88fffffceffffeddffffdbfff9f1fff140fff051fff1c8g10/42fff1ffffff",
  "6fffff59fff9f7ffff6efff64ffff440fff4c8fff8ffff77fafffef7ff3ffaffaaf2ff22f3ffaff3ff33fb",
  "ffaafffffff2ff22fffffffbff22faff2af2ff2ffefff6fffffff2ff26faffaa76ff66faffff77ff3ffaff",
  "baf2ff2272ffa273ff33f2ff22ffffff72ff22ffffff7fff66ffff2af2ff3ffffffff6ff6672ff2ffaffaa",
  "f6ff66eaffff77ff7ffbffbb62ff23eaffab73ff3362ff22ffffffeaffaag10/226bff2af2ff2f6efff666",
  "fff672ff2feaffaa67ff66effffe75ff3ff9ffa961ff206fffa0f9ffb965ff65ffffff63ff20ffffff69ff",
  "2f6fff28f3ff2fffffff65ff64ffffffe9ffa857ff55eefffe5fff1fddff9dccffac44ff8455ff15g24/7d",
  "ff044cfffcf6ff2f5cg16/eeffae46ff44eafffe55ff1fc8ffa8f0ff2051ff9151ff1140ff00ffffff4fff",
  "00ffffff69ff004aff08ffffff4cfff444ff64cfff8ccfff8a46ff44ffffffddff9feaffaa40ff2240ff82",
  "71ff1150ff20fffffffag10/6ffff048ff08f2ff2f4cfff446ff6454ff44f8ff884fff55efffff5fff3fcf",
  "ff9f4fff31ffffb15fff114fff11g18/6fff11g10/3f4ffff54fff754fff17cfff995fff55ffffff55ff1f",
  "ddffddffffff55ff9155ff1155ff11ffffff57ff1fffffff7fff335dff19ffffbf5dfff557ff7555ff15dd",
  "ff99f6ff66fafffef7ff3ffaffaaf2ff22f2fff2f3ff33f2ff32fffffff2ff22fffffffbff22fbff3bf2ff",
  "2ffefff6f6ff66f6ff66fbffbbf7ff5ffbffff55ff1fd9ff9f51ff3f51ff9ff1ff1f51ff1fffffff5fff1f",
  "ffffff7fff1fd9ff9ff3ff3f5dffff55ff7f51ff3ff9ff9f47ff44eaffff55ff1fc8ff9840ff2040ff82ff",
  "ffff40ff02ffffff42ff00ffffffe9ff8858fff8f2ffff4cfff664ff64f0ff14g13/afffe55ff7fd9ff995",
  "0ff2050ffa0dfff9b50ff00ffffffdaff8fffffff7fff1158fff8ffffff5cfff4f4ff74f0ff04d8ff8ffff",
  "f64fffffeg10/aa5fff20ffffff5fff315fff00ffffff5fff00g12/dfff88ffff2fffffff5ffff47fff36d",
  "fff88ffffffeafffe55ffffd9ff9940ff2f40ff8051ff1140ff00ffffff42ff0ffffffff9ff00c8ff8ffff",
  "f7f4cfff644ff64c8ffacf8ff884eff44fafffe5dff1fc8ffab48ff204fff807bff3348ff0fffffff4bff0",
  "0ffffff69ff1049ff08faff2f4cfff44dff646aff2fc8ff8877ff77eafffe77ff3feaffab72ff3262ffa27",
  "3ff3373fff3ffffff62ff22ffffff6bff226fff2af3ff3f6efff666ff6662ff27efffaf46ff4ceeffffddf",
  "fdfccffcc44ff6effffff5fff5d44ff6cfffffff6ff6cffffff7dff5d4dff4cf6ff6f4cfffc44ff6c66fff",
  "eccffff46ff44g10/3fd8ff8840ff2040ff8151ff1140ff0ffffffff2ff00ffffff6fff0048ff08f2ff2f4",
  "ffff466ff66c8ff8cfaff88g16/bfeeffaa67ff2b66ffaf77ff3bf6ff2ag31/6ff2f6efffe66ff6e66ff2f",
  "ffffff46ff6feafffff5ff1fc8ff8940ff31f4ffd573ff33ccffcfffffff42ff01g19/2ff2f5dfff575ff7",
  "540ff05c8ff89f6fff5eafffe75ff3fe8ffa860ff2060ffa071ff3161ff30ffffff63ff20ffffff69ff206",
  "8fff9f6ff6f6cfff464ff6560ff24f9ffb9ffff54fafffeffffffd8ff9c58ff3458ff9459ff15f8ff15fff",
  "fff5aff34g12/78ff1cfffffffcfff45cff7458ff14f8ff9dg108/66ff66eefffe55ff5fc8ffc853ff73c8",
  "ffc851ff7142ff60g18/e9ffc848ff48f2ff6fffffff5fff7540ff45c8ffc847ff5fffffff5fffffcbff9f",
  "43ff2f43ff8f51ffff61ff0g11/0ffffffffbff1f4dff4ff3ff2fffffff45ff6f45ff6ff9ffafffffffeaf",
  "fff75ff1feaffaa63ff226fff8075ff5560ff20ffffff62ff00ffffff7fff00f8ff8af2ff2f6efff464ff6",
  "4f0ff0fffffff"]

/-- Packed bitset 55 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask55 : Nat := sunMask% [
  "fffffffbg17/bfffffeg23/ag35/efffffafffffafffffefffffeg26/bg23/1g23/7ffffffff7g14/dg32/",
  "eg23/efffdg35/cg19/effffffffbfffffabg10/bg20/bffabg16/bbfbg17/effaffeffabf6ff6ffafffff",
  "7fffffffffaf3fff7f6fff7g19/2ff63g10/effffffag13/6ffeff7ffffffffeaf6ff66fffffff7ff7g17/",
  "bbffffb3g35/affffaffffff7f6fffeffffag11/66fffffeg10/eg12/7g22/67g10/effffffeg28/eeffff",
  "7ffeffffffff9fffffbffefffff7ff9ff7ff9g29/dffffffff7ff3g23/bff7fff6g16/effffffff7fff7f7",
  "ffd7g16/47g10/deffff7g12/7f7fffeffffceffffdfffff77g10/9fffffbbf7ffffffffb7f3ffb7g29/df",
  "fff7ff3ff3ffffffdf7fffdf7ffd5fbg20/bg12/1ffffb3fffff1g28/d9g34/ddg217/7ff7g17/9fffffff",
  "f3ffdff3ffbg17/9g20/bg11/7ff7fffffbffbffbg17/dffffffff7fff5f7ffdg20/7ff45g10/effffffff",
  "7g11/7ffedffffddg13/affffffff7ffffffff2fff0fffff7ffff9g14/ag14/dg18/df6ff7cfaffa6fbff8",
  "g233/dfffffeg11/dg23/cg11/dg11/eg11/eg18/7fafffeg10/effafff2faffb3fbfff3g13/aff6ffffff",
  "ffbfffafffffefbfffffffff7feff6ffaffa7ffffbff7fffefeg14/ecf7fffeg10/ddg17/dg10/ddffff7e",
  "f7g11/7fffef6fffeg29/efefffefefff7f7g17/afff3g11/afffffef3g17/afffffafffag16/bfffffaag",
  "10/bg47/ag17/ag14/efffff7g11/7fff1f6g23/6g23/7g11/7fffdf6fffdfefff9g11/effff7fffffeeff",
  "fff4fffff7fffff5g16/65g11/cg10/6ffffffdffff7dfffff4fffffdffff7g17/bffefffffeffffffffbg",
  "50/eff7ffefffffeffbg242/bg41/bg35/bg11/bffffffff7ffffffff7fffeffffbbf7g17/2ff3bg11/aff",
  "ffbaf3ffbffffffff6fffef6ffbfffffff"]

/-- Packed bitset 56 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask56 : Nat := sunMask% [
  "fffffffbg17/bfffffeg23/eg35/efffffefffffag11/eg83/7g47/eg23/efffdg35/cg28/bfffffbbg10/",
  "bg20/bffbbg16/bbfbg20/efffffaff7fffffag15/afffffff6fff7g19/2ffe7g31/6fffff7ffffffffeef",
  "7fff7fffffff7ff7g23/bg36/bffffaffffffff6ffffffffeg12/7fffffeg23/7g22/67g46/eefffffffef",
  "fffffffbfffffbffeg14/9g41/bg26/7fff7g16/effffffff7fff7g22/67g16/7g23/eg23/bfffffbbg11/",
  "7f3ffbg30/dffff7ffbff3ffffffff7fffdf7ffd5fbg20/bg12/bffffbg35/d9g253/7g20/dffffffff3ff",
  "fff3ffbg17/9g32/7ff7ffffffffbffbg26/7fff5f7g23/7ff7g20/7g11/7fffdfffffdg13/affffffff7f",
  "fffffff2fff1fffff7ffff9g14/ag14/dg18/dfefffcfeffe6fbff8g330/7g23/7fffff7g53/7g11/7g28/",
  "eg17/dg18/dg10/ddffff7g18/efefffeg43/7g21/7g19/3g23/bg119/efffff7g41/6g23/7g11/7fffdf6",
  "fffdg22/7fffffeefffff5fffff7g22/65g11/cg10/effffffdfffffdfffff4fffffdg31/effffffffbg50",
  "/efffffeg329/bg112/"]

/-- Packed bitset 57 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask57 : Nat := sunMask% [
  "g25/bfffffeg23/eg35/efffffafffffag11/eg83/7g47/eg23/efffdg35/cg121/6ff6ffeg15/afffffff",
  "6fff7g19/2ff63g17/bg13/6fffff7ffffffffeaf6ff66fffffff7ff7g17/bbffffb3g35/bg13/6fffffff",
  "fag11/66fffffeg23/7g22/67g46/eeffff7ffeffffffffdffffffffeg14/dg29/dg38/7fff7g16/efffff",
  "fff7fff7g22/67g16/7g23/eg23/9fffffbbg10/b7f3ffb7g29/dffff7g18/df7ffd5fbg20/bg12/bffffb",
  "bfffff9g28/dg35/dg218/7ff7g17/dffffffff3ffdff3ffbg17/9g32/7ff7ffffffffbffbg26/7fffdf7g",
  "23/7ff75g31/7fffffffffdg13/effffffff7ffffffff2fff8fffff7ffff9g29/dg18/dfefffcfaffaffbf",
  "f8g455/effffffeg10/ddg17/dg10/ddffff7g18/efefffeg29/efefffefefff7g19/afff3g11/ag25/aff",
  "fffafffag115/eg21/9g25/eg39/dfefffdg28/eg35/eg53/7g17/bffffffffeg65/eg251/bg77/bg112/"]

/-- Packed bitset 58 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask58 : Nat := sunMask% [
  "7g11/dg17/5g23/5g17/5g11/7g11/5fffffdfffff66ffffeeg11/effff6g11/77g28/6fffffcg17/55g11",
  "/eg10/effffefffffffbfffff3ffffe0fffff1g16/cag16/d9g10/6efffeffffff44fffecffffeg109/6ff",
  "7efaffff77fffffafffaf2ff7e76ffeg19/72fffbffffff7fff6fffff7g14/6fffe77g11/6ff7effffff77",
  "ff7fffffbf66ff7bffffbbf7ff7bg29/a6ffffaffffff6ffffee6fffe7effffeeffba67ff6eeffffefffff",
  "ff9ffaf63ffbfefffaff9ffbbg12/67ffabffffff69ff6f7fff7g13/65ff6ffffffff9ffaa77fffffefffe",
  "7g11/eefffee4fffff5g29/dfffe6cfffeffffff7g17/eefffef7ff6eg13/9fffbfbffbf55ff9b71ff9bg1",
  "2/cfff0bffffffe9ff5a4bff1affffff6ffffe67g10/cfff8b7fff7fffffffdfff9ffbffbbf3ff3b73ffbf",
  "73ff7g14/bg10/7fffffd9ff5bg12/7fff7ff5ffdff9ffdf6g11/7fffbfffff9f6fffbbffffbbffffbbg24",
  "/efffdg19/cfffff6fffffdfff9bg12/ddfffffdg10/ddg22/dg17/ddg16/dffffffdffffdffffff7ff7ff",
  "ffffff7ff7ffbffbbfffffffbfffbf3ff7bg13/7ff7ffffffffbff7bfbff3bg19/7g11/7ff7g11/9ffbff9",
  "f73ffbf73ffdff3ff1g13/7fff1g14/bffdg13/77ff7f77fffffbffbff7ff7fffffffdfff9ffffffff3ff3",
  "b55ff9bg18/53ff5bfffffffbfffb59fffbffffff7fffff77fffff5ffdg14/ag11/9ff9b7aff3afeffefff",
  "ff9g14/bffafffffff7fff5b7cfffaffffff7efffefcfffefcffeff9ff8fffff6g31/7g17/5fff4g13/dg1",
  "7/5fffff7g17/eeffffd5fffffdff9f63ff3f62ffaf71ff1g13/c2ff4ffffffff9ff4ec8ffbg13/44ff6ec",
  "cffeefaffaeg114/eafffefffffffeffeffafffaffffff7g17/6aff6g25/eefffeeeff6f6effefefffaf6e",
  "ff6feg12/cffef7fff7g11/dg14/eff6fffffff7dff5fcdff5fffffff6effff4cffff6effffeeg27/efeff",
  "fefafffbg19/afffbg11/a7afffaffffff7ffffefefffffefffffffffag16/bfffffaaffff3f6fffaf7fff",
  "3bg42/6ffffeefffee6fffefffffffeeffffeag11/afffffbfffbg24/cag40/ceffffcafffbfeffffeafff",
  "f75fffff8ffaf6aff3f60ffaf75ff3g13/efffefffffff69ffeffag10/6effff75ffff6cffeff9ffffffff",
  "7g17/9ffaff3ed8ffdff9ff5g13/daffbg14/aff3efffffffeffffddfffffcffdefcff9g109/77g10/5dff",
  "fff9ffff73ffffd9fffff1g29/9ffff5dg16/5fffff5dfffff9ffffe7ff7fffffff5ffffffbff9febffbf6",
  "3ffaf71g20/0ffffffffbff5fcdffdg13/d5ff7f6fffeff9ffeg109/"]

/-- Packed bitset 59 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask59 : Nat := sunMask% [
  "g12/dg17/dg23/dg41/dfffffdffffffefffffeg16/7g12/7g53/7g22/eg23/eeg23/eg46/cffffeg109/6",
  "ff7ffeg17/7ff7f76g23/6g35/6fffef7g11/6ff7ffffffff7ff7fffffff66ff7g11/7g30/e7ffffefffff",
  "feffffee7fffeffffffeefffe6fff7eeffffeg18/eg23/6g11/efffff7g17/7g16/e7ffffffeg16/eeffff",
  "feg40/7g29/eefffff7ff7g25/77g26/7g13/7fff7fffffffeg17/dg21/dg13/7ffffff7ff7g35/7g17/7f",
  "f7ffdg31/7g45/dg31/dfffdg13/dg41/dg35/dg126/7ff7g20/7fffff7ffdff7ff5g49/77ff7g25/dg12/",
  "7ff7f57g22/57g16/7g17/77g23/eg16/7eff7eg10/dg44/efffefefffeg10/dg115/eeg16/efffffeg23/",
  "eeffdg11/deg18/eefffeeffffeg139/efffeg24/7eg28/eeffffeeg16/efffffeg21/7g11/dg17/7g11/d",
  "fffff7fffffffefffff4fffffeg36/efffefeg39/efffffeg29/eg28/7fefffffffff7g43/effffeffffff",
  "eg17/eg47/cg41/cg123/7g20/eff7ffeffffffff7g35/7ffffffffeffffdg12/eg112/77g22/77g11/7g3",
  "4/7g17/5fffffdg23/dg203/"]

/-- Packed bitset 60 in the quad geo3r03pos y certificate. -/
noncomputable def certificateQuadGeo3R03PosYMask60 : Nat := sunMask% [
  "7g11/dg17/5g23/5g17/7g23/dfffffdg12/eg16/7g11/77g52/7dg11/eg29/7g11/5g58/dfffffdg114/7",
  "fffffeffff7g12/6ffff76g23/7g10/7fffeg24/eg120/6fffefeg23/eg23/7g11/efffff7g17/7g15/eg1",
  "3/7g11/eefffff4g41/eg28/eefffff7ffeg25/ddffff77g16/dg12/dg16/eg17/efffef7g15/dg13/77ff",
  "ff77g28/7g33/dffdffdf6g11/7g89/dfffdg13/ddg40/dg35/dg126/7g14/dffffffff7ffff7fffdff7ff",
  "dg49/7g18/7g28/55g22/57g16/7g17/7g239/eeffffd5g10/67ffff6fffff7dffdg13/dfffdffffffffdf",
  "fcefeg16/4fffeecfffeeg139/efffeffffff7g65/eg45/dg26/dffdg68/eg39/efeg17/eg15/eg30/6fff",
  "ff7g47/effffeffffeeefffefffffffefffffeg47/dg41/cg24/5g11/efffff4fffff5g29/dffeg14/efff",
  "ffdg11/dg29/effffdcffdffdg35/eg11/effffdg12/cg112/77g10/7g11/77g41/dffff7g17/5fffffdff",
  "ffffdfffff7g10/7g18/7ffff75g52/ddg124/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R03PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R03PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R03PosYMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := certificateQuadGeo3R03PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo3R03PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R03PosYMask5
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := certificateQuadGeo3R03PosYMask6
private noncomputable def m10 : Nat := certificateQuadGeo3R03PosYMask7
private noncomputable def m11 : Nat := certificateQuadGeo3R03PosYMask8
private noncomputable def m12 : Nat := certificateQuadGeo3R03PosYMask9
private noncomputable def m13 : Nat := certificateQuadGeo3R03PosYMask10
private noncomputable def m14 : Nat := certificateQuadGeo3R03PosYMask11
private noncomputable def m15 : Nat := certificateQuadGeo3R03PosYMask12
private noncomputable def m16 : Nat := certificateQuadGeo3R03PosYMask13
private noncomputable def m17 : Nat := certificateQuadGeo3R03PosYMask14
private noncomputable def m18 : Nat := certificateQuadGeo3R03PosYMask15
private noncomputable def m19 : Nat := certificateQuadGeo3R03PosYMask16
private noncomputable def m20 : Nat := certificateQuadGeo3R03PosYMask17
private noncomputable def m21 : Nat := certificateQuadGeo3R03PosYMask18
private noncomputable def m22 : Nat := certificateQuadGeo3R03PosYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo3R03PosYMask20
private noncomputable def m23 : Nat := certificateQuadGeo3R03PosYMask21
private noncomputable def m24 : Nat := certificateQuadGeo3R03PosYMask22
private noncomputable def m25 : Nat := certificateQuadGeo3R03PosYMask23
private noncomputable def m26 : Nat := certificateQuadGeo3R03PosYMask24
private noncomputable def m27 : Nat := certificateQuadGeo3R03PosYMask25
private noncomputable def m28 : Nat := certificateQuadGeo3R03PosYMask26
private noncomputable def m29 : Nat := certificateQuadGeo3R03PosYMask27
private noncomputable def m30 : Nat := certificateQuadGeo3R03PosYMask28
private noncomputable def m31 : Nat := certificateQuadGeo3R03PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo3R03PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo3R03PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo3R03PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo3R03PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo3R03PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R03PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R03PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R03PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R03PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R03PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R03PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R03PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo3R03PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo3R03PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo3R03PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo3R03PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo3R03PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo3R03PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo3R03PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo3R03PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo3R03PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo3R03PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo3R03PosYMask52
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := certificateQuadGeo3R03PosYMask53
private noncomputable def m56c0 : Nat := certificateQuadGeo3R03PosYMask54
private noncomputable def m57 : Nat := certificateQuadGeo3R03PosYMask55
private noncomputable def m58 : Nat := certificateQuadGeo3R03PosYMask56
private noncomputable def m59 : Nat := certificateQuadGeo3R03PosYMask57
private noncomputable def m60 : Nat := (sunMask% ["g3240/"])
private noncomputable def m61 : Nat := (sunMask% ["g3240/"])
private noncomputable def m62 : Nat := certificateQuadGeo3R03PosYMask58
private noncomputable def m63 : Nat := certificateQuadGeo3R03PosYMask59
private noncomputable def m64 : Nat := certificateQuadGeo3R03PosYMask60
private noncomputable def m65 : Nat := (sunMask% ["g3240/"])
private noncomputable def m66 : Nat := (sunMask% ["g3240/"])
private noncomputable def m67 : Nat := (sunMask% ["g3240/"])
private noncomputable def m68 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [81883, 28286, 92299, 203130, 32233, 47100, 84752, 123592, 48329, 197987, 293, 27435, 8278,
    79231, 27457, 20402, 8498, 70008, 109798, 339, 69982, 76673, 31752, 8426, 25919, 59273,
    120427, 59223, 50801, 468, 51879, 95826, 20653, 76728, 269024, 136219, 130979, 28524, 36358,
    59501, 163153, 190701, 28656, 196912, 8681, 175139, 154012, 47433, 71097, 28749, 178983,
    52687, 21344, 198715, 75066, 203369, 50141, 71083, 52859, 253932, 310098, 77001, 231962,
    110293, 47215, 163324, 76102, 25691, 52338, 217126, 84889, 59797, 240495, 102613, 151058,
    154788, 85529, 9198, 230702, 95952, 60040, 156422, 241236, 145306, 940, 82660, 257323, 33670,
    178961, 288240, 39742, 71695, 110315, 163222, 168801, 206353, 94507, 47418, 85516, 8964,
    28887, 52864, 95726, 31832, 47987, 276357, 96045, 223824, 107503, 96078, 862, 60411, 28932,
    9218, 52758, 100602, 204135, 71697, 33244, 93367, 39555, 212514, 82942, 247964, 20982, 61164,
    224275, 83039, 253961, 218219, 142888, 155175, 131219, 145555, 116248, 154819, 31974, 179023,
    124193, 108805, 131161, 80582, 77199, 141364, 137243, 54296, 53298, 146089, 26499, 280450,
    41253, 229315, 191212, 171902, 156824, 76960, 50155, 137121, 181996, 102878, 110472, 3290,
    86824, 146744, 23032, 131209, 260760, 37280, 157838, 253980, 190600, 48820, 190733, 191241,
    124081, 23222, 278015, 131366, 91382, 54326, 120684, 152139, 49604, 146223, 154749, 175307,
    254014, 199781, 95332, 93602, 97009, 222749, 168494, 204853, 165858, 158313, 107808, 63204,
    61646, 205935, 242244, 131966, 4315, 91682, 13538, 152509, 108032, 112619, 246317, 61834,
    116715, 11597, 102180, 56040, 197626, 12918, 188386, 83890, 138865, 158838, 261253, 138304,
    241943, 54568, 75446, 163836, 141507, 11949, 32861, 240571, 11956, 199822, 54735, 254088,
    131622, 95361, 29759, 36960, 53774, 93124, 97149, 303777, 2607, 199606, 29854, 263806, 102971,
    207150, 147565, 54026, 212170, 199276, 48673, 12312, 129386, 237750, 136257, 30514, 48165,
    62506, 225032, 116656, 158421, 165874, 253562, 219509, 147232, 112479, 164005, 62796, 154144,
    63525, 41008, 112556, 12715, 294143, 48699, 87088, 141674, 51048, 13642, 30607, 32425, 81168,
    47817, 119266, 12881, 46497, 87165, 87386, 3069, 54207, 278173, 55651, 102203, 146202, 219624,
    29685, 11973, 132059, 228960, 179101, 214447, 72737, 2577, 55038, 119898, 163930, 12255,
    167334, 263462, 175337, 189964, 290738, 249193, 87305, 40766, 108966, 96552, 63364, 156983,
    242176, 75540, 40314, 229603, 5022, 242067, 79906, 280439, 204945, 156810, 265582, 73051,
    91746, 119288, 261699, 310122, 310137, 139168, 164131, 205168, 158988, 139309, 105649, 97934,
    266812, 87615, 181099, 307595, 186276, 197694, 258887, 64490, 310144, 296077, 75652, 14508,
    310166, 14524, 14531, 105891, 109640, 137451, 165906, 64707, 200286, 237157, 310185, 292904,
    14611, 5445, 274465, 137484, 304568, 278294, 164324, 139497, 310195, 310218, 290942, 23898,
    200480, 152955, 257976, 242560, 254511, 137549, 287677, 220147, 291991, 98792, 170035, 273965,
    250235, 132944, 34580, 31009, 310236, 269626, 92649, 148466, 125546, 66068, 248431, 190798,
    56147, 261987, 122687, 310251, 215048, 15401, 135504, 15432, 306015, 139792, 205393, 160284,
    246665, 139859, 302030, 229751, 310269, 226057, 181250, 34645, 56367, 84300, 176672, 242772,
    31089, 160396, 186790, 125697, 246703, 112916, 118808, 242827, 310286, 300752, 94878, 129033,
    262144, 263625, 310300, 307545, 133375, 43002, 246749, 179637, 240330]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [93193, 43078, 220366, 297949, 278462, 133421, 233440, 27981, 15668, 186935, 269813, 226268,
    299113, 281969, 303959, 235412, 236371, 129536, 141990, 136890, 78544, 222957, 195079, 238417,
    275801, 177166, 180823, 167575, 259911, 193398, 272781, 299412, 153219, 94036, 201274, 130132,
    43623, 136404, 92076, 67120, 67164, 277800, 250776, 88788, 140490, 129213, 43761, 257132,
    310316, 133793, 121034, 238533, 277446, 294912, 7052, 267326, 283806, 31182, 143369, 294644,
    113549, 273430, 275950, 43964, 160885, 164744, 248616, 265842, 273819, 89005, 94961, 279137,
    299787, 227293, 106700, 183122, 262744, 99116, 115161, 167762, 310325, 262845, 259197, 31526,
    165217, 298463, 217876, 282361, 18548, 310347, 196024, 297593, 58532, 18666, 18687, 188091,
    259225, 310355, 310372, 127757, 205774, 178376, 252381, 45208, 99630, 267871, 99632, 307658,
    107087, 310398, 183349, 178508, 310407, 239259, 202940, 285787, 192519, 74340, 178647, 251696,
    19585, 174659, 251712, 310418, 211838, 268470, 243832, 228786, 183460, 162860, 107271, 304228,
    196879, 196261, 308496, 310446, 153873, 295884, 289853, 28256, 102016, 272173, 267970, 192564,
    192591, 156348, 183555, 45662, 91118, 33182, 58912]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [204275, 94133, 207113, 47080, 25304, 20207, 51574, 32257, 75799, 39193, 27334, 59008, 55,
    32666, 27325, 76652, 91143, 266590, 95803, 198015, 38711, 230860, 213921, 207891, 25496,
    228176, 76939, 104427, 203207, 28336, 240406, 211171, 115977, 70409, 272309, 219212, 92336,
    223008, 280363, 45742, 168644, 85327, 59406, 93014, 118190, 33467, 70078, 217460, 189798,
    217204, 154356, 102573, 173660, 102374, 31773, 194186, 33271, 60469, 93403, 94600, 96205,
    96002, 104495, 145281, 128252, 79615, 49905, 35200, 116339, 92734, 197210, 35220, 33191,
    116212, 104600, 71212, 31915, 212095, 74826, 76955, 277479, 33692, 104636, 198522, 21200,
    60001, 3090, 48053, 118231, 35900, 82460, 1898, 9110, 102674, 203266, 194203, 77888, 204145,
    198960, 154893, 213485, 180628, 47373, 151593, 191443, 199109, 185948, 245983, 36575, 245987,
    9675, 60383, 145363, 1193, 171936, 59620, 70816, 253526, 77162, 82979, 120434, 166517, 74893,
    80846, 269288, 276054, 306265, 268326, 34065, 55855, 208460, 142690, 230482, 158011, 97123,
    102097, 37501, 48131, 146396, 100949, 46462, 25943, 29431, 102606, 60116, 110054, 47616, 1469,
    1478, 151186, 70704, 123111, 85582, 221590, 248668, 72450, 51342, 124010, 10914, 231995,
    37193, 222197, 2032, 75288, 151435, 310459, 29212, 61017, 119013, 131470, 104668, 212143,
    116957, 82496, 172434, 95344, 158229, 26769, 22570, 299147, 137006, 71150, 54773, 116546,
    54802, 224585, 112201, 212614, 185877, 184975, 136817, 105066, 3662, 112282, 3706, 199867,
    37435, 54966, 240816, 86537, 230499, 299022, 131513, 50230, 246126, 4092, 4107, 142921, 50244,
    97364, 50089, 50877, 129395, 117328, 72941, 124497, 193272, 237560, 172590, 132096, 146455,
    263218, 219696, 249911, 93250, 76048, 158815, 199893, 297614, 280540, 200069, 159048, 284626,
    159407, 108153, 268097, 290383, 181190, 169830, 148156, 297752, 310478, 128490, 303088,
    225924, 310487, 306866, 261153, 119350, 269754, 31107, 140151, 195016, 310505, 255795, 227366,
    310517, 244286, 293793, 310528, 69361, 310545, 156168, 184829, 303487, 19684]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8094]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8094]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31660, 28302, 25271, 58937, 204289, 51565, 75039, 154331, 32868, 91157, 28492, 51693, 156677,
    193233, 137993, 59106, 95894, 142211, 80568, 75141, 110276, 993, 222677, 52496, 60062, 80806,
    151795, 146047, 92329, 70193, 28507, 45746, 33295, 144181, 59748, 85554, 103119, 137167,
    96086, 85807, 211338, 97242, 46336, 12347, 97378, 158785, 253745, 125100, 310570, 310576,
    215107, 233457, 256845]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [28302, 165440, 25271, 51565, 32874, 28330, 108577, 28492, 51693, 116004, 52496, 91369, 45746,
    993, 168053, 80568, 191228, 93277, 141204, 222677, 91493, 59877, 52305, 194216, 157731, 60550,
    257674, 116825, 3750, 158785, 25658, 28507, 8515, 110276, 1504, 76001, 116165, 103119, 137167,
    207365, 96086, 136236, 197040, 85807, 26208, 48885, 167304, 97242, 12347, 4201, 137358,
    169421, 237876, 125100, 164157, 159153, 286603, 132388, 272508, 310570, 84153, 139480, 98508,
    303591, 190804, 293296, 66850, 288194]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [204275, 58937, 47080, 25304, 31660, 20207, 203143, 58993, 39193, 173473, 27334, 74690, 25380,
    204289, 35842, 91143, 76652, 25496, 38711, 230860, 95803, 228176, 76741, 35220, 168669,
    145160, 92329, 203207, 70193, 70409, 76939, 115977, 36408, 182, 92336, 240406, 180606, 85327,
    59406, 39374, 217460, 77104, 219212, 91157, 28477, 48457, 217204, 154356, 28336, 102573,
    156677, 142160, 144415, 95894, 145363, 96205, 144997, 142211, 96002, 145281, 47132, 35200,
    245983, 145662, 92734, 188945, 39627, 281587, 224137, 59997, 116212, 104600, 118231, 39538,
    144181, 82460, 85447, 9010, 39506, 60089, 277479, 137929, 166517, 118618, 213485, 36575,
    60001, 60469, 25951, 184470, 94600, 212095, 171936, 9126, 59748, 59620, 85367, 70704, 102745,
    77162, 60229, 75141, 50175, 204145, 242119, 198960, 146031, 245987, 9675, 60383, 30012, 9062,
    166501, 1486, 1193, 204622, 70816, 76955, 84837, 21438, 76852, 120640, 82979, 80806, 203266,
    84925, 258748, 248668, 223393, 96086, 77888, 34008, 216317, 144639, 141388, 77097, 211338,
    154899, 45852, 47373, 86259, 151593, 104668, 97123, 83647, 3689, 212636, 62291, 22621, 163980,
    100945, 172590, 147256, 310604, 80784, 81163, 93248, 33295, 27655, 102729, 31915, 110054,
    76141, 91356, 269122, 151795, 137167, 71244, 60870, 54267, 222197, 124068, 40060, 237512,
    116396, 75416, 268324, 157674, 221739, 129917, 36959, 31856, 22542, 11388, 22570, 104732,
    299147, 214422, 137006, 297697, 34130, 131500, 71150, 54773, 223683, 197217, 48916, 35718,
    199867, 54966, 240816, 86537, 222660, 93664, 93686, 48131, 97274, 87269, 46320, 236949, 46336,
    50230, 141611, 142921, 50244, 97360, 108991, 117328, 97378, 193270, 62641, 111806, 146455,
    93763, 166130, 152545, 237017, 62804, 11543, 102160, 155351, 124528, 76048, 282856, 36244,
    232625, 280540, 139335, 281655, 14315, 287144, 196418, 14438, 159438, 248650, 164314, 159630,
    290949, 169830, 310623, 174992, 250337, 303086, 137029, 181237, 225924, 245218, 306940, 88482,
    215107, 279667, 189420, 113313, 310638, 238446, 261115, 265770, 164662, 275044, 133695,
    245272, 282021, 140504, 92963, 255795, 162177, 293793, 310528, 167865, 108449, 178606, 153788,
    310653, 101544, 203047]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [8094]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27269, 198453, 33436, 35154, 33454, 69926, 39225, 123732, 70078, 8485, 52083, 92465, 25595,
    75039, 109831, 79243, 8463, 49572, 45744, 241808, 280363, 33191, 48053, 39776, 70743, 45728,
    59331, 121999, 29420, 93403, 100421, 35900, 151186, 52817, 52904, 28689, 228286, 33692,
    141266, 77918, 76210, 61279, 27860, 72777, 31797, 52595, 173768, 92486, 38873, 20909, 203246,
    175413, 163338, 230433, 10557, 116302, 108624, 222646, 122594, 259588, 166578, 214481, 81143,
    37695, 145869, 122192, 78321, 310576, 214058, 261153, 310666, 192190, 148554, 177187, 153247,
    264951, 221470, 288201]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [27269, 198453, 51565, 217034, 33454, 69926, 35154, 82739, 8485, 70078, 92306, 59106, 39225,
    33271, 75039, 79243, 8463, 120284, 95918, 241808, 39776, 76000, 51693, 85134, 33467, 29420,
    91308, 151186, 52904, 116150, 228286, 3275, 141266, 76210, 61279, 310459, 224373, 70057,
    45746, 59331, 121999, 110355, 29431, 52595, 173768, 38873, 224186, 50184, 138295, 29186,
    230433, 171977, 230997, 10557, 108624, 122594, 259588, 34262, 167243, 55273, 61758, 81143,
    112420, 37695, 156517, 86084, 105669, 65123, 310576, 262116, 261153, 148554, 177187, 282009,
    160630, 304174, 18583, 264951, 38666]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [94133, 207113, 32666, 55, 32257, 51565, 272309, 145178, 266590, 280363, 8485, 173660, 223008,
    213921, 59106, 75039, 33271, 102374, 48053, 154331, 70078, 33467, 116339, 93403, 51693, 28507,
    85134, 45742, 993, 35900, 123111, 157593, 27325, 49905, 45746, 33191, 71212, 21670, 222677,
    52595, 151186, 221590, 194203, 128252, 231995, 61279, 310459, 34065, 116546, 184975, 230482,
    105066, 37435, 131513, 129395, 185948, 193748, 297614, 125100, 310576, 164520, 128490, 310487,
    261153, 119350, 196635, 212800, 310517, 303487, 19684]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [58937, 47080, 28302, 31660, 51565, 203143, 58993, 173473, 74690, 204289, 154331, 95803, 92329,
    145160, 59106, 75039, 82739, 230860, 28492, 47132, 51693, 219212, 91157, 79627, 168669, 36408,
    249729, 28562, 156677, 182, 288394, 45746, 193233, 59406, 59331, 33467, 217460, 1025, 52403,
    222677, 33271, 263654, 245987, 21134, 212091, 96205, 59997, 52380, 100721, 116339, 144181,
    144997, 9364, 157593, 145281, 189850, 32746, 110355, 71212, 102729, 77024, 107482, 145363,
    76141, 22190, 39506, 27529, 181842, 50184, 146047, 109876, 85134, 174734, 168931, 213485,
    25951, 30012, 94600, 1478, 28879, 102745, 224186, 197210, 81955, 80568, 151795, 10914, 138295,
    211338, 224156, 168842, 27655, 85367, 48589, 103088, 116150, 82979, 80806, 276681, 103119,
    52258, 137167, 131136, 74885, 96086, 104636, 154085, 228382, 143064, 129939, 207089, 154899,
    213149, 158293, 49014, 49058, 37106, 184470, 168829, 154667, 21306, 252123, 60720, 198880,
    243976, 259506, 110875, 147484, 151593, 129970, 103164, 80902, 107804, 3740, 86537, 100931,
    212638, 121753, 131513, 152298, 199108, 193842, 97360, 129395, 81143, 112420, 13992, 120602,
    136358, 93773, 310604, 219696, 193748, 81163, 61815, 22095, 81191, 21670, 29431, 91356,
    120442, 145318, 51212, 46079, 249625, 157674, 221739, 116207, 96327, 118713, 11388, 218114,
    185856, 144221, 265397, 3689, 103216, 54966, 34262, 94690, 188488, 93664, 63261, 217177,
    97274, 55273, 205089, 46320, 78099, 96537, 203619, 46371, 152253, 268762, 147122, 111672,
    97378, 253745, 221788, 80009, 135479, 155054, 96734, 246396, 184540, 199732, 282856, 22861,
    231008, 22900, 96893, 146659, 4730, 63034, 75013, 4761, 186143, 125100, 200091, 139335, 14315,
    310677, 274365, 196418, 263279, 194568, 186417, 65025, 268097, 304559, 164314, 273565, 290922,
    310690, 14908, 301941, 310576, 132852, 176511, 139621, 306846, 276272, 251953, 268704, 263112,
    309522, 310708, 170257, 250337, 310721, 181237, 310739, 262116, 306903, 277386, 300782,
    189420, 310638, 88671, 248033, 67016, 220535, 265770, 43664, 148900, 282009, 267253, 275922,
    226471, 252937, 135601, 174391, 67347, 106581, 215851, 171291, 212800, 300107, 213256, 192405,
    221222, 262851, 212884, 243641, 284157, 202802, 107062, 108449, 196219, 178606, 150336,
    127918, 74391, 197928, 75750, 153913, 91070, 298652, 308119, 100096, 273942]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [204275, 25271, 94133, 20207, 27334, 32666, 45717, 32257, 266590, 38711, 213921, 55, 70193,
    76939, 28336, 28477, 102374, 115977, 223008, 100244, 85327, 280363, 184920, 25496, 70409,
    45742, 48053, 92734, 194186, 203207, 35220, 173660, 163140, 293024, 217204, 76652, 32874,
    142160, 116212, 213351, 96002, 60229, 242115, 28507, 95894, 168047, 70982, 77162, 137993,
    237480, 85554, 77888, 46022, 102573, 245983, 993, 33295, 154358, 59748, 85447, 123111, 76955,
    76852, 203266, 274033, 204159, 204980, 146031, 185948, 25658, 198522, 104600, 70867, 60116,
    35900, 1193, 171936, 82460, 151186, 59620, 70816, 84837, 21438, 145662, 277479, 166517,
    128252, 216317, 85807, 116957, 269054, 299147, 54773, 184975, 105066, 35718, 240816, 124370,
    55965, 158390, 46336, 108991, 100949, 111806, 172590, 72222, 152545, 80784, 93248, 76048,
    86103, 280530, 137380, 310487, 261153, 255795, 90613, 156168, 256845, 184829, 303487, 307429,
    203047]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [204275, 25271, 27334, 45717, 35154, 39182, 38711, 76741, 69926, 92306, 70193, 217034, 28336,
    79673, 76939, 81947, 77104, 107464, 145225, 85327, 184920, 240407, 28477, 222336, 115977,
    92734, 25496, 79243, 180606, 185623, 198785, 231806, 76652, 28507, 35200, 93292, 224137,
    116212, 120284, 104600, 85447, 77162, 95918, 102573, 142160, 245983, 21655, 173768, 217204,
    76000, 59748, 96002, 219267, 141298, 242115, 100653, 39225, 47139, 82776, 60001, 70867, 1193,
    171936, 82450, 59620, 38873, 84837, 76852, 203266, 277479, 213103, 141266, 216317, 54267,
    146031, 63144, 152545, 156517, 93248, 82761, 60469, 154358, 21438, 60229, 166517, 184947,
    70636, 71244, 219310, 50175, 138490, 29458, 3275, 204159, 76210, 204980, 130511, 171977,
    188442, 31856, 299147, 54773, 223687, 35718, 240816, 259588, 222660, 22586, 167243, 46336,
    141609, 184194, 168401, 61758, 72222, 80023, 97590, 86084, 155351, 124532, 76048, 280540,
    105669, 137380, 281653, 14438, 307934, 190042, 65123, 159630, 290949, 179528, 300693, 283743,
    309615, 242925, 261115, 195230, 246883, 92963, 310765, 255795, 268998, 264951, 122996, 153788,
    310653, 184829, 203047]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25271, 20205, 81897, 32666, 20161, 39182, 69934, 217034, 70193, 55, 35842, 118596, 31697,
    80368, 247, 28477, 107464, 74707, 188287, 35652, 94148, 173660, 130381, 184920, 36467, 93402,
    85447, 217491, 93292, 168047, 70982, 107505, 28507, 293024, 116212, 76000, 52559, 38912,
    241866, 95918, 231806, 77888, 50752, 224136, 33295, 80256, 21655, 59730, 84837, 230391, 96002,
    61183, 155167, 100653, 137277, 76652, 25658, 47139, 120284, 173768, 28634, 237480, 80284,
    70645, 71244, 138490, 29458, 3275, 54267, 75253, 61280, 157862, 188442, 120101, 168401,
    156517, 93248, 245045, 146640, 135388, 82776, 222336, 204622, 271056, 213541, 168385, 213103,
    109353, 46004, 258748, 194232, 146031, 54306, 171977, 104663, 120713, 269054, 299147, 166748,
    11417, 163452, 54773, 184975, 63144, 136966, 240816, 124697, 249415, 12194, 124370, 4042,
    141609, 304485, 40822, 249430, 97590, 86084, 13586, 41094, 158459, 121826, 306782, 280540,
    64696, 98184, 307934, 190042, 65123, 182479, 159630, 179528, 24050, 144252, 269760, 240351,
    233457, 153240, 261115, 195230, 246883, 198296, 264951, 115360, 307429, 107343, 293953, 58799,
    58802, 92281, 153951, 239334]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [51539, 69887, 25271, 94133, 32666, 38711, 266590, 217034, 118596, 20161, 69934, 55, 32874,
    188287, 247, 269, 39385, 193437, 130381, 25498, 222162, 100244, 35652, 173660, 273883, 304247,
    163140, 93402, 76652, 28336, 20765, 293024, 52559, 33255, 102573, 25658, 28507, 35900, 171936,
    76852, 168047, 70982, 107505, 171859, 46022, 152186, 70409, 8436, 245969, 59620, 9388, 47741,
    110161, 28799, 85554, 109353, 128252, 70645, 203431, 131479, 269320, 135388, 20384, 224136,
    1898, 21438, 230391, 166517, 9270, 83399, 258748, 61183, 29458, 80846, 155167, 77888, 231995,
    146023, 61294, 85807, 54306, 110616, 158222, 184975, 112229, 124370, 172590, 266750, 72292,
    155351, 245045, 253395, 108062, 13586, 76073, 121826, 232530, 287541, 206698, 257189, 56074,
    199887, 197151, 176457, 304601, 66479, 298942, 269760, 156172, 256845, 107343, 150637, 100200,
    69862]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [47080, 25271, 94133, 28302, 51565, 20322, 203143, 75799, 32257, 32666, 55, 76652, 38713,
    213921, 25498, 266590, 95803, 32874, 28336, 75039, 259, 76939, 70409, 150913, 732, 28570,
    130381, 36408, 993, 28372, 102374, 48456, 28492, 100244, 280363, 196960, 193437, 273883,
    223008, 59406, 293024, 198015, 45746, 93014, 204529, 33467, 163140, 123603, 39385, 173660,
    60469, 137993, 237480, 25658, 141204, 79615, 71212, 48053, 93402, 96201, 76017, 180616,
    224186, 51693, 28507, 198522, 20384, 33191, 213351, 222677, 116150, 52305, 277692, 104600,
    60001, 100721, 212095, 52293, 80568, 8436, 21200, 145363, 1469, 1898, 197210, 277479, 9270,
    82492, 278055, 61294, 85134, 60104, 21670, 35900, 171936, 9388, 102674, 48589, 84818, 47741,
    27529, 120434, 203266, 75088, 128252, 74885, 72505, 46022, 151593, 33271, 110276, 245969,
    3100, 102606, 205877, 92806, 59620, 91493, 85568, 76955, 76852, 107505, 116165, 166517,
    252123, 77888, 104636, 10914, 276054, 26208, 206702, 269320, 102729, 151186, 70816, 123111,
    46217, 168829, 21438, 168047, 174734, 145318, 131144, 83399, 80846, 231995, 86217, 107536,
    131479, 157674, 102887, 116957, 55855, 103168, 218124, 230482, 204813, 3658, 112282, 54950,
    158293, 55965, 152333, 100949, 158785, 199669, 249911, 155351, 257282, 4423, 55480, 224971,
    121826, 252514, 54135, 257189, 4730, 9675, 60116, 70982, 103119, 155130, 1759, 96086, 155167,
    51188, 92835, 85807, 119013, 214302, 230901, 212143, 158222, 179249, 172434, 94674, 204768,
    185857, 71150, 80898, 224585, 112201, 212614, 184975, 289047, 223687, 136817, 105066, 116589,
    48885, 3673, 79981, 167304, 48908, 3689, 86489, 124697, 182175, 97242, 37501, 124370, 47785,
    48131, 2729, 232420, 63850, 183758, 22635, 203619, 246126, 50999, 97364, 50089, 50877, 158415,
    96619, 124511, 62641, 172590, 137358, 263211, 62718, 172622, 49058, 219696, 81163, 246396,
    184540, 86103, 13586, 76073, 232530, 41801, 56074, 272282, 54210, 5166, 152739, 4761, 290572,
    297614, 125100, 280530, 159048, 200091, 216509, 286603, 191597, 263987, 310771, 310570,
    310799, 65045, 84153, 268097, 98508, 176373, 184685, 310576, 109235, 303591, 194709, 304601,
    174181, 251953, 191946, 299693, 310708, 273904, 133199, 164520, 164538, 310487, 37949, 119318,
    298942, 125927, 233457, 31107, 300782, 226279, 66850, 195101, 28086, 231110, 212367, 197327,
    310800, 228592, 126469, 310827, 95590, 244286, 297464, 310844, 108449, 156168, 19415, 210841,
    256845, 288194, 203047, 288227, 150637, 310858, 100096, 239903, 69862]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [51539, 69887, 49888, 207113, 20207, 91143, 94362, 203156, 165440, 219212, 231905, 249729,
    85327, 230860, 8537, 104427, 74707, 51903, 104141, 168644, 685, 115977, 145270, 192628, 93277,
    70078, 35220, 94600, 217204, 32408, 107482, 203207, 36575, 145453, 82460, 52496, 198894,
    158229, 86045, 277354, 192758, 39596, 1504, 25943, 70752, 9062, 96054, 59877, 93551, 157731,
    116825, 204980, 154893, 110929, 85972, 208460, 82504, 95344, 124276, 299139, 138023, 116546,
    86031, 208523, 86537, 102097, 91678, 93250, 22889, 12860, 3054, 237876, 284626, 180673,
    235342, 306903, 306917, 255795, 230116, 212990, 310528, 178835]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [31660, 207113, 45717, 20207, 204289, 91143, 91157, 231905, 219212, 249729, 240406, 85327,
    116212, 194186, 217460, 230860, 207891, 288621, 217204, 154331, 45742, 35220, 156677, 94600,
    203207, 59106, 70078, 115977, 36575, 25951, 70704, 92734, 181842, 80806, 107482, 269288,
    185948, 52403, 9316, 82460, 52496, 110161, 145281, 151795, 75141, 198880, 35200, 39596, 9062,
    1478, 76141, 28799, 194197, 192751, 204980, 2032, 91550, 110929, 85972, 299139, 54773, 116546,
    35718, 54966, 240816, 86537, 91678, 121753, 197653, 97378, 253745, 105329, 80009, 13992,
    193748, 93248, 76048, 61815, 22861, 231008, 22889, 55595, 81191, 230961, 284626, 231031,
    194568, 256987, 98874, 303088, 235342, 261153, 306903, 255795, 303487, 273942]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [51539, 69887, 203156, 20161, 94362, 91157, 249729, 74707, 188287, 118596, 8537, 59370, 32408,
    35652, 51903, 685, 52559, 59106, 222162, 33251, 107482, 100418, 145453, 9364, 181842, 230860,
    102573, 109876, 59331, 1025, 25951, 52496, 168778, 96054, 22190, 171859, 28799, 273753,
    145281, 52258, 198880, 157899, 203431, 224136, 9316, 145602, 1124, 76141, 39506, 230391,
    151795, 192751, 189052, 116825, 230739, 112229, 86031, 86045, 54966, 253745, 13992, 193748,
    96804, 108062, 61815, 37106, 54188, 81191, 208635, 230961, 63034, 22137, 75013, 301941,
    212800, 210878, 234673, 273942, 74510]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [204280, 51539, 69887, 20161, 91143, 138011, 157515, 165440, 92372, 94362, 74707, 8537, 190549,
    109927, 198485, 189152, 35652, 104427, 32706, 51903, 118596, 52559, 93277, 59331, 273753,
    203207, 192758, 21695, 82240, 52496, 230391, 9364, 277346, 59106, 224136, 1025, 1124, 145453,
    168778, 96054, 93551, 288975, 109424, 171880, 192751, 85972, 138023, 86031, 86045, 237645,
    281603, 112514, 193748, 284626, 190070, 169994, 180673, 183229, 212990, 310528, 309747,
    234673]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [92299, 32209, 47949, 47100, 74690, 27334, 20332, 173473, 230860, 35121, 70019, 47132, 20402,
    70193, 75039, 107442, 79183, 25405, 141176, 301, 25595, 217034, 33216, 38852, 26304, 51716,
    217460, 79243, 50801, 8463, 25919, 95821, 81947, 482, 240407, 28477, 20653, 109831, 104155,
    39225, 50760, 145225, 136219, 184920, 39374, 249729, 28570, 154012, 32340, 130983, 8915,
    25665, 185658, 129304, 9082, 122022, 263654, 108760, 198572, 48355, 82832, 138142, 240059,
    94148, 130477, 154564, 156677, 196912, 30012, 204135, 52878, 120284, 33295, 245987, 9519,
    52380, 48474, 76000, 76141, 204622, 71697, 116212, 102729, 95918, 228286, 91308, 52595, 96205,
    22190, 33989, 257649, 142661, 50833, 184947, 110355, 173768, 76960, 52778, 156699, 185640,
    276357, 48104, 145281, 21655, 21670, 39776, 91356, 102745, 116120, 26378, 231806, 184470,
    71056, 85516, 110054, 48457, 145544, 52859, 60159, 80806, 70492, 151068, 52403, 116777, 48520,
    70835, 77024, 100383, 181842, 231962, 95988, 797, 235887, 107525, 95726, 79275, 75114, 39649,
    8964, 85617, 103088, 85432, 94507, 163324, 168287, 110313, 85447, 144997, 145373, 101680,
    38877, 96002, 138490, 96086, 175413, 100653, 54267, 146031, 265550, 27778, 50053, 141378,
    171977, 122492, 281366, 33733, 154739, 188442, 254014, 224257, 71244, 131136, 96209, 216275,
    141500, 304503, 110482, 143064, 129939, 253961, 10370, 77097, 211338, 116396, 197070, 173925,
    54389, 22364, 206793, 190602, 54568, 224240, 157862, 191241, 191212, 75416, 96164, 224373,
    221739, 175307, 54637, 163535, 21153, 137167, 219310, 141298, 258748, 151344, 141266, 61280,
    163338, 54316, 131209, 91550, 120684, 224297, 1837, 145830, 116461, 266608, 278117, 110521,
    121727, 137095, 119127, 80638, 111241, 30193, 71443, 111257, 111284, 107589, 26227, 196928,
    86259, 54613, 128278, 102812, 36899, 31847, 129917, 107763, 22542, 103164, 36149, 71150,
    86459, 94690, 212540, 137269, 124484, 35277, 111107, 269056, 4233, 108991, 167356, 2853,
    81143, 112420, 297720, 169473, 84925, 60743, 207089, 198081, 110666, 124604, 188288, 2237,
    71377, 30093, 174873, 271451, 40137, 4863, 235037, 229276, 182101, 11197, 61512, 11241,
    122520, 77264, 10619, 157674, 261596, 11866, 119166, 118713, 11388, 163413, 104732, 94231,
    84992, 219638, 307468, 102912, 63144, 141561, 93136, 41313, 87221, 2549, 3662, 3675, 163650,
    107804, 248355, 240816, 259588, 12194, 93664, 232402, 63244, 96493, 141609, 199108, 131527,
    47793, 117300, 213709, 242067, 63918, 4345, 224868, 222381, 33924, 222462, 169128, 310604,
    81163, 96804, 37095, 87088, 158469, 286273, 11587, 13642, 152678, 144716, 37784, 46497,
    217687, 81191, 146640, 63034, 96285, 4772, 85849, 110720, 74770, 235010, 96942, 199792,
    138587, 37364, 297697, 163607, 185856, 129183, 122594, 97149, 197217, 111494, 103216, 3740,
    165862, 197946, 212638, 86561, 237806, 253549, 22586, 12255, 217177, 248826, 147565, 124404,
    167243, 97274, 138945, 166096, 93748, 87020, 46320, 107678, 166578, 236949, 46336, 23514,
    48969, 218009, 61632, 304485, 62459, 49003, 40294, 107977, 13962, 40314, 111672, 165547,
    131978, 193490, 102158, 188506, 130811, 237697, 221788, 62718, 72984, 120586, 12582, 154401,
    145869, 86668, 97590, 237009, 249901, 86084, 34382, 193748, 93248, 112619, 213630, 231008,
    141662, 167264, 265582, 116709, 96859, 111205, 37134, 163784, 87378, 107744, 146659, 12929,
    31856, 124313, 158295, 86537, 53919, 48957, 205089, 151615, 214481, 12312, 23546]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [87305, 62388, 37598, 109474, 249430, 72222, 13992, 252747, 152505, 49086, 156525, 183775,
    36045, 96734, 154422, 246167, 93535, 51087, 12899, 62990, 278173, 152739, 4761, 305958,
    132137, 218611, 109020, 253571, 34457, 280540, 310872, 93905, 97952, 271327, 137380, 139335,
    281653, 41862, 231031, 14315, 310881, 196418, 263279, 5276, 5295, 165906, 310901, 249448,
    310915, 182457, 254299, 305280, 296515, 241051, 214888, 225539, 42163, 108696, 264094, 164314,
    232914, 264112, 310216, 273565, 159630, 152955, 176416, 225704, 310940, 310946, 306825,
    307809, 179528, 304965, 310623, 310576, 169971, 287667, 220147, 301774, 203730, 170018, 91930,
    159998, 310960, 106515, 144252, 268704, 66070, 66097, 299693, 172910, 117470, 174979, 261997,
    15401, 15460, 303086, 250359, 310991, 160256, 181237, 174272, 139792, 142637, 245218, 143966,
    160284, 289952, 246665, 56266, 281845, 217734, 242752, 84300, 119310, 143302, 221951, 250440,
    286688, 242825, 300752, 233407, 192993, 310993, 277386, 220316, 85071, 236308, 311022, 276830,
    307003, 281945, 6315, 229862, 194174, 113159, 176839, 6607, 276901, 311028, 311053, 189420,
    310638, 220381, 177056, 24396, 307012, 264366, 207553, 215311, 28035, 164640, 292757, 311070,
    311076, 271358, 242925, 263501, 92049, 226324, 311088, 235625, 261115, 195230, 43691, 249032,
    311111, 277800, 297140, 276951, 160630, 280003, 203925, 265477, 282071, 261033, 121865,
    113503, 265786, 121034, 311135, 294912, 174362, 275922, 76426, 149124, 295830, 94957, 143378,
    241212, 252937, 294505, 174391, 228592, 279137, 201511, 252694, 303194, 170725, 170736,
    177409, 197351, 290014, 281521, 260054, 161183, 307116, 251099, 182818, 301714, 247156,
    136172, 89253, 195444, 259393, 137703, 238726, 195498, 233849, 226758, 310009, 311151, 67878,
    161397, 140757, 67931, 7380, 16949, 7453, 311156, 177546, 287965, 17094, 136716, 311182,
    78744, 245286, 294049, 311190, 226989, 155896, 177603, 44404, 123692, 119521, 128723, 130227,
    7868, 221067, 130869, 302649, 149520, 221094, 305719, 121931, 195835, 187831, 212018, 301395,
    311214, 227100, 149731, 153542, 262655, 134613, 223322, 171074, 34839, 177815, 184355, 289640,
    310765, 101250, 101882, 292426, 103821, 294801, 18093, 287039, 106712, 115140, 171360, 134857,
    278928, 162177, 311216, 90587, 95602, 58459, 271882, 68955, 262881, 227438, 212884, 259039,
    264951, 311234, 281288, 311260, 211784, 162535, 78875, 119688, 213972, 78924, 106931, 234451,
    134956, 101388, 311274, 217892, 222572, 45091, 162580, 210747, 290266, 106992, 118908, 299595,
    307381, 115360, 290273, 265074, 180077, 311280, 311310, 307658, 107070, 287501, 69389, 222141,
    115496, 39113, 307785, 299660, 285779, 178606, 311321, 171628, 258707, 307429, 285828, 178713,
    302572, 271801, 216196, 115644, 58676, 211868, 228047, 253245, 289853, 272173, 79107, 150609,
    288226, 58785, 295150, 308119, 183549, 153951, 156354, 183581, 185569, 100200]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [81883, 204275, 203130, 25304, 31660, 28286, 198453, 58937, 69934, 35154, 38711, 39182, 39193,
    27269, 32233, 203143, 70008, 76652, 35842, 25380, 123732, 8278, 33436, 92306, 27429, 204289,
    219212, 109800, 92329, 48329, 33454, 76741, 91157, 95803, 70057, 45744, 8571, 339, 82889,
    79673, 59221, 36389, 36408, 76728, 253518, 51879, 182, 20570, 59406, 28524, 47418, 77104,
    35200, 121999, 85327, 76120, 82979, 468, 110293, 33191, 76102, 138160, 47139, 28656, 241808,
    110212, 79615, 29420, 52904, 241242, 940, 203266, 28654, 142160, 59811, 21344, 9126, 116250,
    39506, 85458, 77162, 163222, 77001, 70517, 36575, 59997, 47215, 60469, 166501, 71083, 1486,
    31944, 31832, 158188, 142888, 54296, 146077, 155175, 224137, 247964, 198715, 70780, 94600,
    75066, 52913, 71695, 35639, 82450, 107503, 59748, 85367, 52338, 28879, 77045, 80491, 151328,
    29458, 3275, 204145, 76210, 198960, 138295, 53272, 196393, 131247, 143796, 271277, 51212,
    157838, 230997, 27655, 60383, 9062, 31907, 33244, 85529, 1193, 52756, 84837, 277479, 27488,
    151795, 61164, 31974, 50175, 223393, 60870, 86824, 197040, 213485, 230433, 241363, 219564,
    40561, 151593, 146961, 171902, 75446, 108624, 97009, 54773, 35718, 30337, 249413, 172548,
    72125, 225032, 79906, 62577, 136344, 76048, 1283, 20982, 39538, 39555, 223824, 28887, 9198,
    120640, 191155, 50155, 96292, 145974, 191310, 259559, 45852, 10557, 48826, 268324, 27860,
    116302, 36959, 289024, 71537, 223683, 53774, 222646, 2490, 93124, 97123, 48916, 185898, 72767,
    222660, 63204, 62291, 152224, 217961, 189964, 152253, 129386, 152298, 97360, 62506, 131966,
    191409, 172590, 37695, 147256, 40994, 152545, 62804, 124532, 199732, 282856, 167383, 181099,
    64488, 78321, 241459, 108127, 289152, 42361, 14908, 169830, 154216, 233083, 176457, 173627,
    186630, 56147, 56161, 306015, 267073, 252871, 300734, 306940, 88482, 129033, 262144, 197787,
    307545, 43002, 291079, 140107, 299727, 215107, 242904, 279667, 113313, 148554, 238446, 177187,
    180823, 215313, 265314, 265770, 233621, 133695, 292151, 201327, 223041, 253322, 307564,
    202370, 227318, 167762, 298463, 304174, 215929, 18583, 39072, 107087, 307405, 108472, 121358,
    210975, 304228]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32697, 123592, 25496, 76939, 75897, 228176, 59273, 9052, 52083, 180592, 115977, 60001, 28442,
    144415, 92465, 9406, 156422, 39627, 39742, 8485, 245983, 84889, 49572, 219267, 203246, 272345,
    146089, 27457, 8681, 9675, 154788, 31797, 26069, 70816, 145555, 52817, 21438, 33670, 33692,
    137243, 37280, 46117, 107808, 100945, 102573, 95826, 92486, 52639, 9564, 269122, 77918, 23305,
    240571, 11956, 54799, 12336, 142921, 184194, 280439, 152413, 208316, 147232, 112479, 147664,
    108032, 72292, 156484, 122192, 184623, 209144, 56177, 214058, 129525, 297052, 246703, 261153,
    139927, 235412, 279130, 259911, 153247, 270707, 298292, 106856, 175133, 227471, 108449,
    221470, 107332]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [81895, 39165, 79159, 8264, 28319, 25496, 115799, 223952, 75897, 9052, 28333, 76939, 80368,
    51649, 197987, 168655, 20726, 214142, 27471, 33517, 234, 74707, 228308, 219267, 203246, 70263,
    92465, 60001, 145528, 26069, 49572, 224210, 85601, 272345, 75565, 185595, 75055, 31797, 59620,
    9564, 191003, 109358, 77918, 120084, 10711, 184072, 169318, 54799, 37424, 124702, 107906,
    147664, 72292, 139054, 240847, 98783, 192050, 235412, 279130, 92045, 153247, 305798, 156154,
    150255]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47080, 81897, 39165, 79159, 8264, 28319, 58993, 51565, 58985, 168655, 80368, 214142, 51649,
    51693, 51981, 92465, 197987, 60057, 203246, 271214, 234, 70263, 28732, 9364, 272345, 10711,
    28333, 185595, 27457, 95826, 224156, 75055, 22958, 59620, 191003, 33670, 109358, 77918,
    137243, 184072, 169318, 3745, 63260, 107906, 168401, 295603, 224950, 147664, 64400, 240847,
    300641, 98783, 273297, 156154, 311334, 150255]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47080, 81897, 51565, 123592, 109876, 58993, 25496, 197987, 80368, 214142, 36358, 76939, 8426,
    120427, 59273, 144415, 39742, 60001, 84889, 219267, 156422, 178961, 80582, 51693, 27457,
    222336, 245983, 154788, 28732, 70816, 74885, 272345, 46117, 107808, 95826, 85134, 8681, 31797,
    59730, 76852, 269122, 224186, 191003, 276681, 137243, 37280, 10711, 240571, 254088, 265397,
    3689, 34262, 63261, 163930, 249193, 203619, 280439, 168401, 147664, 108032, 72292, 156484,
    122192, 249222, 307934, 190042, 281796, 246703, 235412, 311356, 270707, 108449, 156154,
    197928]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [204275, 28303, 79159, 25304, 39165, 25234, 31660, 35114, 58937, 81895, 198453, 35870, 115799,
    69934, 28319, 35154, 39182, 35842, 47594, 39193, 51565, 76652, 28333, 8264, 51649, 76741,
    27269, 219212, 123740, 124, 197987, 58985, 70263, 45744, 92329, 48329, 92306, 70057, 33454,
    85134, 185595, 59261, 79308, 120304, 80368, 26069, 154025, 8571, 76120, 234, 79673, 168655,
    95698, 92465, 110375, 36389, 35200, 20570, 59347, 20726, 218173, 100263, 71695, 107503, 59730,
    33517, 253518, 51981, 33191, 85091, 59162, 82220, 85327, 52913, 36342, 74707, 47139, 142160,
    21244, 39506, 203266, 45925, 92486, 52610, 52338, 84837, 940, 189863, 59942, 22231, 173876,
    59221, 224137, 79331, 102899, 22958, 71083, 59620, 85367, 168829, 52904, 60057, 271214, 46017,
    168936, 54296, 120084, 230997, 40561, 72125, 172590, 29420, 27655, 155081, 1283, 118231,
    100608, 52817, 77162, 85601, 277479, 203246, 163260, 60285, 256868, 80491, 27488, 151328,
    269262, 119855, 197040, 53221, 77064, 213485, 191310, 146077, 128288, 131233, 143804, 2358,
    3541, 11209, 224343, 186029, 86865, 116302, 289024, 71537, 188340, 2826, 236190, 179160,
    75565, 36575, 25951, 75055, 165707, 217204, 191155, 36712, 35957, 109358, 91527, 60699, 31974,
    141318, 108900, 77918, 77213, 173913, 191071, 138345, 71428, 11179, 173964, 53583, 63084,
    241363, 45852, 10557, 41232, 40580, 230269, 100684, 213583, 54773, 54800, 223687, 222646,
    86903, 48873, 232384, 37424, 246102, 72767, 100925, 237649, 63260, 152224, 3970, 30509, 33882,
    83192, 107906, 129386, 138715, 97360, 12430, 22708, 131966, 62577, 81098, 132085, 124770,
    199332, 244830, 175734, 40994, 11519, 224950, 152545, 97573, 62804, 63525, 139054, 139580,
    300641, 303584, 176457, 173627, 287692, 98783, 88441, 88482, 6273, 140107, 299727, 121855,
    15902, 279130, 140263, 153229, 197152, 265314, 292151, 201327, 188657, 296303, 81593, 304450,
    216701, 283866, 235481, 57283, 262478, 275250, 211582, 307298, 270578, 101212, 307564, 181663,
    239078, 230624, 178282, 241302, 275871, 218452, 227755, 302554, 156154, 311334, 150255]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [203130, 8340, 130966, 27471, 468, 223952, 36408, 339, 28657, 241808, 145528, 116045, 9626,
    20282, 182, 76939, 109786, 118512, 70127, 60469, 75066, 82450, 52639, 52756, 21181, 272345,
    236563, 151593, 54799, 40823, 178983, 59997, 33244, 94600, 28879, 240112, 163245, 9839, 28654,
    61164, 71730, 221707, 142888, 179218, 259559, 63059, 219564, 181928, 171902, 208093, 135444,
    101806, 206144, 72875, 208316, 122189, 302038, 291079, 155723, 181333, 183349]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [8143, 203130, 58961, 58950, 25525, 130966, 20205, 8340, 27471, 32447, 28418, 223952, 145689,
    142199, 241808, 52639, 116045, 9626, 104535, 109786, 118512, 32709, 28657, 163174, 52756,
    75957, 21181, 79954, 236563, 54799, 182, 339, 217492, 207703, 145528, 52719, 82450, 52507,
    163301, 9839, 28654, 71730, 272345, 63059, 181928, 192808, 208093, 118763, 135444, 239482,
    104775, 206144, 21973, 204945, 62662, 122189, 125246, 204395, 155723, 255127, 278835]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [81883, 20118, 58961, 58950, 80364, 25525, 25475, 58993, 8278, 36408, 207712, 51693, 20205,
    33271, 20161, 204289, 269247, 203143, 206323, 32709, 223952, 8947, 52507, 9364, 221707,
    206144, 39481, 145689, 163301, 100530, 192808, 22467, 142715, 131884, 49014, 21973, 125246,
    262144, 204395, 67000, 155723, 88755, 133733, 19077]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [81883, 203130, 92699, 25525, 58993, 51693, 8278, 130966, 20205, 33271, 36408, 207712, 339,
    20282, 29458, 203143, 204289, 52639, 104535, 70517, 182, 59997, 33244, 94600, 75066, 82450,
    28879, 163301, 9364, 33670, 221707, 137243, 171902, 214422, 2607, 49014, 72875, 122189,
    237836, 125246, 262144, 155723, 304228]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81883, 204275, 39165, 79159, 81897, 35870, 25234, 20205, 69934, 35154, 28319, 39182, 58985,
    80364, 92699, 47159, 51565, 136959, 25525, 47594, 203143, 76741, 20161, 33436, 197987, 8278,
    58993, 204289, 51649, 85134, 207890, 35842, 92306, 185595, 118185, 80368, 36408, 214142,
    168655, 47977, 51693, 8695, 234, 74707, 198530, 248226, 33271, 51981, 93292, 100263, 35200,
    79862, 51867, 28333, 59261, 47139, 82776, 222336, 50791, 207712, 33191, 93002, 82979, 76797,
    213103, 95131, 59698, 59580, 107503, 52902, 163301, 76874, 60057, 33670, 151054, 92400, 79331,
    45925, 205879, 28732, 71695, 76120, 59730, 85367, 100608, 145689, 9364, 60216, 203266, 109358,
    36875, 47401, 80256, 9960, 1283, 35639, 70966, 207809, 191155, 9766, 246203, 269247, 102043,
    39978, 131288, 22467, 48723, 29420, 224156, 70867, 76841, 52719, 26069, 52913, 92486, 31832,
    269262, 75191, 22231, 223393, 311373, 29458, 311379, 77213, 52975, 152012, 230978, 241363,
    51212, 224335, 121459, 169014, 123152, 224343, 186029, 40561, 146242, 116302, 171902, 156972,
    168856, 55836, 54762, 54775, 112305, 107906, 138715, 120762, 2826, 141641, 263211, 41064,
    12732, 22056, 185975, 224137, 27655, 9218, 155081, 39581, 1439, 165707, 217206, 154801, 85588,
    9010, 168829, 9194, 197011, 218253, 151328, 108900, 168896, 145974, 82491, 77064, 146077,
    110875, 120084, 131233, 122446, 10557, 100530, 41232, 306265, 29050, 40580, 217281, 175313,
    120713, 93627, 100684, 213583, 289024, 142715, 169318, 135886, 193838, 222646, 188340, 41375,
    102945, 63260, 122475, 131880, 3944, 118359, 30509, 194330, 13928, 219477, 78181, 13423,
    77638, 63345, 257750, 49014, 13446, 12430, 163967, 21995, 236190, 249921, 12513, 219502,
    76317, 104866, 260497, 175734, 311395, 62806, 124549, 152596, 87344, 254100, 145935, 204196,
    40383, 237836, 64248, 167383, 311416, 169670, 141828, 244611, 98079, 125246, 240847, 194577,
    108677, 14908, 237215, 98616, 220101, 300649, 176457, 98783, 42571, 296223, 88458, 262129,
    262144, 193017, 121851, 311436, 142495, 140263, 67000, 195163, 292151, 277814, 254978, 130153,
    126310, 270588, 273929, 212800, 215884, 270615, 157394, 44951, 181663, 239078, 230624, 304187,
    178282, 122996, 275871, 79573, 74271, 299633, 156154, 311334, 150255, 153788, 310643, 273367,
    307451, 297514]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [115799, 39193, 25304, 28286, 25514, 25380, 70008, 25475, 8264, 130966, 70057, 20570, 219212,
    95826, 82194, 33454, 45744, 92329, 85327, 104535, 182, 115891, 33517, 59997, 71083, 80491,
    173876, 35651, 94600, 110375, 271056, 85601, 224186, 940, 189853, 185798, 129378, 172639,
    102606, 85529, 20982, 212514, 39506, 168936, 191310, 206389, 86209, 263766, 268324, 34074,
    86865, 166570, 116207, 199789, 71537, 117008, 83647, 103275, 237729, 72125, 83192, 97360,
    179160, 298629, 160486, 252588, 46850]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20118, 28303, 115799, 25304, 31660, 58950, 28343, 58961, 8264, 25475, 123740, 206323, 219212,
    20570, 35651, 45744, 82220, 52507, 92329, 70057, 59131, 39481, 85601, 48329, 203228, 115891,
    21244, 118231, 21554, 96054, 221707, 248100, 172639, 33454, 32709, 207703, 33517, 230684,
    52610, 59620, 1367, 39506, 203246, 52206, 185745, 252215, 191310, 104232, 192808, 72673,
    111327, 97167, 172111, 72127, 83192, 199124, 124801, 41487, 309994, 204395, 157121, 153229,
    134928, 19077]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20118, 28303, 198450, 31660, 138012, 25475, 154532, 206323, 118950, 20570, 70134, 82220,
    248628, 39481, 92329, 45744, 59131, 123779, 85601, 25661, 94171, 207703, 142160, 21244,
    142672, 52648, 21554, 96054, 80469, 224186, 9784, 52206, 311444, 29168, 221707, 61597, 29799,
    172639, 32709, 203228, 100721, 230684, 8943, 59620, 212514, 116800, 203305, 271056, 257439,
    104232, 240232, 192808, 72673, 111327, 97167, 3621, 103275, 232246, 4054, 206440, 77666,
    147632, 307573, 64427, 91819, 257837, 309994, 311462, 155712, 46850, 134928, 115353, 27179,
    19077, 212293, 270937]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20118, 28286, 70008, 25380, 28343, 25475, 206323, 27325, 20570, 145234, 70134, 182, 95826,
    248628, 104535, 28492, 92329, 236045, 94171, 203228, 93402, 52206, 168936, 59131, 115891,
    207703, 33244, 52648, 102835, 21554, 96054, 181884, 80469, 271056, 229243, 224186, 207992,
    932, 80284, 288254, 4054, 100721, 102606, 85529, 8943, 110375, 20982, 173693, 9784, 49604,
    240232, 104663, 61597, 111327, 83178, 237820, 185798, 236151, 175787, 129378, 137960, 295603,
    2901, 298629, 219523, 188531, 257837, 311472, 104306, 309994, 153229, 46850, 115353]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [81883, 47080, 203130, 81897, 28286, 20205, 69934, 35154, 32233, 39182, 20161, 51565, 203143,
    70008, 8278, 51649, 51693, 69982, 58993, 25380, 219212, 35842, 197987, 92306, 107464, 92329,
    204289, 76741, 31697, 91157, 74707, 288394, 130381, 269024, 59221, 85134, 163153, 104425,
    36408, 82776, 168655, 74797, 80368, 95826, 214142, 59501, 244409, 182, 224156, 76102, 222677,
    79627, 205879, 47418, 93292, 9960, 28732, 82979, 59261, 59997, 33244, 28879, 47139, 222336,
    20982, 1478, 59730, 27529, 940, 82660, 52338, 212514, 39506, 9364, 224186, 213541, 104535,
    47215, 26061, 25691, 85367, 84837, 173693, 174734, 31832, 33670, 81955, 247964, 85529, 39555,
    144181, 107503, 154801, 163222, 213103, 218219, 142888, 86209, 224343, 151593, 156972, 102606,
    94600, 35639, 9010, 168829, 60720, 213485, 120084, 51212, 49604, 3610, 76317, 27655, 9218,
    50141, 168072, 108900, 252123, 311373, 29458, 3275, 224275, 110472, 138295, 137243, 219335,
    286541, 110875, 131233, 224335, 249625, 171902, 54773, 228960, 265397, 277299, 83647, 2577,
    232388, 249415, 93494, 175787, 129378, 97360, 168401, 287185, 83271, 120602, 260497, 298629,
    166124, 104905, 22056, 145935, 219523, 61815, 61834, 73051, 54207, 4714, 135388, 151795,
    204661, 268324, 10711, 116207, 199789, 75446, 120713, 129970, 199527, 131622, 169318, 80902,
    36960, 223687, 222646, 77295, 48916, 34262, 72767, 100931, 91653, 166777, 37501, 199254,
    53944, 48641, 152224, 249193, 203619, 194330, 48165, 49016, 156983, 107948, 225032, 104829,
    137960, 131966, 104856, 219502, 135479, 306343, 26973, 40994, 311395, 147664, 130017, 245045,
    254100, 124817, 282856, 246317, 41094, 118369, 30607, 96893, 83890, 119084, 188531, 237836,
    311495, 291436, 139309, 64400, 274275, 257837, 101157, 249222, 307934, 165575, 190042, 65025,
    194577, 301887, 278296, 194604, 65123, 14785, 311509, 14908, 300641, 73325, 98783, 194718,
    98862, 266947, 279627, 240853, 296223, 42789, 56422, 140012, 262129, 262144, 283743, 235826,
    88611, 180823, 260545, 311528, 88671, 246883, 259986, 113525, 284734, 226508, 273430, 43964,
    135601, 155826, 67466, 56889, 126492, 106581, 252588, 171291, 181358, 212800, 300107, 262744,
    103889, 162226, 238981, 297654, 31526, 285739, 219093, 99265, 234394, 298455, 39072, 243641,
    251546, 311536, 122996, 127757, 39100, 45199, 265118, 156154, 153788, 74340, 101544, 282512,
    307451, 295884, 81843, 153913, 293953, 150601, 135254, 25187, 128167, 115753, 45654, 33182]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [204275, 25304, 31660, 58937, 39193, 38711, 33436, 27429, 8426, 123592, 339, 95803, 48329,
    27457, 70057, 109876, 59106, 59406, 76652, 82739, 35200, 85327, 36358, 77104, 241808, 110293,
    29431, 52904, 120427, 121999, 154788, 39742, 53285, 109798, 76728, 468, 142160, 21134, 84889,
    241236, 224137, 9062, 93367, 71083, 82450, 52756, 156422, 185623, 120442, 77045, 277479, 1730,
    204159, 83039, 54296, 53272, 152012, 157838, 23104, 72737, 35718, 107808, 112440, 76048,
    51879, 31907, 1193, 100602, 116250, 77162, 224210, 203266, 27488, 31974, 50155, 50175, 172150,
    223393, 60870, 80582, 216317, 310459, 230433, 260760, 241363, 37280, 10557, 116302, 230744,
    240571, 303777, 185898, 63261, 163930, 175337, 62506, 61758, 152545, 124532, 199732, 64488,
    176457, 173627, 112916, 307545, 43002, 300782, 235412, 148554, 292151, 107087, 108472, 310653,
    210975, 304228, 197928, 203047]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [204275, 79159, 39165, 31660, 25304, 58937, 25234, 39193, 33436, 58985, 25514, 248628, 339,
    95803, 70057, 76652, 234, 85327, 48329, 51981, 52904, 28333, 77104, 142160, 269247, 27457,
    33454, 35200, 22958, 33271, 224137, 33191, 29420, 71083, 207712, 52758, 60057, 79862, 109358,
    246203, 269262, 204159, 54296, 254032, 23104, 22467, 76048, 76728, 198530, 31907, 75055,
    217204, 59698, 82450, 116250, 70966, 76874, 77162, 207809, 277479, 31974, 50175, 223393,
    240140, 268306, 191310, 152012, 143804, 46079, 173989, 71537, 72125, 78181, 107906, 62506,
    236190, 263211, 112440, 175734, 62806, 124532, 199732, 167383, 169670, 240847, 305996, 176457,
    42571, 195163, 292151, 270578, 310653, 210975]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [204275, 79159, 39165, 25234, 80364, 47159, 136959, 33436, 58985, 248628, 236045, 28492, 234,
    59101, 59106, 20949, 33271, 51867, 35200, 51981, 28333, 70134, 1439, 52902, 76874, 79862,
    1120, 93402, 207712, 145689, 230391, 80284, 288254, 246203, 269247, 230978, 104663, 198530,
    224137, 48723, 85588, 21554, 163301, 70982, 271056, 60057, 207992, 75191, 102043, 72661,
    22467, 97074, 78181, 109876, 80256, 70867, 1283, 52719, 59698, 156422, 207809, 20917, 203266,
    197011, 218249, 269262, 223393, 145974, 240140, 268306, 52975, 121459, 29050, 116302, 23222,
    230744, 234957, 193838, 131880, 236151, 107906, 279308, 249921, 2901, 263211, 175734, 152596,
    87344, 12743, 98079, 240847, 311472, 104306, 108677, 257605, 176457, 193017, 195163, 311566,
    254978, 270588, 273929, 300236, 269216, 311577, 275871, 311595, 310643, 156193, 74391, 197928]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25271, 39165, 28302, 25234, 27435, 123592, 236045, 27457, 48329, 8426, 79231, 59106, 82739,
    248628, 36467, 339, 8498, 198530, 1124, 21134, 28492, 51879, 110293, 70134, 77104, 184410,
    59797, 241236, 38912, 217491, 120427, 468, 1025, 28887, 207992, 33271, 32746, 51981, 224136,
    71212, 93367, 93402, 156422, 80284, 39742, 109876, 80256, 29431, 71083, 59698, 52758, 21554,
    230391, 70982, 241866, 288254, 206353, 246203, 124193, 80582, 96348, 83039, 157838, 97074,
    76048, 13586, 63695, 100721, 207712, 116250, 154827, 271056, 120442, 60057, 168385, 218249,
    50155, 91382, 268306, 154085, 86824, 254032, 152139, 104663, 23222, 191251, 23298, 63737,
    240571, 13230, 303777, 237728, 103316, 175337, 221762, 136257, 62506, 116658, 61758, 2901,
    263211, 97520, 105373, 223463, 12743, 199732, 51048, 158459, 27646, 230961, 4730, 261699,
    186276, 64488, 225397, 311472, 304568, 182479, 305996, 235278, 112916, 254978, 257132, 160885,
    215851, 45208, 267871, 311595, 74391, 171658, 197928, 102016, 192564, 234796, 58802]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [28286, 25234, 81897, 69934, 198450, 39182, 27325, 20322, 228160, 28492, 51693, 35842, 92699,
    20254, 304, 36342, 38852, 26304, 70134, 59101, 28477, 82776, 50760, 26019, 33271, 59221,
    74707, 8406, 20949, 107464, 31697, 198530, 168655, 100263, 240082, 248628, 74797, 59318,
    93292, 240059, 94154, 20726, 8915, 130381, 222336, 80368, 28520, 51981, 39262, 39321, 20829,
    21134, 28732, 1120, 82851, 96078, 245987, 9218, 205877, 25691, 52403, 59597, 85617, 212514,
    154801, 25951, 70443, 9194, 1663, 189018, 116105, 243874, 240495, 47987, 8943, 59715, 207992,
    20917, 21033, 213549, 137929, 38912, 82660, 168385, 181828, 85432, 39837, 30022, 33340, 52227,
    184468, 93402, 145544, 21554, 96002, 60057, 224186, 80284, 277492, 79655, 33670, 76797,
    151068, 230391, 95988, 120442, 77005, 256870, 145281, 1592, 84818, 52441, 75946, 100721,
    165707, 107525, 70574, 27521, 229243, 33989, 168072, 102745, 271056, 96205, 77024, 85529,
    197011, 60699, 60707, 173726, 104614, 60576, 76194, 131288, 34008, 175419, 53478, 174875,
    138345, 123889, 229276, 172030, 124635, 228346, 289012, 120026, 120101, 23240, 54627, 246203,
    141318, 96209, 269247, 269262, 100467, 169202, 26441, 151823, 60754, 232085, 102878, 173738,
    131406, 83456, 100653, 269344, 276054, 137243, 199457, 265509, 146824, 169243, 288982, 110720,
    235733, 61073, 30093, 53514, 121723, 61988, 246360, 241943, 169014, 11241, 190733, 45861,
    157862, 10689, 120290, 171902, 254014, 23222, 180782, 128278, 288716, 191251, 168856, 46117,
    182042, 108900, 60720, 249275, 26449, 29458, 4828, 3275, 2018, 50184, 40011, 147471, 146031,
    147484, 116845, 131219, 91546, 48121, 71377, 189217, 245905, 111284, 224240, 23199, 229315,
    86862, 54613, 23298, 228422, 232388, 55003, 124744, 199276, 30481, 219113, 254068, 62447,
    29900, 304485, 137269, 242176, 135470, 21995, 63386, 249921, 62718, 311614, 104193, 83311,
    154196, 121654, 51048, 155374, 104946, 3027, 4651, 146640, 124850, 218689, 35302, 110472,
    129939, 144464, 219335, 144107, 224297, 212125, 165853, 29591, 75439, 138410, 231497, 163452,
    307468, 135886, 11426, 137340, 86038, 144526, 62176, 303770, 83619, 3673, 199606, 41375,
    212540, 249415, 232406, 21961, 53946, 46128, 197643, 105192, 221762, 33870, 22621, 236151,
    232246, 214395, 197662, 40758, 121528, 117264, 131667, 129013, 61632, 49016, 107948, 2826,
    26870, 50258, 79906, 205935, 2853, 102158, 104856, 263211, 120602, 120613, 62756, 156517,
    168883, 96745, 105376, 152596, 245495, 147336, 96804, 41519, 141662, 83341, 306286, 169490,
    4422, 158459, 224965, 11568, 121826, 118369, 77747, 11597, 75007, 146622, 269320, 119288,
    93836, 135501, 119080, 55724, 26163, 253963, 248278, 72589, 110875, 248799, 191208, 26740,
    119152, 11897, 175451, 103168, 169318, 184189, 3587, 122592, 93136, 197946, 100931, 194257,
    33853, 93494, 62292, 103316, 107678, 183759, 48673, 166588, 107906, 137261, 22658, 62457,
    235005, 131978, 46406, 111169, 188506, 2901, 298629, 105373, 163749, 27948, 208593, 37732,
    145935, 13586, 22070, 94730, 120836, 62990, 136236, 168166, 120713, 71512, 297697, 172068,
    95361, 36968, 102942, 229384, 222646, 63144, 212638, 191344, 107868, 80762, 40936, 62645,
    107729, 266452, 154422, 48699, 96901, 248572, 4714, 188531, 252285, 272414, 305142, 64205,
    296037, 30761, 142361, 219755, 64248, 129645, 109045, 125121, 82703, 141792, 299813, 64400,
    105684, 14236, 105698, 304341, 164202, 257837, 208906, 142603, 33032, 101157, 14491]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [200259, 311624, 132394, 5319, 225397, 105914, 307934, 311642, 257861, 283384, 64967, 311654,
    311673, 311683, 147869, 108153, 254299, 194577, 311710, 287512, 290369, 301010, 311712, 65123,
    104306, 311743, 14785, 311517, 290164, 5595, 291734, 5701, 200431, 301909, 98535, 125317,
    125349, 167522, 200480, 242542, 248016, 223179, 301941, 182517, 273410, 220109, 300649,
    301131, 257940, 311744, 65580, 42488, 98783, 237346, 148345, 102486, 194718, 203730, 170018,
    311773, 92653, 143696, 42660, 101868, 311783, 207259, 172888, 300732, 118800, 194892, 309994,
    6313, 311805, 240351, 236344, 66653, 280873, 186986, 193037, 291112, 136890, 280916, 289358,
    233551, 311817, 160514, 187067, 238432, 113361, 113382, 213404, 140298, 166344, 254892,
    148774, 264408, 193127, 297789, 195163, 92045, 195177, 263501, 311831, 263293, 265314, 250687,
    67070, 292096, 260696, 292120, 263599, 262275, 160630, 140490, 204505, 286021, 249051, 308205,
    250875, 254978, 261033, 170607, 259929, 130153, 16219, 286462, 164710, 67234, 292780, 121011,
    121034, 88892, 133810, 56808, 294912, 275922, 209819, 240874, 67383, 273819, 137860, 302905,
    67466, 126492, 113733, 136986, 188657, 278559, 299438, 236507, 161183, 174472, 161241, 231630,
    252494, 161279, 57204, 311840, 226758, 122263, 119428, 122877, 140783, 279176, 260613, 187526,
    273655, 89499, 211596, 190180, 255157, 311858, 306106, 311877, 281069, 311890, 281078, 273020,
    262527, 260129, 215584, 128703, 288466, 114469, 311905, 140864, 311925, 7592, 35378, 311950,
    179778, 277182, 121111, 311965, 291589, 239738, 273071, 234049, 167070, 7728, 74046, 44404,
    201835, 300281, 256808, 311977, 234100, 74060, 311997, 312006, 187787, 262599, 153495, 173224,
    227033, 155921, 312026, 279969, 306644, 90033, 17521, 294222, 234174, 265186, 303285, 304103,
    253024, 228742, 177815, 312038, 143713, 227184, 308375, 68449, 266270, 273212, 215747, 90238,
    301626, 303336, 17734, 50644, 270588, 312061, 178007, 281263, 210383, 119954, 273243, 94084,
    243485, 234335, 171291, 212800, 115106, 215884, 299802, 106700, 171360, 167739, 127356,
    167750, 259273, 185272, 309371, 215913, 18505, 312072, 262897, 243600, 68972, 298817, 181403,
    213826, 251566, 99397, 44951, 99417, 248052, 35412, 99461, 306154, 136942, 69145, 150147,
    127676, 181455, 306592, 178316, 81743, 244719, 118908, 299593, 122996, 312091, 115353, 216085,
    39100, 245335, 311280, 291283, 107070, 251600, 251624, 123039, 293850, 312110, 230218, 178489,
    234637, 181488, 118927, 294964, 308472, 227884, 270937, 222915, 153819, 101564, 312121,
    307429, 108506, 74391, 306218, 301582, 304229, 150451, 91003, 188910, 221507, 107303, 285019,
    104083, 94122, 31617, 312139, 196282, 312155, 19817, 299242, 118506, 102030, 81843, 312163,
    285896, 79107, 38683, 297667, 58799, 165389, 47037, 156370, 239334, 272271, 115753, 150753,
    33182, 284578]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [81883, 92299, 20120, 39165, 28302, 51565, 20161, 20205, 80364, 224027, 173473, 39192, 203143,
    182, 204289, 301, 141176, 59106, 58993, 8278, 197987, 247, 217034, 47132, 31790, 8463, 95826,
    263654, 59501, 184920, 288394, 36467, 75039, 293038, 25525, 85134, 102374, 36408, 175139,
    253913, 39374, 156677, 168687, 236920, 198616, 79627, 8426, 20362, 52864, 91157, 20653, 25919,
    217491, 109876, 120367, 52380, 156824, 9960, 47416, 30012, 70982, 932, 81955, 8787, 48723,
    92400, 102355, 102729, 52584, 71697, 203389, 174734, 197210, 80222, 48104, 51911, 110355,
    247964, 29427, 9364, 145072, 797, 82979, 31832, 52206, 288254, 231806, 311373, 100491, 207712,
    173693, 213103, 131136, 168382, 31985, 138295, 156972, 80256, 50141, 60157, 241824, 252123,
    100448, 101710, 96098, 143064, 221715, 230978, 155249, 104663, 152223, 63850, 30514, 40822,
    61815, 37106, 107744, 27655, 75055, 48474, 1543, 25959, 92486, 154827, 276357, 151795, 218249,
    61183, 124193, 51337, 228888, 171977, 83527, 72661, 71473, 102812, 77295, 3662, 37532, 248826,
    101732, 55273, 179121, 62388, 13423, 256058, 129386, 141609, 225034, 111107, 242077, 168401,
    224868, 144579, 112420, 76317, 294135, 231008, 73051, 54188, 81191, 83890, 30625, 158757,
    135388, 26288, 224136, 224156, 142845, 212091, 173768, 26069, 76141, 22190, 28749, 216310,
    40026, 1786, 173827, 119005, 21949, 224343, 124081, 240248, 118713, 11973, 97074, 144221,
    228960, 265397, 13230, 303777, 103216, 248355, 32051, 94690, 188488, 237728, 199254, 147565,
    48957, 205089, 152224, 111047, 151615, 236949, 111595, 193808, 12303, 54051, 219477, 78181,
    50115, 111672, 279308, 137960, 83805, 222381, 33924, 222462, 154116, 81143, 13992, 219508,
    169128, 108032, 138808, 245045, 22056, 246167, 282856, 87088, 55442, 111205, 207023, 27646,
    272282, 230961, 237836, 272436, 280540, 261803, 258887, 143269, 14508, 5276, 14524, 98184,
    132599, 190042, 65025, 274465, 287603, 301887, 304559, 159548, 256451, 220001, 312178, 264094,
    205288, 274550, 14908, 152955, 73343, 310623, 291989, 266947, 312204, 170164, 268704, 298071,
    279627, 56422, 295620, 259881, 312215, 254794, 166332, 164640, 292757, 261115, 16099, 311566,
    257132, 16241, 279137, 252694, 303194, 193155, 157394, 215994, 188117, 262964, 45064, 106931,
    58639, 109324, 181485, 312235, 81780, 302847, 127757, 290273, 265074, 128907, 311595, 162852,
    302572, 107343, 115644, 253245, 153913, 293936, 192564, 171727, 234792, 234835, 100200]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [51539, 69887, 32233, 20186, 27435, 25271, 123592, 47100, 47970, 32746, 32658, 249729, 92329,
    47080, 32340, 168047, 120427, 25658, 240923, 156422, 224210, 51649, 39225, 59797, 70019,
    20402, 222162, 184410, 52338, 85447, 39742, 138490, 154892, 94507, 59997, 76102, 204622,
    59730, 91493, 28879, 28887, 21306, 91382, 71771, 155167, 168931, 81163, 112589, 116709, 54207,
    63691, 51879, 178983, 47215, 71212, 1025, 60469, 163324, 3100, 70900, 94600, 8964, 204143,
    95726, 137167, 219310, 80582, 54267, 61280, 146202, 146921, 49604, 54552, 33733, 175307,
    163357, 63737, 31856, 184975, 253562, 72222, 135479, 32994, 310604, 104905, 172628, 97646,
    108062, 41094, 4476, 30607, 4570, 46525, 138865, 4761, 311495, 14315, 144252, 80065, 125778,
    88671, 43623, 264508, 311135, 160885, 282512, 180229, 271801, 216196, 135254, 271025, 303499,
    45654, 297558]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [49888, 92306, 32233, 74690, 35154, 47100, 25475, 234, 204100, 79183, 20402, 35200, 362, 31674,
    207890, 51962, 145225, 145234, 79585, 32340, 51649, 28371, 39239, 103088, 52174, 185595,
    32756, 59997, 145689, 52902, 156422, 70019, 51867, 47139, 178983, 47215, 232074, 80469, 80806,
    116120, 230860, 39225, 94507, 9519, 26061, 102606, 204622, 48520, 163301, 70835, 253950,
    49604, 70276, 203228, 116212, 32780, 70900, 59730, 100365, 207809, 95726, 156699, 9784, 39742,
    224257, 219310, 258748, 75191, 138490, 82491, 241363, 146242, 81163, 265582, 116709, 62849,
    93814, 21670, 163324, 145373, 8964, 204143, 28879, 59860, 48424, 10848, 96086, 268306, 54267,
    11040, 146077, 206793, 306265, 54552, 54560, 151579, 22467, 31856, 83586, 240144, 165862,
    218487, 285322, 217177, 131880, 48641, 167243, 4054, 175787, 147574, 111657, 249823, 40314,
    62677, 135479, 104870, 310604, 203446, 104905, 12732, 87344, 104936, 169473, 142573, 61834,
    41094, 46173, 63695, 311495, 93905, 98079, 240847, 225539, 306825, 296223, 312255, 221951,
    235816, 215311, 253305, 226324, 207276, 45091, 212439, 311536, 300236, 180077, 265118, 271801,
    135254, 45662]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [36314, 79157, 32658, 20186, 144386, 45685, 45726, 47100, 207890, 153973, 25475, 79183, 35870,
    35200, 25558, 549, 185595, 145143, 32746, 39239, 92440, 118950, 32756, 47724, 28371, 508,
    116120, 9784, 52279, 94171, 45746, 150839, 1423, 47139, 203228, 223963, 178983, 32780, 71212,
    70947, 91493, 39742, 29151, 54267, 156732, 22467, 80646, 97646, 21670, 38778, 3100, 204622,
    96054, 28588, 77129, 1562, 21433, 191155, 145319, 48424, 156929, 131572, 146921, 206793,
    128268, 169007, 151579, 45909, 119916, 167243, 147574, 50870, 249823, 158096, 147632, 14014,
    104870, 12657, 203446, 265582, 72338, 63695, 54213, 55681, 130647, 296223, 312255, 235816,
    128540, 300808, 287846, 215311, 140504, 128573, 311135, 7085, 212439, 270893, 218950, 300236,
    74263, 267860, 312267, 289811, 271025, 303499, 297558]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [36314, 69887, 51539, 136948, 32233, 123592, 45685, 47970, 20186, 32666, 20216, 153973, 47080,
    76652, 39239, 38713, 32746, 32756, 240923, 633, 223963, 192689, 9784, 70947, 28799, 39742,
    110989, 49656, 35870, 118950, 120427, 71212, 60469, 1423, 3100, 85367, 91493, 128327, 131572,
    146202, 62026, 10757, 199014, 158222, 135479, 71584, 172628, 184634, 3068, 138865, 55681,
    22137, 153219, 191073, 140504, 6972, 312267, 180229, 289811]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [81883, 92293, 79157, 39165, 51565, 20161, 35154, 20205, 47100, 80364, 203143, 25475, 232,
    204289, 35870, 28371, 362, 144386, 92306, 206323, 58993, 25525, 28333, 79183, 47139, 51649,
    197987, 45744, 8463, 70019, 217034, 35200, 207890, 145143, 94171, 75039, 85134, 184920, 51867,
    207703, 214142, 203228, 39374, 118950, 185595, 253913, 120002, 549, 79627, 120367, 203305,
    95131, 52595, 204622, 59261, 184401, 9519, 70867, 71697, 1562, 145689, 93002, 21003, 38728,
    213103, 8787, 116212, 207712, 52902, 103088, 52206, 39742, 48104, 48424, 32756, 110355, 80256,
    52380, 142672, 76141, 138238, 116120, 92440, 48723, 32780, 9322, 52719, 75055, 230684, 92486,
    287523, 9784, 121739, 231806, 108817, 9960, 52913, 59730, 163301, 9364, 70835, 797, 80469,
    60157, 59860, 173693, 31832, 141378, 10557, 186029, 156972, 95821, 47215, 92400, 21670, 91308,
    173768, 59680, 48474, 107503, 102835, 38877, 8964, 85588, 96054, 207809, 82979, 191155,
    156699, 218253, 258738, 216275, 311373, 82491, 171977, 263744, 230978, 241361, 121459, 104232,
    146242, 265582, 70276, 27655, 22958, 52937, 28588, 100608, 116800, 77129, 224257, 219310,
    151328, 185745, 75191, 240140, 268306, 54267, 204661, 156929, 80638, 128268, 123152, 224343,
    154739, 46102, 152223, 22467, 268551, 11333, 100684, 199510, 53798, 37562, 248826, 117203,
    167243, 2758, 191386, 78181, 111657, 50870, 111672, 83781, 62677, 158096, 104866, 12657,
    11536, 108032, 81163, 111969, 142573, 41094, 62853, 93814, 56054, 37784, 37832, 63695, 30652,
    224156, 76962, 28749, 102043, 22231, 96086, 22241, 31985, 79873, 265550, 26499, 40479, 122446,
    306265, 231828, 240232, 40580, 45909, 146303, 163594, 142713, 63121, 117009, 82625, 188340,
    165862, 112305, 169396, 218487, 102945, 237820, 163921, 53918, 131884, 166096, 93748, 87020,
    4054, 13423, 147574, 141609, 51173, 249823, 213709, 129395, 168401, 167356, 141641, 222381,
    33924, 222462, 120586, 12566, 14014, 76317, 169128, 97590, 235588, 158135, 203446, 12732,
    22056, 203463, 40383, 87088, 231008, 46173, 12829, 72338, 175828, 46497, 55681, 135388,
    257014, 289893, 93905, 278241, 91819, 98079, 125246, 5276, 190042, 51499, 220001, 176338,
    14908, 193880, 307809, 15090, 285270, 286114, 296223, 42922, 254682, 235816, 312272, 215311,
    67000, 253305, 148893, 226326, 16161, 265477, 121865, 126310, 257132, 312299, 241212, 272891,
    126442, 312318, 312327, 273929, 292426, 99130, 202417, 312341, 207276, 157394, 215994, 183310,
    134928, 234451, 178291, 45166, 81780, 300236, 269216, 27179, 285760, 24963, 74271, 69389,
    180102, 302554, 256263, 282420, 45385, 153788, 310643, 127891, 156193, 312353, 49396, 271801,
    312370, 135212, 253245, 189704, 247905, 45662]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28302, 20120, 49888, 182, 20402, 141176, 301, 59131, 95826, 236920, 249743, 58985, 8278,
    102374, 51962, 145225, 145234, 198616, 79585, 248226, 47132, 32340, 47724, 81955, 173473,
    230860, 28656, 100365, 288254, 293038, 47401, 33244, 76874, 131136, 178983, 26061, 217206,
    52648, 48520, 197210, 932, 276357, 72661, 151579, 205089, 3970, 63345, 138732, 112420, 41470,
    109876, 20653, 36408, 247964, 145373, 102606, 1439, 91356, 50141, 52878, 190617, 145974,
    29050, 104663, 10756, 261596, 55836, 31847, 118713, 97074, 77295, 3662, 103216, 248355,
    285322, 12255, 276740, 101818, 23514, 194330, 120762, 12430, 137960, 236190, 224868, 12513,
    147632, 260497, 23670, 81191, 107744, 280540, 240847, 225539, 256451, 221951, 286688, 42807,
    259881, 142495, 311566, 282071, 45091, 212439, 106992, 127757, 295884, 309114]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [28303, 20118, 240042, 31660, 49888, 32254, 69940, 59131, 28319, 118185, 142160, 51962, 58985,
    8478, 52213, 32312, 39481, 32340, 230860, 175137, 248226, 203331, 205987, 25661, 32709,
    123779, 100365, 20653, 59148, 156677, 1367, 70966, 60216, 33454, 47401, 145373, 52648, 48520,
    218654, 276357, 311444, 104184, 199572, 3970, 63345, 112420, 110375, 85367, 52878, 156841,
    76874, 80808, 145974, 72673, 10756, 230915, 111327, 93627, 29799, 248355, 285322, 101818,
    122475, 194330, 257750, 120762, 12430, 138732, 236190, 224868, 147632, 249430, 12582, 224950,
    62806, 40365, 124549, 188383, 204196, 208369, 300458, 312395, 296515, 225539, 310697, 237215,
    273581, 298177, 142495, 282071, 295766, 134956, 234489, 45091, 212293]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [0, 28303, 78, 69940, 27248, 206553, 32254, 58985, 277977, 28319, 45726, 25558, 8478, 39481,
    231914, 203331, 59239, 118185, 51911, 49910, 59131, 175139, 145223, 21433, 20886, 406, 79831,
    47401, 1367, 77151, 76874, 101710, 104184, 199572, 248837, 208369, 141215, 59148, 223963,
    142845, 25959, 156841, 80808, 145947, 61183, 216310, 120084, 80893, 97074, 29799, 166231,
    81017, 55412, 63345, 257750, 12430, 138732, 147632, 204196, 211972, 300458, 186299, 307724,
    200405, 237215, 312402, 235273, 42807, 15866, 309587, 7085]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [36314, 28302, 20120, 39192, 69940, 20186, 27248, 45685, 45726, 236920, 95826, 198616, 25558,
    102374, 145223, 80222, 205987, 29151, 81955, 52279, 47132, 51911, 508, 223963, 197210, 288254,
    182, 406, 45771, 1423, 156824, 52864, 932, 151579, 20653, 293038, 150839, 224136, 142845,
    247964, 102355, 70947, 156841, 145319, 276357, 216310, 131572, 169007, 72661, 199572, 119916,
    256056, 40822, 279308, 147632, 112420, 207728, 55442, 232586, 54188, 12950, 128532, 15866,
    300808, 309587, 311566, 311135, 7085, 279137, 127757, 267860, 128188]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8085]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8085]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [69887, 51539, 47949, 25271, 47080, 20161, 27335, 20322, 25316, 123592, 32666, 198476, 76652,
    28492, 8198, 228160, 35121, 107442, 154025, 51685, 25405, 247, 59106, 82739, 269, 75039,
    150906, 26019, 102374, 95803, 27435, 28507, 35652, 51879, 118596, 95487, 25658, 188287,
    293024, 47970, 36467, 213531, 59370, 32746, 104159, 33467, 95699, 28716, 130381, 240923,
    39262, 236920, 136641, 1177, 71212, 1025, 60469, 93402, 52859, 1124, 9364, 60157, 70574,
    50827, 174734, 27529, 277692, 33251, 47416, 168047, 70982, 224210, 28799, 27541, 36713,
    224136, 100721, 35900, 203369, 168829, 230391, 52559, 283441, 110276, 70900, 212091, 52778,
    9198, 171859, 39742, 48104, 52584, 47425, 70443, 91356, 129098, 102613, 273753, 80485, 21670,
    3100, 205877, 9433, 102729, 46217, 22190, 70602, 60104, 249172, 154788, 39581, 71056, 91493,
    9540, 1592, 247956, 29427, 155085, 222677, 204135, 154827, 151795, 124580, 172150, 80582,
    26449, 76194, 60943, 183680, 168931, 77199, 154085, 228888, 40011, 286541, 151452, 60617,
    37280, 119005, 253980, 40550, 232118, 131446, 131470, 157674, 221743, 10757, 268347, 248808,
    199822, 199544, 104986, 172068, 144221, 3658, 3673, 244002, 303777, 193748, 245045, 143760,
    131144, 61183, 168382, 218689, 179023, 274033, 131406, 204714, 155167, 1762, 128327, 40026,
    118579, 1786, 91428, 207389, 174856, 173913, 174873, 260732, 36863, 173846, 129141, 172022,
    22454, 289012, 86280, 152186, 230901, 180782, 54637, 163527, 199789, 265552, 179249, 172434,
    213583, 166748, 54735, 158522, 53844, 204813, 242050, 136966, 91653, 232406, 112420, 63477,
    199669, 199684, 49058, 138808, 112589, 22838, 51048, 49656, 73051, 206698, 54188, 146640,
    63701, 156824, 33763, 61886, 72433, 71771, 124193, 83039, 269289, 41202, 229491, 61342, 94515,
    50003, 84954, 2418, 136752, 26208, 72661, 21949, 190733, 154749, 47383, 288716, 166573, 75437,
    63737, 119152, 141507, 118713, 163452, 175633, 223687, 117048, 93124, 62176, 93136, 101786,
    188488, 62292, 13531, 253562, 120602, 259314, 32994, 97520, 93773, 147232, 266452, 37693,
    87059, 152532, 310604, 97565, 62796, 102457, 146509, 172628, 22056, 294135, 61815, 2917,
    231008, 13586, 232188, 141672, 13625, 121826, 11587, 30607, 287541, 235098, 23690, 132029,
    87165, 138865, 230961, 4730, 63034, 55724, 22137, 75013, 83387, 26207, 10123, 2290, 235037,
    212569, 11197, 137094, 163836, 199527, 29770, 163471, 224593, 184975, 80025, 41064, 97646,
    108062, 282856, 93531, 55442, 4476, 22876, 129463, 119288, 46525, 112714, 12937, 259162,
    199887, 252285, 175844, 165900, 312431, 87425, 297614, 237899, 208744, 312435, 218639, 310872,
    125135, 64306, 291440, 143217, 159048, 281401, 186249, 87643, 105729, 312459, 143245, 49676,
    87768, 142394, 109074, 94779, 208875, 312472, 208906, 216530, 291706, 223207, 106300, 73343,
    312488, 304991, 310576, 302627, 190743, 312511, 268599, 246548, 287677, 172772, 225797,
    203749, 141876, 304601, 272566, 250239, 106435, 88014, 174181, 271958, 176571, 5927, 92653,
    42647, 233250, 249654, 283677, 130320, 244935, 273904, 312512, 303118, 190831, 56281, 281845,
    88327, 139859, 73611, 305398, 285454, 312542, 125697, 6030, 298071, 296742, 312550, 66479,
    6196, 307499, 287778, 294148, 298942, 312560, 43002, 269760, 193616, 56478, 43061, 43078,
    297949, 6313, 311805, 297785, 136404, 312590, 222021, 292096, 261115, 133705, 295354, 133732,
    126229, 120988, 249051, 250875, 67234, 311121, 133810, 259986, 226508, 43964, 288449]
private theorem eq56c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [247073, 160885, 129220, 265842, 273817, 137860, 209833, 117720, 136986, 95558, 76432, 260054,
    307108, 16553, 312599, 57011, 177447, 270065, 76466, 296305, 67632, 89162, 236418, 312623,
    183939, 270139, 75722, 300326, 275238, 311840, 279790, 305600, 82714, 239721, 134182, 312624,
    57318, 16822, 130201, 209967, 277102, 258981, 295172, 57384, 221080, 312644, 283336, 312659,
    266563, 312683, 288044, 136542, 262655, 44620, 134635, 31359, 258478, 202344, 294783, 312061,
    178007, 270602, 115064, 162003, 282280, 312700, 252594, 288093, 253793, 74221, 259453, 259273,
    243561, 272068, 270680, 212969, 162310, 31526, 285739, 18477, 58476, 312711, 212884, 244286,
    312723, 18604, 297448, 127629, 156172, 192519, 90895, 210851, 180148, 234673, 162834, 234693,
    99951, 171658, 162860, 285828, 107343, 51405, 107369, 267949, 50733, 102016, 312161, 45535,
    79107, 192564, 58810, 69789, 183531, 183548, 247905, 118124, 239334, 185569, 216222, 239350,
    303499, 74510]
private theorem eq56c450 : m56c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [204280, 28302, 94133, 94362, 55, 58945, 266590, 47100, 109876, 70127, 47608, 32257, 38713,
    74707, 76673, 8426, 120427, 8278, 141204, 33271, 8359, 150793, 203143, 51716, 136948, 228180,
    143008, 32706, 100244, 51903, 8537, 173660, 31682, 59178, 190549, 59055, 59331, 48391, 36358,
    184410, 9819, 79231, 25919, 116150, 151058, 222162, 52148, 75946, 198485, 189152, 48355,
    21003, 217126, 277492, 110347, 130966, 32874, 28336, 95952, 235873, 104523, 228217, 59273,
    168669, 154779, 60411, 75114, 35957, 35668, 71097, 110315, 52338, 82240, 9143, 168778, 71697,
    21438, 28932, 192758, 60001, 21344, 168842, 92806, 71083, 223824, 145453, 151224, 1638, 85568,
    818, 47741, 82023, 163324, 145602, 49527, 70830, 8964, 32788, 95266, 3114, 61164, 50155,
    83397, 131366, 86824, 138295, 131209, 130549, 110763, 146133, 151527, 4863, 276714, 37241,
    40166, 41641, 212143, 102887, 75446, 11949, 96994, 219624, 103168, 142276, 112229, 217312,
    86031, 77295, 303771, 158264, 53829, 112268, 79981, 54950, 182175, 102945, 124370, 55965,
    137358, 266750, 172622, 155351, 151772, 178983, 142845, 80258, 9316, 76841, 60116, 96201,
    100418, 9121, 1898, 100602, 28887, 52864, 96078, 28749, 224256, 93551, 246201, 252123, 91384,
    83434, 60755, 288975, 243976, 96086, 10095, 171880, 104636, 46022, 231995, 197085, 85807,
    131219, 110616, 50065, 206749, 168166, 261087, 287099, 271246, 77496, 205049, 110897, 224309,
    130567, 80596, 72654, 110804, 151538, 146202, 119013, 204186, 77268, 10619, 123647, 23161,
    23222, 36898, 35993, 129970, 240571, 204768, 213149, 237090, 36960, 289047, 86045, 131635,
    48873, 48885, 112282, 41666, 208523, 86489, 124697, 37501, 281602, 163739, 154144, 112514,
    112619, 87088, 163768, 261709, 139147, 139309, 141793, 284626, 186276, 258887, 34508, 152959,
    191807, 242560, 220147, 98783, 93942, 122687, 269797, 56493, 192080, 182758, 270000, 312748,
    205519, 143431, 302667, 312759, 24780, 149797, 312776, 99112, 90579, 312795, 183188, 312811,
    101317, 262816, 212851, 309747, 18728, 312826, 285787, 288194, 203006, 196261]
private theorem eq57 : m56 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [69934, 8387, 25498, 213921, 138011, 76939, 32233, 145120, 70409, 92372, 59223, 95726, 276357,
    84752, 59551, 21695, 163222, 293, 93014, 52496, 9388, 263669, 128252, 75799, 51569, 21200,
    110293, 33191, 76017, 33670, 166517, 61103, 241943, 138023, 234971, 108032, 118212, 49557,
    171936, 52639, 59620, 52758, 76955, 76852, 230702, 124223, 107576, 147447, 192751, 116424,
    260667, 61105, 259568, 23141, 151593, 84987, 71150, 230482, 83619, 277346, 237645, 263158,
    87518, 64490, 64582, 310269, 269984, 262384, 67950, 44579, 299787, 297815, 213792, 247477,
    294820, 312836, 288348, 308496]
private theorem eq58 : m57 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69934, 28286, 51565, 91157, 25498, 8387, 32233, 47132, 70409, 84752, 59223, 59406, 95726,
    296845, 9388, 163222, 276357, 301, 168719, 123603, 110293, 21200, 85529, 171936, 52496, 76852,
    33670, 166517, 128252, 241943, 120713, 71512, 234971, 184470, 76141, 59620, 52758, 46004,
    124223, 192751, 82492, 107628, 143064, 71356, 61105, 259568, 23141, 131429, 185095, 23298,
    216427, 208464, 265397, 83619, 13992, 108032, 87518, 64490, 64582, 190798, 310269, 164626,
    135670, 44579, 101212, 297815, 18666, 312836, 308496]
private theorem eq59 : m57 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 30 m59 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [8085]
private theorem eq60 : m57 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [8085]
private theorem eq61 : m57 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [28302, 81897, 20120, 32233, 28286, 69934, 51565, 8278, 109876, 301, 59223, 173473, 145120,
    197987, 35219, 20472, 58993, 69985, 120427, 32874, 203143, 198530, 8426, 47132, 91157, 8406,
    33271, 39286, 51911, 36358, 222336, 25919, 48355, 184410, 76141, 79231, 217491, 59797, 80284,
    75946, 20539, 59331, 222162, 30012, 85568, 47741, 181842, 277492, 52148, 151058, 20527, 77024,
    21306, 38912, 35957, 81955, 110355, 245987, 116227, 110315, 85367, 32788, 168072, 21554,
    79275, 28932, 276357, 52411, 9218, 71097, 71697, 77827, 163260, 145281, 21328, 94507, 21134,
    50141, 52864, 82660, 252123, 131219, 54445, 40166, 131429, 104663, 212143, 278007, 263211,
    158823, 47817, 25951, 25691, 223824, 96078, 50155, 173726, 46004, 91382, 243976, 96086,
    190575, 96344, 230429, 10914, 110472, 92835, 276054, 138295, 131209, 146133, 4863, 146202,
    152139, 49604, 185095, 131479, 110989, 128278, 23298, 32861, 97093, 54830, 77295, 303770,
    79981, 4894, 124697, 100931, 93494, 81143, 298629, 151772, 241993, 61834, 158459, 13642,
    146659, 272282, 184470, 28887, 28749, 60720, 74912, 3275, 143064, 75253, 54306, 110875,
    144107, 168166, 91550, 53478, 130567, 80596, 189906, 229548, 260782, 23141, 241943, 120503,
    111284, 224240, 23222, 75446, 120713, 129970, 71512, 240571, 208464, 213149, 142276, 167228,
    11426, 36960, 136817, 117094, 83619, 2644, 102945, 37501, 253745, 13992, 136358, 154144,
    96734, 108032, 12715, 154422, 12743, 246167, 87088, 37106, 169490, 87386, 83890, 30625, 55651,
    135388, 4761, 188531, 261699, 311495, 312856, 291436, 300466, 64205, 64390, 258887, 290153,
    34518, 152955, 65639, 220147, 291989, 176511, 159998, 170124, 268718, 262116, 279627, 56422,
    295620, 220316, 267178, 269793, 153219, 88671, 94050, 177324, 191073, 198296, 257132, 16241,
    6972, 196720, 67347, 187270, 283846, 270000, 243016, 130847, 301183, 205519, 7250, 57247,
    135670, 215495, 16853, 67931, 294222, 265186, 304103, 114791, 44669, 285710, 297815, 90587,
    227403, 202560, 243641, 173373, 202940, 258691, 108506, 312879, 180229, 312139, 156280,
    118506, 185504, 153913, 165389, 234792, 308119, 100096, 183555, 115753, 100200, 33182]
private theorem eq62 : m56 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [81883, 94133, 228145, 35870, 136948, 27457, 92299, 38713, 249729, 55, 189152, 79627, 193233,
    47100, 74797, 76673, 203194, 51903, 150913, 95726, 48329, 28336, 59273, 21344, 9388, 271056,
    107505, 60411, 163222, 92447, 74707, 52380, 145363, 28879, 128252, 110293, 178983, 80258,
    71083, 52758, 8964, 21438, 76852, 82979, 32472, 83397, 41253, 102887, 197626, 269320, 59997,
    224156, 60001, 168842, 171936, 9121, 107503, 1898, 168778, 9270, 224256, 61164, 246201,
    131366, 29458, 46022, 189052, 259506, 129939, 203431, 110616, 26524, 51212, 224335, 23161,
    171902, 158222, 214413, 272399, 96994, 112229, 86031, 112282, 204853, 54966, 124370, 266750,
    219509, 97590, 172622, 112514, 81163, 155351, 111205, 4557, 232530, 56074, 3069, 54207, 83930,
    139309, 284626, 230539, 191807, 301941, 98783, 93942, 305353, 242836, 275060, 272880, 38132,
    183188, 288194, 308496, 289811, 135223, 289853, 150637, 180250, 69862]
private theorem eq63 : m62 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [81883, 39165, 92299, 136948, 20205, 20186, 39182, 35842, 31697, 50752, 217034, 249729, 184920,
    48329, 47100, 59273, 79627, 92329, 173660, 96002, 107505, 95726, 20402, 163222, 70019, 20949,
    74797, 120367, 27655, 28879, 271056, 32472, 74707, 224156, 80256, 52380, 76102, 173768,
    144181, 107503, 8964, 102745, 82979, 131366, 138490, 100491, 100653, 26524, 163357, 102887,
    80009, 81163, 216925, 59997, 47215, 9960, 71083, 52758, 154801, 168385, 198858, 29458, 198981,
    54326, 171977, 54568, 224343, 27860, 171902, 120101, 54613, 214413, 123172, 63144, 240816,
    154116, 72222, 62718, 105373, 112548, 96804, 116715, 122223, 111205, 269320, 3027, 3069,
    54207, 139309, 105698, 14315, 182517, 73325, 293216, 194718, 170018, 300732, 121034, 228592,
    38132, 256939, 307429, 308496, 135223, 81843, 192591, 58799, 150636, 271025]
private theorem eq64 : m62 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 30 m64 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [8085]
private theorem eq65 : m62 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [8085]
private theorem eq66 : m62 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [8085]
private theorem eq67 : m56 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [8085]
private theorem eq68 : m56 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,4,-1) (1,0,1) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,4,-3) (1,0,1) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,4,-3) (1,0,1) R03.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,4,-1) (1,0,1) R03.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,4,3) (1,0,1) R03.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,4,1) (1,0,1) R03.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,4,1) (1,0,1) R03.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,4,3) (1,0,1) R03.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.PosY
