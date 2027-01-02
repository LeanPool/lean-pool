/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R03Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R03.PosY
/-- Packed bitset 0 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask0 : Nat := sunMask% [
  "444cc4e66ee666fef654cec4446fd5557fdf676ef6edeeccc4fcffccccccf57ddf454dd5644ec64e4cc555",
  "7df5444cc45ccfd4555dd5444cc4ccfffc444fffd5fffff46fff444efffc5fff447eff676effccfeffc46e",
  "ffccceff555fff676eff5ffeff564eff57ffff444eff5ccfff5d5fff4e4effccefff444c56fdfddd444ff4",
  "444e74444f5f4f6e54cf4c54cdcefce66ef6eeeefe575d5f454d56444ef6fffffff57df7444f55dccf54ff",
  "ffff44fc55ccfffcccdcedf46d45f44cd5ccceed444f65456e55654f55c4ee45c46cf5cfcccdffffff654c",
  "45cdfecf575d57ddfdfd444c455ccff5555d556f6e6ffceffd44ff44c4fd44f4fdc4cfffdc44ff4fffffdc",
  "f5fd5544ff44e4fdf4ccfdccffffff45fd4f46ffc646fd5455fff555fd5d5cff5455fd5576ff66ccfffc66",
  "6ef7e66c45644cc5e4ce45644f5d646f55g12/e56cf5ecceff757d55676cf5645ec7664cf5757df5644c45",
  "fccfdd755d55fffffffcefff4fdcc4cfec4c4fccc54fce444fff444fee55ffffff6fce44ffeef6cfcccc5f",
  "dd554fcc444fcfc74fcc44dffdfdcfccccdfcff45fdd55efeefedffffdfffffff46f4466ffe6644f44644f",
  "4c646f54654f566fcf44e6fff6ecffcd755f55654f546f4fc6674f5475fff565ef447ccff47f5fd5f64f54",
  "eceffcccfceccc6c64444ce4c44ee4444f6c446ef4ffffff66ef66c66fffcccfec55fdff474cf4544fe757",
  "5d75557dff46cc645ccf74555f7544ffe4ddfffdf55d55df7d55f55dd5555f55d55f5f5f7f55555f55dddf",
  "ddd5fdf5ffffff575d55f55d55d55fd757ddf5557df5575f557ddf55ffffff5d5d55dffffdg12/446ccc44",
  "6fce446fcc6f6efecf6cdc64eecdc4fcfcg12/456ddd557fdf466fccd57dfd44ecccfcefde777fffffffff",
  "cceffc555d55d57d555f5dd5f55ff555ff5fdffffdddddfddfdfddd57df7ddddfdd57dd5555d55555ff757",
  "7f55577df5555d557fff77555dd5dfdddfddfffdcdfccdcdececcfcccfcdceccedcfdccdeedffdfcdccdfe",
  "cccdecfcedcccfddddddcfccffdddfdfcffcccfffdfdcdcefcddcffcdddddddddfddcdeffcffffffd57d55",
  "4cfcc4444f4fcccfcc446e5445cc5444ce4cc46cf4cfcdccf77f77554c44f44ec64f4c44f77df5445cc45c",
  "cf5c5f5f5544cc44cdfffc77ff77d7fdf555fdf5ffffff55df7555ff75ddfffd55df7fd5fdf5g13/dddfd5",
  "5dff757fd7555fdf755dd7f5ddf75dddf755ffd75ddfffdf4fe44c4fe4444fec4ecfecc46fff466fe76eff",
  "e76ccfeccc4fef4ffffff55ff5555ff4446fecf46fe44f5fff7ecfefc5cff5455ff5dccfecfccg130/ccec",
  "fcffffffcceefccceffcfffffffdeffceeeefecfecfcccecfcddfdfdcdfcfccceffedffdfdddffffccecfe",
  "dcfffeddfdfdccfcfccceffeg120/4cfc4ffc6c44cc4cc4dd5f555dfff54c6e54ff6e766efe66ccecfdddd",
  "ddf5d5d5fcdcccc4c4ff64e4cfe5d7df54c4c445cdfd45d5d574c5c64ffffff4c5e4ffc7ec4cc5cd6ccdfc",
  "d4c5f445c7e564d5c554edf44cffcf4ffffff5d5dffed5d44ccdfce4e5cf45d7df54c5c645cdf555d5f554",
  "c5c4feffffcf66e76f66e76766ef6766e76766f76766e767fee7776ee76f66ef6ffeefef77ff7ffffff766",
  "ffe766e76f77fff7f6e7e7eff76ffffff766e76feeffe4f6f4cef6e6eff6ccc5f7fdd5f7f5d4ffe5e4f6cf",
  "c4fee4cdf6cfccfeccc5ffd5f4f6c4cdfeeeeffffff5f7dfd4f6c4cffef5c5f7d5f4f6c4cffeffc76eeffc",
  "fecf4ffffff44cef444cfff44eef445ecf444cef6e6eef6ccccfe55ddf5f5ccf4ffffff57ccf455fff544c",
  "cf4fccff455fdf566eef6ceeffcc4cc4cccec4c44ccfc44cecc55dffd44ef5c45ccfcf4ce4cf4ecfcccccc",
  "fffffffcdcccc55dfdff7dc4f55fdfd4fdcfe5ddf5dffffffccccccfdfffd4c4f74ce6ff44c4ff4ffffff4",
  "e4f64eceffccdcffc4cef64cc6ffecccfec7f7f774d4f64ffffff5f5f7d5d7ff5eeefefdccf76ffffff4c4",
  "f64ffffff44fc4cdf6ccff54ec4555ff5667f66fceedc65cc55cccfccd46cf5dccccc55fd5fcfcccfcccec",
  "ffffffff57df5ccccdc5cff54f55d5f455c44cdfffc5dfd5dd57d57557dd5557f555d7ff55d7f55557dd57",
  "5ff57d57df5g12/557dd5557fdff77d5555fdf575fd555dfff7d57d57557fd5fdfffdg12/555fdfd55fff5",
  "55f5f557f5fdd5f5f55df5fd57ffffddfdff55f7f555f5f555fdf575f5f557fff55ff5f5fdf5fffffff7ff",
  "f7fddffff444e5fc4ee5fffffffcccedfffffff456e5f45ce5f66ee7fc46effcfceff777f7f656e5fcccff",
  "f4f4e5f55ffff445e5f5ccf5f555f5f454e5fccefff"]

/-- Packed bitset 1 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask1 : Nat := sunMask% [
  "444cc4e66ee666fee6444ec4444fc4557fdf676ef6ccceccc4fcffccccccf55ddf454cc4444ec6464cc455",
  "7df5444cc45ccfd4555dd5444cc4ccfffc444fffd57ffff44eff444efff44fff446eff676effccfeffc46e",
  "ffccceff555fff676eff4ffeff464eff557fff444eff5ccfff555fff444effccefff444c54ddfddd444fd4",
  "444e54444f5f4f6e544f4c54cccefce66ef6eeeefe555d5f454c54444ef6fffffff57df5444f545ccf54ff",
  "ffff44fc54ccfffccccccdf46c45f44cc5cccecd444f45446e55454f5544ce45c46cf5cfcccdffffff454c",
  "45ccfecf575d55ddfdfd444c455ccff5555d556f6e6ffceffd44fd44c4fd44f4fdc4cfffcc44ff4fffffdc",
  "f5fd5444ff44c4fdf4ccfdccffffff45fd4f44ffc646fd4455fdf555fd555cff5455fd5566ff66ccfffc66",
  "6ef7e46c45644cc5644e45644f45646e55g12/e46cf5ecccff755d55654cf5644ec7664cf5757df5644c45",
  "fccfdd755d55ffffffecefff4fcc44cfec444fccc44fce444fff444fee54ffffff4fce44efeef6cfcccc5f",
  "dd554fcc444fcec64fcc445ffdf5cfcccc5fcff45fdd55efeefedffffdffffffe46f4466ffe6644f44644f",
  "44646f54654f546fcf44e6fff6ecffcc755f55654f446f4fc6664f44757ff5644f447ccff47f5f55f44f44",
  "eceffcccfcecc46c64444ce4444e64444f64446e74ffffff66ee66c46fffcccfec55fdff454cf4444ee657",
  "5d75557dff444c645ccf74555d7544ff64ddfffdf55d55df7d55f55dd5555f55555f5f5f7f55555d55dddf",
  "ddd57df5ffffff555d55f55d55555fd7575df5557df5555f555ddf55ffffff555d55ddfffdg12/446ccc44",
  "6ecc446fcc6f6efe456cdc44eeccc4fcfcg12/456ccc557fdf466fcc557dfd446cccfcefdc777fffffffff",
  "cceffc555d55d57d555f5dd5f55ff555ff5fddfffddddddddddfddd57df5dddddd555d55555d55555ff757",
  "5d55557df5555d557fff77555d55ddddddddfffdcdfccccdeccccdcccfcdcecccdcfcccdeedffdfcdccdfe",
  "cccdecfccdcccfddddddcdccffdddfdfcffcccddfdfdcdccfcddcffcdddddddddfddcdeffcffffffd57d55",
  "44fcc4444e4fcccfcc446e54454c5444ce44c46cf4cfcccc777f77454c44f44ec64f4c44f57df5444c445c",
  "cf545f5f55444c44ccfffc77ff77d5fdf555ddf5ffffff55df7555ff75dddffd55df7fd5fdf5g12/ddddfd",
  "55dff757fd7555fdf555dd7f5ddf7555df755fdd75ddfffdf4fe44c4fe4444fec4ccfecc44fff466fe7667",
  "fe76ccfeccc4fef4ffffff55ff5545ff4444fecf46fe44f5fff5ccfefc5cff5455ff55ccfecfccg130/cce",
  "cfcffffffcceefccceffcfffffffdeffceeeefecfecfcccecfcddfdfdcdfcfccceffedffdfdddfdfdccecf",
  "cdcfffcddfdfdccecfccceffcg120/4cfc4ffc6c444c4cc45d5f555dfff54c6e54ff6e766eee66ccecfcdd",
  "dddf5d5d5fcdcccc4c4ff64e4cf45d7df54c4c445ccf545d5d554c4c44ffffff4c5c4ffc7c444c5cc4ccdf",
  "cc4c5f444c7e544d5c544cde44cf7cf4ffffff5d5dff4d5c44ccdfce4e5cf45d7df54c5c445cdf545d5d55",
  "4c5c4fcffffc766e76f66e76766ef6766e76766f76766e76776e7676ee76f66ef6feeefe777f77ffffff76",
  "6ff6766e76777fff7f6e767eff76ffffff766e76feeffe4f6f4cef6e6eff6ccc5f7f5d5f7f5d4ffe5c4f6c",
  "fc4fee4ccf6cfccfeccc5f7d5f4f6c4ccfeeceffffff5f7dfd4f6c4cffef5c5f7d5d4f6c4cffeffc66eeff",
  "cfecf4ffffff44cef444cfff44eef445ccf444cef4e6eef6ccccfc55ddf5f5ccf4ffffff46ccf455fff544",
  "ccf4fccff455fdf566eef6cceffc44cc4cc4ec4c44ccfc44ce4c55dffd44ef5c45ccfcf4ce4cf4ecfccccc",
  "cfffffffcdcccc55dfdff6cc4f55fdfd4fccfc5ddf5dffffffccccccddfffd4c4f64cc6ff44c4fe4ffffff",
  "4c4f64cceffccdcffc4ccf64cc6ff4cccfec7f7f774d4f64ffffff5f5f755d7ff5eeefef5ccf74ffffff4c",
  "4f64ffffff44fc44cf6c4ff44cc4555ff5666f66fceedc454c54cccfccc46cf4cccccc55fd5fcdcccfccce",
  "cffffffff57df5cccccc5cff54f55d5f444c44cceffc557d55d57d55557dd5557f55557ff5557f55557d55",
  "55ff55d57df5g12/557d55557fd7f77d55557df5557d555dff55557d55557d55ddfffdg12/555fdf555fff",
  "555f5f557f5f555f5f55df5fd57fffdddfdff55f5f555f5f555fdf575f5f557fff55ff5f5ddf5fffffff77",
  "ff7fddffff444e5fc46e5fffffffcccedfffffff446e5f454e5f66ee7fc46effcfceff777f7f454e5fcccf",
  "ff4f4e5f557fff444e5f5ccf5f555f5f444e5fccefff"]

/-- Packed bitset 2 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask2 : Nat := sunMask% [
  "ffccccffeefefffefeffcfccg27/cffffefeeffffdfffffddfffecfffeeeg10/ddg15/cfccfffffff75fff",
  "f7fffffe6ffff64ffffe7ffff7g24/cg18/effff6g11/5g17/cg10/74fd6ffffddf64ff4f66ff6ff6g17/d",
  "ffdffefffffeffeff5fdffffffef76g16/77fddg13/6ffd5fffffffefcfdfeedfdffddfdfecg17/dg11/ec",
  "fdffcg48/dg18/effefdccfffdf4ffffdcfeffeg14/7fffffffffeffffeg11/cff7ffdffffff6g28/66g12",
  "9/dc4fffcfcfffef5fffff7ffffeeg17/dg16/5ffffe44fffffffffe66fffffffffdfdfffffffffdd5g20/",
  "7f5dfefff7ff4fefff6fefffffffff5g19/efff5ffdffff5fffffcfff6f7g11/7g11/d5fecf5dg15/dfdff",
  "ffffffdff7fffffff7g11/7fff7ffffffffdg34/7dd7dfffffff7fffdg15/dddff7d75g11/dg14/7fdffff",
  "ffdfffdfdg19/7g17/77f5dg16/5g22/dfdff6ffeff7fffff7fffff7fdg10/dfcg20/7fffffefeefffffff",
  "ffdfdg26/7ff5fffffdg11/7g49/77fffff7g14/dfffffff7fff7g139/77f7ffffffdg19/7df5ff7dffdff",
  "fffdffdg13/5ff77fdfff7g10/75g14/df7df7ffffffff7fffff7fdf5g13/7fffff7g19/dfdg28/77fffff",
  "ff7ddg13/7ffff77g16/44fffffcfffffcfffff6g17/dg16/7fffff66fffecffffe66g22/ddg139/eeffcf",
  "fffffffeffeg26/eefffffffeg53/cg134/7fffff5fffff5fdg28/dg10/dfdfffffdfffffffff7g11/dddg",
  "10/ddg20/effeefeffffffffcdffffeg18/dfffffeg16/dcffffcffffffeg22/dffeg11/77ff7fffffff77",
  "ff7f77ff7ff7g13/7ff7fff7g14/7g29/7f7g27/effcff6ffeff6dfcff7ffdg14/7g11/effeg17/cffeg17",
  "/7dg19/cfffffff6fefffffef4fffffffefffff6fffff7g11/7fff7fffffeg11/dfffef6fffffffffef6g1",
  "1/dg11/5g13/6cfccffee4cf6fefdf6cffff7g11/7dg11/eefcffdfeg10/efcg20/dg16/ecfcfffffffff4",
  "ff7fe6ff5ff5ffdg29/5ffeg11/7f7fffff6fffffffff7f7g41/ccff6feff74ff4f75ff5f67fe6g10/5fff",
  "dffdffffffffefefffff5g11/dg15/dfddfffffff7ffdfffffccg13/7fdf7f7fff7f7ffd5fffff7g40/dff",
  "7fffffffff7fffffff7fd5ffffffff7fdfff7ffd5g19/75fffff7g11/7fffff7f7fffdg11/dfffff7f7g47",
  "/7g14/6eeg27/7fffff7ffffffeeg10/7ffffffeg21/75g27/"]

/-- Packed bitset 3 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask3 : Nat := sunMask% [
  "ffcccfffeefefffefeffefeg28/dg12/dfffffddfffecfffeeeg10/ddg15/cfccffffffffdffff7fffffe7",
  "ffff64fffff7g48/effffeg11/5g17/cg11/cffffffffdf65ffff67ff6ff6g32/eff5ffffffffef76g16/7",
  "7ffdg13/6fffdg130/effeffeefffff6fffffeffffeg54/6g159/dccfffcfcfffff5fffff7ffffeeg34/5f",
  "fffe44fffffffffe66g21/dddg20/7f5dfefff7ff6fefff6fefffffffff5g26/dffff7fffffdfffeg13/7g",
  "11/dffecf5dg15/dfdg19/7g61/d7dg11/dg16/ddff7f75g11/dg16/dg12/dg37/77f5dg16/5g27/6ffeff",
  "7fffff7fffffffdg12/dg20/7fffffefeeg41/dfffffdg83/dg151/77f7g26/7df5g32/77fdg14/75g16/7",
  "df7g14/7fdf5g39/dfdg28/77fffffff7ddg18/7g24/cg11/6g34/7fffff66fffecffffe66g22/ddg139/e",
  "effdffffffffeg92/dg379/7fff7f7fff7g16/7g53/7g27/effcff6ffeff7ffdff7g50/cffeg17/7g20/cg",
  "25/eg11/7g33/dfffef6g11/7g11/dg11/dg13/ecfcfffee4ff6fffff6cg16/7dg30/eg22/dg16/ecfcfff",
  "ffffffcffffe6ff5ffdffdg44/7f7fffff7g11/7g41/ceffefeffffffeffdfffffffeeg10/dg23/dg11/dg",
  "15/dfdg11/dfffffceg13/7fdf7f7fffff7ffd5fffff7g40/dff7fffffffff7fffffff7fd5ffffffff7fdf",
  "ff7ffddg19/75g17/7fffff7g88/6eeg59/eg21/7dg27/"]

/-- Packed bitset 4 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask4 : Nat := sunMask% [
  "ffdfddffeffefffefeffcfcdg27/dg12/dfffffddfffecfffeeeg10/ddg17/ccffffffffdffff7fffffeff",
  "fff64fffff7g53/6g11/5g17/eg11/dffffffffdf75ffff76ff7ff6g32/eff5ffffffffef76g17/7ffdg13",
  "/7fff5g133/effecg10/ddffffeg29/eg11/cfffffdffffff6g160/ddfffffcfffff5fffff7ffffeeg34/5",
  "ffffe44g10/66g44/7f5dfeffffff4fefff6fefffffffff5g19/efff5ffdffff5fffffdfff6f7g11/7g11/",
  "ddfeef5dg17/dg11/7fffffff7g61/d7dfffffff7g20/ddff7f7dg11/dg14/7fdg10/dfdg19/7g17/77f5d",
  "g16/5g27/efffff7g13/dg10/dfdg20/7fffffefeefffffffffdg31/dfffffdg235/77f7g27/df5g29/5ff",
  "77fdfff7g10/77g16/7ff7g14/7fffdg39/dfdg28/7ffffffff7g45/cg11/6g40/66fffecffffe66g22/dd",
  "g139/eeffcffffffffeg38/eg53/cg148/dg47/dg23/dg11/dg20/effeefeffffffffefffffeg41/dcffff",
  "cffffffeg25/eg23/7fff7f7fff7g16/7g53/7g30/dff7ffefffffdff7g17/7g32/cffeg17/7g20/cg25/e",
  "g45/dfffef6fffffffffef6g11/dg26/dfddffefeefefffdfecg32/dffffeg10/efcg20/dg29/dffffe6ff",
  "5ff5ffdg44/7f7fffff7fffffffff7f7g41/dfff6feff7fff6f75ff7ff7fe6g10/5g17/efffff5g38/7ffd",
  "fffffceg28/ddg46/dg22/ddg17/ddg19/75fffff7g17/7g88/6g54/7ffffffeg21/75g27/"]

/-- Packed bitset 5 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask5 : Nat := sunMask% [
  "ffcccefffffffffefeffcfccg32/effeffffffffcffdffceffffcccffffdfdfffddfffeffffffdddffcccc",
  "fffffcg13/ceffff44ffffe7ffff77g16/4ffffffcffff7g13/effffcefffffffff55ffffeefffff7ffffe",
  "cefffdfffff64fd6fffffffdcffcf45f7eff6f7fffffffff5f57g14/effef75d5fffddfef44g11/7df7f55",
  "f5g14/4fe5dfefffefeddfdfffffffccdfdfccg16/ddg11/edfdffcffdffffffffcdfdffffffffddfffffd",
  "fdffddfdfffffffdg11/cfffdf7ffc4g16/dcfeff7g20/7fff4ffffdg22/df4fffff5f7fd5dfefffff7fff",
  "7f6ff6efffffcg123/dc4fffffffffcddffff6effff6eg28/ddffff5dfffd64fffffffffd44fffdg17/df5",
  "fffefefffffdg13/effeff76ffff66f7ffffffff75f57g11/7fdffdff5ff5dff7f77ffffcfffcf5ffdfff5",
  "f5ff55g10/d5f6cf5dfffffdg19/ddg10/7g17/7fffffddg11/ddfffdg17/7dd75ffff7ffdfffdfffffffd",
  "g23/57ffdf77g13/5g20/7ff5dff7f77fdffdg12/5f77f55ffff7ffffffffdff5dg19/eefccf56ffefffff",
  "fff7fffff7fdffffffff6fffcg14/effff57fdfffefeefd7ffdf5fffdfeeg16/cfffef77dd7g13/dg29/57",
  "df7fffffdf57g10/57fffffff5fffffffff7fd5ffff7ff77ff7fffdg11/ccdffffffffefeffddfccg31/dc",
  "fdfffffffffccffffdfdg14/ddffdffeg10/dfffdg19/dffddf55f5fffffffff7ffff5dg10/57ff5ffdfdd",
  "f77f7ffffffff55fdfffdfd5fffffff55fffffff7fff7ff7f5df7ffffffff7fff7g19/7ff77f7g17/5fdf5",
  "g14/ddfffddffffffd75fdfdf7f5dfffffff7g11/7g20/dffecfdfffcfffff6g34/7fffff66ffffdfffff4",
  "4fdg14/7ffdffddfffffffdg143/ceffdg13/dg12/eefffdfffdg21/dfdg13/efffffffdfffcfcfdg139/d",
  "dfdg32/dfdfffddfffffdddfffddg10/ddfffdfdfffddddfffffffff7ddffdfdg10/7g25/7fffffffff7f7",
  "7g20/7fffff7ff7g14/7ff7ffff7fffff7fff7ff7ffff7ffffffff77ff7g13/77ffff77f77g10/77ffffff",
  "f77ff7g38/7f7fffff7g21/effcffffffffecfcff7ffdg26/6efeffeffcfffdffff6cfcffeeg10/7dfdfff",
  "dffffeg12/cfcfffffcg19/cdffcfeg11/dg11/efffefddffefddffdfffefeffffffffdffdfdfffdfdfffd",
  "feg23/6cfcffffffffecffff6cfcff7g11/7dg10/eefffffdfdfffffffffeg23/dg16/ecfcfffffffff4ff",
  "7ffffffffcffdffffffff6f6g20/d6fffffcffdff7f7fff4f6fffffffffdf7dff7ff7ffffffffeg10/eef6",
  "g11/cdfffffffdefddf57ffdf77fe7fffffffdffdffffffff46ffffdefddf5ff5ffffffffdffdg14/dffdd",
  "feff7ff5ffdff5ff4dfdfffdffffdffffffffdffddf5ff5dff7ff7ff7g16/57df5g15/dfdf5fffffffd55f",
  "dfffff5fd5ffffffff57df7f5ffddfdg17/ddffffddg10/77ffffd7f7ffffffffdffffffdffff7ff7fff5f",
  "7fff5fffffdf7fff7ffffdg20/7ffdg23/ddg10/7fffffddg10/7g11/7g12/dg10/dfffff5dg22/dffff"]

/-- Packed bitset 6 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask6 : Nat := sunMask% [
  "g133/eeffff4cfffff7fffff7g16/4ffffffcg23/dg17/efffff7fffffdg10/75ff7ffffffffcffcf4fffe",
  "g16/dg20/75fdffffffffccg14/7g19/5ffdfffffffffdg11/dffdfdg17/dg15/dffdg68/7g47/6g29/7ff",
  "fff7g17/7g135/df4fffffffffcddfffffeffffeeg34/7g16/d55fffdg17/df5g151/ddg35/dg16/dg29/d",
  "fffdg31/7ffffff7g13/dg20/7ff5dg10/dg12/5g10/7g11/5g21/efeef56ffeffffffff7fffff7fdfffff",
  "fff7fffcg19/57g10/dfffdffffffffeg22/7fdg15/dg29/57df7fffffff57g10/57fffffff5g17/7fff7f",
  "f7fffdg11/cfdg13/ddffdg32/cg17/dg23/eg10/dg26/ddffff5g14/5g11/5fff5ffffdfffff7ffffffff",
  "5ffdfffffd5g23/7f5ff7ffffffff7fff7g19/7fff7f7g41/dfffffffd75fffdf7g22/7g23/ecfdfffcfff",
  "ff7g46/dfffffd5fdg17/dffddg151/dg30/eg30/dfdg21/dg183/dfdg12/dg16/dg23/ddffdfdg130/7g2",
  "2/7g14/7ffffffff77g208/ddffffeg11/dg18/dffefdfffdg17/dfdfffdfffffffeg24/dg16/6cfdff7g1",
  "2/dg10/eefffffdfdg51/dfdfffffffff7ff7ffffffffdffdffffffff7g23/7g11/7f7g15/df7dff7ff7g4",
  "6/ddfdfffdf7ffe7fffffffdffdffffffff6g11/5ff5ffffffffdffdg20/eff7ff5ffdffdffdg23/ddf5ff",
  "5g26/57df5g19/5fffffffd55fdg17/57ff7g26/dffffdg12/7ffffd7f7g15/dffff7ff7fffffffffdffff",
  "fdf7fff7g153/"]

/-- Packed bitset 7 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask7 : Nat := sunMask% [
  "g133/ceffffccffffe7ffff77g16/5ffffffcffff7g13/effffdg17/efffff7ffffeceg10/dg10/ddffdf7",
  "5g17/5f57g19/75d5fffddfff55g11/7ff7g19/5ff5dg149/effff7g24/7g29/7fffff7g17/7ffff6effff",
  "feg123/dfcfffffffffeddffff6effff6eg28/dfffff5dg16/55fffdg17/dfdfffefeg145/ddg35/dg11/d",
  "dfffdg29/dg11/dg23/57ffdff7g13/dg20/7ff5dff7f7g18/5g10/7g11/5g20/eefeef56ffeffffffff7f",
  "ffff7fdffffffff7fffdg14/effff57fdffffffffd7ffdffffffffeg16/efffeg19/dg29/57ff7ffffffff",
  "7g10/57g29/7ff7g15/eg19/eg44/eeg28/eg34/dffddffff5g14/5g11/5fff5ffffdff7ff7ffffffff5ff",
  "dfffffd5g16/7ffffff7f5ff7g32/7ff77f7g17/5fdfdg15/dfffdffffffff75fffdf7g22/7g20/dffecfd",
  "fffcg52/dfffffddfdg173/dg63/dg25/dfdfdg406/7ffffffff77g49/7g158/ddffdfeg11/dg18/dffefd",
  "fffdfffeg13/dfdfffdg32/dg11/effff6cfcff7g11/7dg17/dfdfffffffffeg40/ecfcfffffffffcg11/c",
  "ffdffffffff7f6g21/7fffffcfffff7f7fffcg11/df7dff7ff7ffffffffeg10/eff6g20/dffddf5fffdf7f",
  "fe7fffffffdffdffffffff5g11/5ff5ffffffffdffdg23/7ff5ffdffdffcdfdfffdg13/dffdff5ffddff7f",
  "f7g19/57df5g15/dfff5ffffffffd5fdg17/57ff7fffffffdg17/ddffffddg10/77ffffd7f7g15/dffff7f",
  "f7fff5f7fff5fffffdf7fff7g28/dg124/"]

/-- Packed bitset 8 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask8 : Nat := sunMask% [
  "ffcccg10/efeffdfddg32/effeg11/dffeeffffdfdffffdfdffffffffeffffffdddffcdccg19/eeffffecf",
  "fffe7g29/cg18/eg22/eg10/ecg11/cg11/cffcf67ffeg32/effeff5ffffffffef76g11/7ff7g19/6fffdg",
  "130/eg18/eg59/7fffff7g22/6eg129/dccfffffffffefdg10/eeg34/5dffff74g10/55fffdg17/dfdg32/",
  "7fffff7g11/5g19/dffffffdffff77ffffdfffdfdffffff5g16/d7ffdf5dg37/7g68/7ffffffdg31/7fffd",
  "g16/dg23/5g35/7g11/5g24/dff6ffeffffffff7fffff7fdg12/dg20/7g11/7ffdffffffffeg95/7g32/7g",
  "149/dg19/7dg14/dffdfdg14/7ffdfffffddg16/7ffffffff7df7g32/7fffff7g19/dfdg28/75fffdf7g22",
  "/7g24/cg11/eg34/7fffff76ffffdfffff57g16/7fffffddg215/dg29/dg385/77fffff7g13/7g59/7g21/",
  "effcffffffffecfeg53/cffeeg11/dfdffffffffeg12/dfcg25/efffffeg33/efffffdfffefeg11/dfffff",
  "dg31/ecfcffffffffefffff6cfcff7g11/7dg17/dfdg50/ecfcfffffffffcg11/dffdg38/cfffff7f7ffff",
  "f7fffffffffdf7dff7ff7ffffffffeg13/6g11/cdg11/dfffffdffffeg11/dg15/efdfffffdg11/dg29/df",
  "ffffcdg25/7ffddfffff7g43/7ffffffffd5g19/7fdfff7ffddg20/dg17/7fffff7f7g15/dfffffff7g21/",
  "7g153/"]

/-- Packed bitset 9 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask9 : Nat := sunMask% [
  "fccccdfe6ee6fefefeffffffff6ff75d7fdg13/ddffffdcdcccff7ddf7d4ddd7d6ecfdfdfdd5d7df5fffff",
  "f7eeff7dddddf7e4cc4fefffffccfffd5fffffceg10/e7fffd57ffff7fefffffffff57ffffcdeff755fff7",
  "7ffff5ffefffeceff77g10/7ccfffff5fff6e4effddffffececdffdfdddeceffcg36/eefefe777d5f4f7d5",
  "6456g21/dcef5cffffff64fc55ccfffcg124/effeff66feffeeffffff76ff7ffffffff7ff7ffffffff7fff",
  "7feffeeffffff77ff7fffffef76ff7677fff7ffffff7efff6f7fff77eff66fefffeffffffe6ee77ffecddf",
  "fffff6eef7ffdffddg13/77ff7fcfeffffffffeffcff75ffdf6e6ef575fff5fffffffefffff57d55g12/ef",
  "fdcccfecccefeecdffffff6fff6e7g23/dffccdfffd5dffcd444fefcf4fcf44dffdg10/cfffdfdd5defeef",
  "efffffdfffffff46f44eeffeefffffff66f7e7d7f55654f5g13/edffcf755ffd654f546f6fcff74f5675ff",
  "f5ffffff7cdfffff5fd7f64f54effffeffffffcc6d76ecfdfeffffff66ff6e55fff7g19/cffee75ffffcfe",
  "dfe55ffeg19/5cef76ddffff64ffe6ddfffffddfdddf7f77fdffddg18/755fdffffffffdfffdffffff775f",
  "5ff77f77ffffff57fff555fff5ffffff7fdf55ffffff7fff55dffffdg13/ceccdg12/7f7fffef6cdffffff",
  "fd5fffdg12/45eddd557fdf466fcdd57ffdfffffffeeffff7g10/ccfffffdg28/dffffdg12/d57ff7fffff",
  "ff57ffd555ff555ffff577fff577ff5ffffff7ffff7f55ff7ffdg12/eefffffffffefefffffffffeffeg38",
  "/eeg28/effeg17/effffffd57f55fdffddg12/5f7f5f75df7fffffffd5fff5ffddddf7ff7f555df5f5ffdf",
  "5f5f55g12/5ddf5ddf5f55f5df75fdfffdffffffd7fdfffdg11/7ff7755ff7dg12/d5fffdg13/dddfd55ff",
  "ff5fff7555fdf7g13/ddf757fff77dffffdfcfffcdcff45fcffccffffff7efffe7fff77g12/ddfff5g12/5",
  "dff445fffdffeff44fdfff7ffffff7eff76g12/deg131/ceffcg12/eefffefffffffdefffffffffdffffdd",
  "cfcfcg12/cdffffdffffdg24/ecfcfccffffeg127/efe6feeffeeg16/77fffe7g19/7fff7feffeeeffffff",
  "6efefe7ffff7ffffff7ffff6ffffff6efee6fffffffdffdffd7ff5fdfddfffffff7fffffddffdffdff5fff",
  "ffffdffff7fffffffd7dfffdfdddddffdfffffffddfdf5fffffffdff55dd7ff57d7d7g10/efef6fff6fefe",
  "feffffff7efffe77fff77g12/7fff7fffefeg13/7fffff6g16/7ffff7fffffff6feffffffffefefecef6e7",
  "effecdeffffff7f7f7f7fffdf6f6cffffffffdf7g12/d5f4f6c4cdfeeefffffff5f7dfdffffffffef5cff7",
  "f7ffffc4cfffffcffffffcfeefcg12/eeffffdffffdefeeg14/cedefefffffdffeefeffffffdfcffcdffff",
  "dffffffffcffedffffdffffffeefffefccccfddfd5fececfffffffff7g10/e5cg10/dffffccdccfffffffc",
  "dcccg14/5fdfffffffffddfffffffffeccccffdffffffcffece6ff4efeffcg13/dfffdg12/dd7fffcddffc",
  "ff7f7fed4f6fffffffdf5f7ddd7ff5ffffffdfcffefffffffcff66ffffffedfccdffeeeffdfeddg10/effd",
  "ffdfedccdfffffffddfffddddccdfdfddfcfcccfcdeecg10/dffffffffddffddfddddfedffcdcdfffdfdfd",
  "ddd57d57fdffdfffffff7f7ff75d7f55f57ddfffffffd57ff5g12/ddfddf55ffdffffff555fdffffffff5d",
  "ffffd57df7f57fd5fdfffdg13/dg10/777f7f5f7f7fff7f7fffffffdffffffddffff57f7f7d5f7ff57fff5",
  "75f7f577fffffffffdfdfffffffff7fff7fddfffffddfffd5g22/d5g22/dfdffff77ffff57g11/5fffd5g1",
  "1/ddfffd75fffffffffddffff"]

/-- Packed bitset 10 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask10 : Nat := sunMask% [
  "ffcccfffeefefffefeg40/eeffffdfffcfddffeecg10/dfdffffffffeffffffddfffceccffffffffdffff7",
  "fffffeeg10/e7fffff7g23/dg18/effffeffff7g12/cg11/ceg10/effffffffdfeeg44/eff7fffff7ffef7",
  "6g34/6fffdfefffeg124/effeff66fffffefffffffeg32/eg24/6f7fff7g13/7ffffffff6efefffeg123/d",
  "ccfffcccffffcdg10/eeg34/5dffff44g10/44fffdg17/dddg20/7f5dfeffeffffffffe6fffff7fffff5g1",
  "9/cfff5ffdff7f7fffffffffcf5ffffff5ffffffffdfffffffdffecf5dg15/dg21/7g68/7g23/ddff7f77g",
  "28/dg23/5g35/5g11/5dg38/7fffffffdg12/dg20/7fdfffefddff7ffdffffffffeg268/7ff5fffffdg20/",
  "7dg17/dfdg14/7ffdfffdfdg17/5ffffffff7df7g14/7g45/dg17/df7ffffffff75f7fff7g22/7g23/ecg1",
  "1/eg40/46ffffdfffff46g16/7g146/eeffcg41/dfffffeg23/dg25/efefcg254/7ff7g50/7g26/7g10/7g",
  "141/effcff6efeg26/7g32/cffeeg13/dffffffffeg12/efcfffffefffffffffefcg13/efffffffffdg29/",
  "dfffefeg11/dfffffdg31/ecfcfffff5ffeeg22/7dg17/dfdfffffffffceg15/7g12/dg10/ecfcffffffff",
  "fcffffe6ff5fffffdg17/dg20/dfffff7f7fffcg11/df7dg14/cg13/7g10/ccdffeeeffffeddg10/eg11/d",
  "g15/dfcfffffdg10/ecg23/dffffddfffffcdg13/7fdf7ffffdg12/7fffffdf77fdg29/dff7ffdffffff5g",
  "19/7fdfff7ffddg38/7fffff7g17/dg11/5ffff77g11/7g40/7g23/7g48/dg17/dg21/"]

/-- Packed bitset 11 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask11 : Nat := sunMask% [
  "ffccdg53/efffffffffcffdffeecfffdfdffffdfdffffffffeffffdfddfffeefeg13/5fffffceg10/e7fff",
  "f77g22/cdfffff7g12/effffcefff7g12/cfffff7ffffecefffdg11/dfdfdfdfffdg45/dfffffdfff5g35/",
  "5fffdg130/eg20/eg27/7feffeg24/6fffff7g17/7fffffefffffeg15/cfffffffffeg24/7g22/dfffffff",
  "efffdg17/dfdg17/dccfffdddfffecdg10/eeg28/cdffffddg16/c4fffdg17/dfdfffefeg13/5ff5dfeffe",
  "ffffffff66f7fff7ff7f74g16/dffcffdfffdff6f77ff6fcfffcf5ff5fff5ffffffffdfffffffd7f6effdg",
  "13/dg23/7fff7g22/efffffffffeffff5g24/ef7ffdg11/dffffffffddffff77fdffddg44/7f5fff7f77g1",
  "1/5f5fff5g10/5g12/dg19/eefcg15/7fffff6fdg12/dg14/efffff7fdfffefcdf57ffdffffffffeg16/cg",
  "53/57ff7g19/5g29/77ff7g15/eg64/eeg28/eg28/5ff5ffdffddg19/5dg10/5fff5ffdfddffff7ffffff7",
  "f5ffdfffdfd5g16/5ffffff5f5dffdg13/7g17/7ff77f7g17/5fffdg14/ddfdf5ffffffff75f5fdf7g13/d",
  "g21/cfdff55fdffecg17/7g34/77ffffdfffff4cfdg14/7g146/dfffdg41/dfdfffdg23/dg25/dfdfdg257",
  "/7g28/7g59/7fff7ff7g61/7g23/7g177/dg13/eg12/eg16/edffffffffdffeeg13/dfffffdffffffffeg2",
  "2/effcffffffffcg11/7g11/5g11/dfffffdffdg26/5g23/cfffffdffffffcffffffff5ffeffdg32/7ffff",
  "fdffdff7f7fffcfefffffffffdf7dff7ff7ffffffffcg10/eg23/dffddg10/effffffffdffdffffffffdff",
  "fffdffcdfdffdffffffffdffcg23/dffdffdffdfffdfdfffdfffdddf5fdf7fdffdfffffffff7ff7fffff7f",
  "57fdffffffff57ff5g15/dg13/5f5g17/57ff7fffffffdg17/dg14/7fff7fffff7f7g15/dffffdff7fff5f",
  "7fff7fffffdf7fff7g153/"]

/-- Packed bitset 12 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask12 : Nat := sunMask% [
  "ffecfffeeeg21/d7g21/dfdcffffffff7ffdfffdeeffffffff5dfdffffffff7fefffddddffff4efffeffff",
  "fefffff5fffffceg10/e7ffffd7ffff7feg10/7ffffcfffffd7fff77ffff7ffefffeeeff77g10/7fffffff",
  "7fffff7ffffdg11/dfdfffdg46/7fffff5ffdf7d5g35/5ffffddg128/effeffe6fefffeg22/7g12/7feffe",
  "fffffff7fffffffffef7eff767g11/7g16/6fefffeg123/ddfcfecceefffcfffffff6ffffeg24/dffcefff",
  "fd5ffffd6e5fffdf4fcffedffdg10/cfffdfdd5fffeefeg13/c6fc7eeffeffffffffe6ffffdffdf654f5g1",
  "3/edffef7d5g16/7cf5775g10/7fffffffffd7f64ff7eg11/ddfff7g13/eff6efdfff7g22/effdffffcfff",
  "fef5ffeg19/5fef7ffffffff4fff6ddffffffffdfdffff7fdffdg45/5f5g13/77fff755g10/7fdf5g12/7d",
  "g37/7fffffefdfffffffddg16/5dffff5f7fdf4eefdfdd7g11/eg15/edg52/d57ff7g18/5dffff57ffff57",
  "7fffffffff7ffffff75ff7g139/7ffdfffffdg20/7dg10/7ffffffddffffff7ff7fdfff7ffdfffdf5g15/d",
  "f5fffdfdff7dg15/d7g20/77fdff7g13/d5g17/dffff55ffff7fff7755g17/ddf7fffffffdffffffefffed",
  "cffc7fcffceg16/77g17/7g12/5dff775fffdffeff46fdg10/7fff7g13/deg131/ceffeg12/eefffeg18/d",
  "fffffdcfcg14/cfffffdg30/dffffdffffeg127/efeefffffeeg42/7fff7feffeeeffffff6efefe7g26/ef",
  "6g14/7g31/7g21/7g41/7fffff7g12/efff6fff6fefeffffffff7efffefffff77g20/eg15/7fffff6g16/7",
  "g14/eg10/effeef6efeg12/7f7f7fffffff6f7eg10/7g15/6ffefeffeeffffffff7f7g11/ef7fff7ffffff",
  "efefffffeffffffcfeeg14/eg13/eeg14/cfdeg22/dfffdg13/cg15/effffffefceffffffffcfdg21/5g11",
  "/dfffffdfdfffffffffdfceg14/5fdg21/dfffffdffffffefffce6fffefeg33/df7fffcddfffff7f7ffdg1",
  "0/dfdf7fdd7fffffffffdfcg10/dg133/ddfd5fdd7fdffdfffffff7f7ff7fdffd7f57ddfffffffd57ff7g1",
  "2/dffdg13/755fdffffffff5fffffd57df7fffffffdg28/7f7f7fff7f7fff7f7fffffffdffffffddffffdf",
  "fff7fff7ff57fff57df7f777fffffffffdfdg15/dg125/"]

/-- Packed bitset 13 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask13 : Nat := sunMask% [
  "fffffffeg22/dg53/dg17/dg12/efffffeffffd7fffffeg11/effffdg24/eg28/77g10/7g17/dg16/dg48/",
  "7fffff5ffffff7g35/7fffddg129/effefff6ffffeeg22/7g14/effeffffffff7ff7fffffef7ffff677fff",
  "7ffffff7ffff7f7fffffffff6fefffeffffffe7fff7g12/eeg29/eg17/7ffff6ffff777fff7g13/7g22/ef",
  "ffecefffedffffff6ffffeg29/dffff7dffff64g10/64g23/dg22/ddfefffefffffffefffeffff55g22/cf",
  "fffffdffff5g11/5ffffff5g16/dffefff4fffffeffffffdfffffeg17/5ffff7g22/efffffffcfffffffff",
  "eg19/7fff77fffffff7fff7dfffffffffddfffff7g28/dg12/dg42/7fff55g11/dg36/7fffffffffdfffff",
  "ffdffffdg12/5fffddffffdf4ffffddffffdg24/eg40/dg35/dg174/d7ffdfffffdg20/7ff7fffffffdfff",
  "ffffffdfffffffd7fffff7ffdfdfff5g13/dfff5fdffffff7g16/d7g40/dffffdg17/df7ffff7fff7557ff",
  "f7g17/dffffffdg18/effecfffffffefffe7fff77g30/dfff44ffffdfffff46g12/7fff76g13/eg131/eff",
  "fcg41/ddeg22/dffffdg25/efffcdffffeg180/7g17/7fffff7g46/7g12/7fffffdfffdg41/dg23/55g23/",
  "efefffffefffeffffff7efffe7ffff77g36/7g22/7g12/6g15/eeffffeg54/effffeg29/eg17/effffffcf",
  "fffdg12/efffffdffffdg18/cg10/dg17/ddffffdg12/dffffdg13/effefffffffeeg23/7g17/effeg26/7",
  "g39/ecefff4fffffdg17/dg18/cffffdffff7fefff7fffffffdfff7dg12/dffffefffffffefff6g133/7ff",
  "d7ffffdfffffff7ffff77fff5df7ffdg12/dg16/dff7fffffffff577g10/7ffffff7fffff7fff5g30/7fff",
  "ff5g17/dg17/7ffffff7ffff5fffff77g10/dg143/"]

/-- Packed bitset 14 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask14 : Nat := sunMask% [
  "ffcccdeeefeeeefefeffffffefefffffffdg13/dg15/dfefcfddffeeceffffffdffdfdceccecffeffedfdd",
  "dddfcfcceefffffeffffd7fffff67g11/7fff7g24/efeg17/effff6fff77ffff564eff5fffffffdfffdf4f",
  "ffdeefffffcdfffffffd665fffffffff6f6ffffffffdg18/eefffeff5fff4f4ffef76ffeg12/cf6ffdg12/",
  "c6fff5g133/eff76fffff6ffffff7fffeg26/effeffffffff7ff6ff7ffe6fffff677fff777ff7f7ffff7g1",
  "0/66fefffeffffffe7ef67ff7ff7ffffffefeg39/676efff7fff7ff6ef777fff7f77f7ffffffff7g11/eff",
  "fffffcccefff4cfffff5g10/eeg27/cfedfff5dffcf44ffefffffef66dffdfddfddfdffcff4dfddddfffff",
  "fdg13/7f5dfefffeffffffff6feeffff5dff5g16/effcfff5ffdff5f5fffffffff6f7ffffffdffef6effdf",
  "fcffdfdffe4f5cfeeffffffdefcfefefef7dg14/77g26/efffffffcfeffffffff7ffffff5f7dff57ed7f7f",
  "ef77d7ffffc7fff7dffffffffdddff7f7dg18/7fffffffffdg12/dg17/dg19/77f5d7fff55ffffffdfff5d",
  "g30/6f7ffe7ffffffffddfffffffdffffdg12/5f7fddff7fffef6ffedf7dfd4ffcddffefdeg12/cfeffeff",
  "fffdfffffdg59/dg174/d77f5f7g23/77df7g25/575f5ff77fdfff7fffff7fff575fdfffff5fdfdfffd7df",
  "5g13/d7fffffffffdg17/dg12/dffffdg14/dffdg10/7757fff757df7fffffffdfdffdffffffdg18/efff4",
  "g11/e77ff7g31/57ff44ffffcfffff66f7fff7g11/ed7ffddfffffffeg131/eeffcg41/ddefefeg24/dfff",
  "ffeeeefeg18/defffeg124/dfffffdffffff7g30/dfffffdfffdf5fffffffffdg13/5ffff7dfffdfdfffd7",
  "dfffdfdffff7g13/e7fe6eefcf6ffffff6f7fe77fff5g13/dg13/7fffef7f44ffffceff7ff67ffff7dfff7",
  "dffff75ffffffce7f6g19/77fff7ffffff7fffff77ff7f7fff7g49/7fff7f7g12/7ff77ffffffffeffcff6",
  "ffeff7ffdg20/7fffffffffdfffffdg11/cffffcffeffeg11/dcf6fffffeffcdg13/effefffeg20/6g10/d",
  "7g17/cefeff5ffffdfffef4fffffffffef65ffff54efefcfffff7g19/ecfccffff5d66ddfdg12/77ff7d77",
  "g15/dfffecfffffffcfcefcf7ffffffff7f57fdfd4fdcfeffff7fffffffcecfccffffffffcffcce6ff47f5",
  "ff5g17/dffdg16/efffe7f7f7f4f4f7fffffffff7f7fffffffeeefffdfcffeffffffff6f76fffffffefcce",
  "ff6fcff7fef6ffffffff7fe6ffffdf77fd5g14/effcf7fff5fffffdffffecg13/eeccdeffffdff7dddfeff",
  "f46effffeffffffd7ff57777fffffffff7ffff7ffff5d777ddg25/dfffdff77fdfff7ff75ffdf577fd5f5f",
  "fff7f7fdffd77fd5g20/dfffffffff7fffff7fffffff5fffffffffdg13/5fff7f5ffff77fffffffff577ff",
  "fffffff5g29/e6ef5g49/7f7f7f676effffffffef6f7f77ffff765f5f7fdf5g13/eeefff"]

/-- Packed bitset 15 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask15 : Nat := sunMask% [
  "ffffddefffeefffffeg46/dfffffddffffceg34/dcg13/7fffff6g16/7g100/d77g10/6g29/effffeg11/e",
  "f7fffeg17/dg13/7fff5g133/efffefffff6ffffff7fffeg29/eg11/6ff7fff7fffff6g28/66g130/ddeff",
  "f5cfffff5g46/5dffff44g10/66g11/dg34/5ffeg14/eg29/eg11/5g23/7g11/dffeff5g37/77g45/7g16/",
  "7g29/ddffff7dg18/7fffffffffdg12/dg37/7ff5dg16/5dg30/7fffff7fffffffffdg12/dg16/ddffffff",
  "effffeg11/dg271/7ff7f7g23/7fff7g29/5ff7ffdg14/7g17/7ff5g14/7g45/dg17/dg10/77g53/4g11/e",
  "7g39/46ffffcfffff66g22/ddg442/dg23/dg11/dg23/eefeg10/efffeg41/ddffffcefffffeg11/dg12/e",
  "eg22/77fff7ffffff7g15/7g53/7g30/dfffffefffffdg53/cfffffeg66/6g11/7g17/eg10/dfffff6g11/",
  "6g11/dg41/dg35/dffffeg12/cg54/eeffff7g47/7fffffffff7g41/7g17/eff7fffeg10/e6ffffff7fff7",
  "g19/7fff7g43/efffe6g16/dg29/dg29/dfffffdg17/dg17/ddg30/7fffff7g95/e6ff5g49/7fff7g26/7f",
  "f5g25/"]

/-- Packed bitset 16 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask16 : Nat := sunMask% [
  "ffcccdffefeefffefeg30/dg15/dfffcfddfffecg15/dfffffffffdfddddffcfccg12/d7fffffeg12/7fff",
  "7g44/effff6g10/75g11/dfffffcg11/effffffffdfeg40/effffeff7fffff6ffef76ffeg14/7ffdg12/e6",
  "fff5g133/efffefffffeffffff7fffeg29/eg11/eg12/6g28/66g129/dccefff5cfffffdg10/eeg34/5dff",
  "ff44g10/66fffffffffdfdfffffffffdddg20/7f5dfefffeffffffff6feeffffffff5g19/efff5ffdff5f5",
  "fffffffff6f7g11/7fffffffffdfdffecf5cg12/dg23/77g45/7g15/d7fffffffdg21/ddff7f7dg28/dg12",
  "/dg37/77f5dg16/5dg36/7fffffffffdfffffffdffffdg20/7fffef6ffefffffffffdfdg29/dfffffdg234",
  "/d77f5g26/7df7g27/7ffff7ffdfff7g10/77fffffffffdfdffff7df7g13/d7g40/dffffdg14/dffdg10/7",
  "7fffffff7dg40/efffcg11/e7g39/46ffffcfffff66g18/dfffddg139/eeffcg42/dffffeg311/efefcfef",
  "fffffefffeg19/dg21/ccffffceg30/eeg34/7g11/7fff7g53/7g27/effcff6ffefffffdg20/7g15/dg16/",
  "cffeffeg14/7fffffffffdg20/eg20/eg11/7g17/efffff7ffffdfffef6fffffffffef6g11/dg25/ecfcff",
  "fff5ffedg22/7g20/efffffffffdeg22/dg15/eecfcfffffffffcfffce6ff5ffdffdg42/7f7f7fff4f7fff",
  "ffffff7f7g27/ef7g11/ceffefeffffffeg10/eeg10/dg17/efffffdg11/dg15/dfdfffffffffdfdfefffc",
  "eg13/7fff7g12/7ffff7fffffff7ffdg29/dff7ffdffffff7fffffff7fd5ffffffff7fdfff7ffd5g20/dff",
  "fffffff7fffff7fffffff7fffffffffdg13/7fffff5g57/e6eg51/7f7fffff6eg21/75g27/"]

/-- Packed bitset 17 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask17 : Nat := sunMask% [
  "fffffffefffffeg34/dg41/dg11/dg18/effffd7fffffeg16/7g24/eg28/77fffff7ffff5g34/deeg21/dg",
  "18/eeg10/4ffffef7fffeg31/7fffdg133/eff76fffffeffffff7fffeg26/effeffffffff7ff6ff7ffe6ff",
  "fff677fff7g11/7g10/66g12/e7ff67g12/eg41/67fffff7fff7fffff777fff7f7ff7g31/efffecfffffdg",
  "46/7dffff64g10/66fffffdfffffdfffff4g28/5g17/efffff5g23/cg11/5g23/7g11/dffeff5g19/eg17/",
  "77g26/efffffffcg10/7g18/7fff77ffffffe7fff7g10/ddffff7dg28/dg12/dg37/7ff5d7fff55g10/5dg",
  "36/7fffffffffdfffffffdffffdg12/5fffddffffffeg10/ddfffddg274/5g25/77ff7g25/57fffff7ffdg",
  "14/7g10/dffffff7ff5g13/d7fffffffffdg30/dffffdg17/dg10/7777fff7dg16/dg25/efffcg11/e7fff",
  "7g35/44ffffcfffff66fffff7g11/edfffddg432/7g23/7g46/eeefffeffffff6fffef7fff7g35/7fffffc",
  "effffff7fffffdfff7dffff7dffffffeeff6g31/7fffff77ffff7g72/7g15/cfffffeg36/dfffffdg11/cf",
  "fffcfffffeg11/ddg10/cdg41/eg11/7g17/cefffffffffdfffff7g11/77ffff5dffffdfffff7g30/eg21/",
  "7g23/efffffffeg33/7fffffffefffeg13/ceg52/7fffff4fff7g25/dg149/d7ff57g12/7fffffffff7f77",
  "ffdg25/dfffdff7ffdffffff77ffffff7ff5f5g12/7ffd5g30/7fffff7g17/dg24/7g10/7g11/dg30/6ff5",
  "g53/7g13/effffff7fffff7ff5fffff5g19/"]

/-- Packed bitset 18 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask18 : Nat := sunMask% [
  "fffffffeg83/eg35/7fffff6g77/6g39/df6g21/dg19/efffeg11/ef7fffeg31/7fffdg133/efffefffffe",
  "g10/eg26/effeffffffff7ff6ff7ffe6fffff6g28/66g13/7ff67g55/7fffff7fff7fffff7fffffff7ff7g",
  "35/6eg52/7fffff66g10/66g46/5g17/efffff5g20/effeg11/5g23/6g11/dffeff5g38/7g45/7g31/7fff",
  "7g10/ddffff7dg28/dg12/dg17/dg19/7ff5dg16/5dg46/dg12/dg16/ddg22/ddg274/7g29/7g26/7ff5g2",
  "0/7g20/5g14/7g45/dg17/dg10/77g10/7g38/efffcg11/ef7ff7g32/7ff44ffffcfffff66g22/ddg485/7",
  "g17/efefffeg10/eg41/5dffffcefffffeg10/7dg13/eff6g20/7g26/7g53/7g14/7ff77g11/dfffffefff",
  "ffdg53/cfffffeg97/efffffffffdfffff5g11/7g11/dg41/dg16/7dg17/dffffeg12/cg10/7g12/eg16/e",
  "g14/eg47/eg14/7g20/eg158/dg29/dg29/dfffffdg17/dg17/ddg133/6ff5g53/7g26/6ff5g25/"]

/-- Packed bitset 19 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask19 : Nat := sunMask% [
  "5e0403510c4fffffff55151df76f66f226265f0ff0fbbfbbffffff5f04f250744f7f447570040f52ce0051",
  "f531ffffff78240fd99d9972662374f444da8e98410ed2c88f9840061cfe6f76f22636ffffffd99f994416",
  "965006f240565944467740165ffa8eb851f751ffffff51069f59571340061040f710535f51515dd9d9dfdd",
  "51555dffffffff77775f5f51517551ffffff7155f153555d5555f5d9ddff53ddf1dfddd9ffffff5f555f51",
  "555551575151f555f35f7ff15f51f9dff9f15f3df77f77fbffbff17f11f3ff37ff7f5df15ff1ff7f7ff75f",
  "75ff5ffff3df11f35f51fffffff15ffff15f91f35f11f1ff196bf6266a2e62eaaeaa6f662e6e6ff6fb3f37",
  "6a2f22fbbfbb6a66226e66f6ffffff6e66e7ffffff6afe327bb737ffffff7e262f7b37336a26226af62262",
  "041f400c5fc88c9f41441f666f7ffaeebff0ffff73373f6326ff6006ff5155ffffffff50049f438c1g13/5",
  "0061f51151ff88f9fffffff4e64c4cceccccdeccc446ccc666fe6f666e6446fc47575d54465c45f64f4447",
  "fcd4465e55575df46ecc6d575d5ffffff5465cf5575d54464f4g12/446f45ccefcd466f4d666f77f66f674",
  "46f45557f755f6f45456ff5447f4d666f67446f4ff6ef55557f55ffffff5f6f4fd5ff55c66f554fff4542f",
  "c644f0c74ffffff400c2ff66f76f2fea6511f35719d35e88cecf00cf4405c6d444c67400f2fffffff5ffd7",
  "fffffff500f2f511dbdc88cac40fc24ff4744444f64ccceccf446cc666f66f77777ffffff555755ffffff7",
  "666f6445e4d444765f4ce4f46ce6455f7d5ffffff57575f7f7f7764464544f644f21f044f0f40c8cf8f400",
  "f0efffffff22f2ff00f005f1f11400f004f0ff4445f4d44cf654f0f0f428f00555f55ffffff72af2f511f3",
  "144ff20f4ff0042f50fc8cfc8ffffff40841c666f66f22666cf8f8a535f11400f026004f0405549ffffff5",
  "0440f428f02511511ffffff5f442f5f5511420402cffc88ceccfdcccfffffffffccccfcfffffffeeefeccc",
  "ffcddddfdccdcfccfccfceeffffecccffccccffffffffddddfdfffffffcccfffdfdfdcddcfdccfcfc4aff1",
  "040fc5fd8fc98dff51ceefffefaf63640fff173f73b40f414c8fcf860f479f4f47540f41f5ffd9155f555f",
  "fffff54f45f51fd11f0f410ffffff733737511ff1d99f9f55f5fff77f77f3b73751ff115115195115fffff",
  "fff51dd59ddddfd51f51f5bfd31511d17ffffff51151fd5151f55151351f511caf4854afcc5cffd8d6cf48",
  "d6effe7faf6a74fff8d79f595eaf6a759f5f54ff4ed4cf4e548f48ffafc85f9fd9fffffff7af6afffffffc",
  "8fc8d48f48g121/464464600f44ffffffc88c8eeeeffeff373fffffff511515401f044204f442544dfffff",
  "fc88c8f4f8cf4d51515g12/5f15154014244ff4045f55f5fb3ff3ffffff5935ff7f7ff7fb37f759fff1791",
  "ff1df15f35915f9f95dfb5d55f55915ff5bfdff5d35f1ffffff5955ff5d55f5ffffff7ff7f35b95514a0c6",
  "0f98fe87bf77ffffffffaf6666a0f40fb37734824454a04f448544f4c4465ffffff4f8cc2599551ffffff5",
  "cf4ff59155348044859f55ffaa632fa2ef6faaebffa263efe6f76ffaebefa2f32fbbfbbfe6e76fa26f2fff",
  "ffffee677fa263g20/a2e3ffb3733fa2632fffffff33400457f44c8bc8fffffff77ff77fff626423f0051f",
  "51340350f4834f2f8fcc94f7ff56034ff43fc00g12/5034ff5ff511ffbc8f42f4104f44446f2e62cfac8af",
  "fffff7f7f77fff6a64f0f01ffffff6f4466ffffffcfdcf94f44ef5f040fff8c005f1d11ffffff5fc40f5f1",
  "f11ff0402fff400ffffffc8ecf8ffffffddddfdeeffeefaefaec8cfc8d9fd99fbffbbcfccf8f8fcf9eccee",
  "dc8cc8fdbfd99d9ddd9ffffffd8cc8fffffbbffffffcafc88f61405626ef2c89cf860040c77ff77ffffff4",
  "04f00f37733d88cf85115f5405cf9444c6551179fffffff555d55ffffff50042f55f5f5f80400f4f490f60",
  "400440c41cf8f8864040d666f66g12/551d114f44444406f4475469fcccedccfccf478c01551551ffffff5",
  "604ff7f373f44f40044f40062ff2362ffe3c8ff9951ff9d67ff67f2ff2740ff41d9ff9940ff1140fff140f",
  "f4b46ff6f40ff8f42ff0151ff11ffffff51ff4f71ff1141ff0151ff11520480540cf0d98c88502cac766ff",
  "6f2a6a6500f82511591500480d444f65054c9dccced50048f5afc8051159fffffff50058fd11f91ffffff5",
  "4f4c6ffffff732f6fd98f88d11ffc7f6f66f32f26f10f01511f1371ff00711fff73ff6f554f655f0f0f538",
  "f00511f11ffffffd10fcf5f1f9f51ff0279ff004204fc44ccf4faaefe400cfcfffffff226f6c88ff85135f",
  "34006f04806f04054f94444fd548ffff28cf0f135f1ffffff5204ff5d5ff56236ff66f6f6"]

/-- Packed bitset 20 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask20 : Nat := sunMask% [
  "520400500c4fffffff51151d766f66f226265f0ff0fbbfbbffffff5f04f050544f5f446550040f528c0051",
  "f511ffffff50040fd99d9972262254f444ca8e98400e50c88e9840061c666f76f22636ffffffd99f994006",
  "104006f040565944467540061ffa8e9851f711ffffff50061f51171140061040f610535f51515d51d9ddd9",
  "51555dffffffff77775f5f51515551ffffff5155f1515559555575d9dddf53ddf1dfddd9ffffff5f555f51",
  "555151555151f551f35f1ff15f51f9dff9f15f1df77f77fbffbff15f11f37f33ff5f55f15ff1ff7f7bf55f",
  "75ff5ffff3df11f15f11fffffff15ffff15f11f15f11f1ff116af6226a2e62eaaeaa6f262e6e6f66fb3737",
  "6a2f22fbbfbb6a26226e66f6ffffff6e6667ffffff6afe227b3733ffffff7a262f7b37336a26226af62242",
  "041f400c5fc88c9f40041f666f7ffaaebff0ffff73373f62263f4004ff5155ffffffff40041f428c1g13/5",
  "0041f51151ff88f9fffffff4664c4cceccccceccc4464cc666fe6f666e6446fc45575d54464c44f64f4447",
  "fcd4464e55575df46ecc45575d5ffffff5464cf5575d54464f4g12/446f45ccefcd446f4d666f67f66f674",
  "46f45557f554f6f45446ff5447f4d666f67446f4ff6ef45557f55ffffff5f6f4f557f55446f454fff4542f",
  "c244f0c64ffffff400c2f666f66f2fe26511f35511d35c88cacf00cf4405c6d444c65400f2fffffff5ffd3",
  "fffffff500f2f511d35c88cac40fc24ff4644444e44ccceccf4464c666f66f77777ffffff555755ffffff6",
  "666f644564d444665f4464f46ce4455f755ffffff55575f77777744464444f644f20f004f0f40c88f8f400",
  "f0cfffffff22f2ff00f005f1f11400f004f0ff0445f4d444f654f0f0f428f00555f55ffffff722f2f511f1",
  "140ff00f0ff0042f40fc88fc8ffffff40040c666f66f22626cf8f88511f11400f004004f0405449ffffff4",
  "0040f428f00511511ffffff5f040f5f1511400400cffc88ceccfccccfffffffffccccfcfffffffeeefeccc",
  "ffcddddfdccccfccfccfceefeffccccfdccccffffffffddddfdffffffdcccffddddfdccccfcccfcfc42ff1",
  "040fc5fc8fc984ff41ceefffef2f63640fff073f73340f410c8fcf840f459f4f47540f41f5ffd1155f555f",
  "fffff54f45f51f511f0f410ffffff733733511df1d99d9f55f5fd777f77f3373751ff115115115115fffff",
  "fff515559ddddfd51f51f53fd11511511ffffff51151f51151f51151151f5114af48548fcc5cffc8d48f48",
  "d6effe7faf6a74fff8559f5956af6a759f5f54ff4cd4cf4e548f48ffafc85f9f59fffffff7af6afffffffc",
  "8fc8d48f48g121/464444400f44ffffffc88c8ceeefeeff3737ffffff511515400f044004f440544dfffff",
  "fc88c8f4f8cf4511515g12/5f15154004044ff4045f55f57b3ff3ffffff5915fd7f7ff7fb37f759fff1591",
  "ff15f15f15915f15955f95d55f55915ff5bfdff5915f1ffffff5915ff5d55f5ffffff7bf7f35b1551480c4",
  "0c88fc87bf77ffffffffaf666480f407b37734804404804f048544f4c4465ffffff4f8c40591551ffffff5",
  "8f4ff59155148044059f55ffa2632fa2e72faaebffa263efe6f76ffaebefa2f32fbbfbbfe6676fa26f2fff",
  "ffffe6677fa263g20/a263ffb3733fa2632fffffff23400447f44c8bc8fffffff777f77fff626403f0051f",
  "51140340f4034f0c8fcc94f7ff54034ff42bc00g12/5034ff5ff511ffbc8f40f4004f44446f2e62cf8c88f",
  "fffff7f7f77fff6264f0f00ffffff4f4444ffffffcfdcf94f446f4f040fff8c005f1511ffffff5f040f5f1",
  "f11ff0400fff400ffffffc8ccf8ffffffddddddeeefeefaeeaec8cf88d9dd99fbffbbcfccf8c8dcf9cccce",
  "dc8cc8fdbdd99d9dd99ffffffd8cc8ffbffbbffffffc8fc88f20400622ef2c88cf840040c777f77ffffff4",
  "00f00733733c88cf85115f14054f944446551151fffffff555555ffffff50040f55f5f5f00400f0f400f60",
  "400440c40cf8f8844040c666f66g12/5515114f44444404f0445449fcccedccfc8f468c00551511ffffff5",
  "404ff77373f44f40044f40062ff2362ff63c8ff8951ff1d66ff67f2ff2740ff01d9ff9940ff0140fff140f",
  "f4944ff6f40ff0f42ff0151ff11ffffff50ff0f51ff1140ff0151ff11520480500cf0d88c8850048c766fe",
  "6f226a6500f805115915004805444f45054c9dccced50048f52fc8051159fffffff50048f511f91ffffff5",
  "4f4c4ffffff732f6fd98f88510ffc776f66f32f26510f00511f1151ff00510fff737f6b554f655f0f0f538",
  "f00511f11ffffff510f0f5f1f1f51ff0051ff004204f0444cf4eaaefa4004fcfffffff226f6c88ff85115f",
  "14004f04004f04054f94444f5400ffff28cf0f115f1ffffff5004ff555ff56226ff66f6f6"]

/-- Packed bitset 21 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask21 : Nat := sunMask% [
  "g133/eeffcf4cffffe7ffef77g16/4fefefc4ffef55ffdfffefffcfeffffdffdf7fffdffffffff4effff7f",
  "fffecefcf7ffffff5ff5ffffffffdffdf55ffdg14/5ff5g14/7ffff75d5dffddfdfddfffffdffdfffdg10/",
  "5f5fff7f5ff5ff5dffffffff5g11/dffffddg16/dg12/7ffffd5fffff7f7fff5f77g13/77f77fffffffd5f",
  "fff77ff7ffdf7g10/ef7g16/7efeffffffff77g15/ef6fefffeg22/77ffff77fffffffefeffffff77feffe",
  "efffef6ff6g17/cfffff7g23/eg23/4fffffdg17/efffff7g18/df4fffffffffccdffffccffffeefffff7g",
  "23/dfdffddfffffffdffdffffdd7fdfddffffffffdfddffdfdf5fefefeg145/ccfeffeeffefffffffdfffd",
  "fffffffceffcfccg11/cffffdg23/ccffffdfffdfffffffcfffeg16/ddf57fffff7ff7g26/7ffff7ff5dff",
  "7f77f5ffdfffff75f5ffd5ffffffff7f5ffffffff5ff5dg25/56ffefffffff77f7fff6f54fffffff6eff4f",
  "f6ffcff7f5dffffffff7fdffffffff5ff55fffffffeef7g14/6fff6fffdg15/5ff5ffffffff77ff7g13/57",
  "ff7fd7ffdf57dfdfffffff57fffffff77ffffddffffffff7f7fff7ff7fffddffffdfdfffcfdg13/cdffcg1",
  "3/dfffcfffffffcfdfeffcg11/ecfffcceg21/dccfffffffffdfdfdg11/7g10/ddffff5g11/77f5g11/5ff",
  "f5g10/7ffffffff5ffdfffffd5g22/57f5ff7dg11/7g13/dfffff7ff77f7ff7g14/5fdfffffffff7fd7dff",
  "fdfff5fffffffd75f7fd77fffffffdfd7ff7fffff5fd7ffffdfffffef5g10/cdfdffcdg27/efffdfffdfff",
  "ffdfffef7fdffdffffff5fdffdg10/eg15/dfeg124/7df5g13/dg30/7ffffffffdff7dfdg15/df5g20/7dg",
  "150/edffff7g17/5cfffffffcfcfdfffffffdfd5ffffcfdfffffffffdffffff7g10/cfffffdfffcfc7cfff",
  "dfffffff7g22/7fffffffff7f77g29/7g26/7f7fff7f77ffff7fffffffff7efffffffffefeeffffffff7ff",
  "7ffffffff7ff5ffffffff47fffff7ffffdffdffffffff47fffffff5g14/dffffffff5ffffffffeg143/ddf",
  "fdfeffeefffffffdefdcg14/dffefdfffdffeeg12/ddfdffddfffffffccfdg14/efcfeffdg10/edffff44f",
  "cff7ff7ffffffff54fdffffffffceffffd5g11/6g16/57f5ffffffffc5g10/ccf4ff4ffffff5df7fffffff",
  "fdffdfffffff77f77g20/7dg10/5d7fffddfdg10/5df77d5fffffffff5dffff7f7ffdfdddf5fdfffffff7g",
  "10/ddfdfffdf7ffe7f7ff77fdffddfffffff4fffffcfffdf5ff5fffff7ff5ffdfffff5ffdffddfffffffdf",
  "f5ff5ff5dffffcdf5fff5ffeff5g10/ddf4fffdf77ff7fffff7g13/46cf7fe7g11/ecfdf4fefffffdd5f57",
  "fdfffffffff6ddff57fd7fffffff4fcf7g14/dffffddfffffff7ff77f7ff57f7g20/7ff7fff5f7fff5ffff",
  "fdf7fff7f7ffffffffd5fffff7ffff7fffffdg124/"]

/-- Packed bitset 22 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask22 : Nat := sunMask% [
  "g137/dfccfffff7g22/4fffeff4ffff55ffdfffffffcffffffdffdfffffdffffffffcfffff7ffffecffef7",
  "ffffff5ff5ffffffffdffdf5g18/5g22/75fdfffffffffdg23/dfdffffffffdffdfffffffffdg11/dffffd",
  "g17/dg59/ddg11/dg14/7g47/6fffffeg22/77ffff77g17/7ffffeefffff6ff7g17/dg53/5fffffdg42/df",
  "4fffffffffdfdffffeeffffeeg29/dg21/dd7ffffdg10/dfffffdf5fffefeg145/ccg28/ceffefccg16/dg",
  "23/ccffffdfffdfffffffdg23/77g35/7ffff7ff5dfffffff7ffdg12/5g10/5g11/dg26/57g11/7fffffff",
  "5ffffffff7fffdfffffdg14/7fdffffffffdff5dg10/7g14/7fffffffdg15/dff5g26/57ff7ff7ffdf57df",
  "dfffffff57fffffff7fffffdg11/7fff7ff7fffdg11/cfdg13/ddffcg32/cg17/dg22/dcefffffffffdg26",
  "/ddffff5g14/5g11/5g14/7ffffffff5ffdfffffd5g23/7fdg15/7g19/7ff77f7g41/dfffffffd75ffff77",
  "fffffffdfdg17/dfffffef5g11/dfdffcdg49/dffdffffff5fdffdg10/eg15/dfeg141/dg39/dfffdfdg15",
  "/dfdg21/dg156/7g26/dfdg11/ddg16/dg17/dfffffdfffdfdfffffdfffffff7g22/7fffffffff7f77g80/",
  "7g22/7ff7ffffffff7ff5ffffffff57fffff7ffffdg35/dffffffffdg152/ddffdfefffefffffffdg18/df",
  "fefdfffdg17/dfdffddfffffffcffdg21/dg16/65fdff7g12/5g10/effffff5g31/dffffffffedg10/edfd",
  "ff7ffffff7ff7ffffffffdffdffffffff7f77g20/7g11/7f7g17/7dffff7fffffffffdfffff7g20/7g10/d",
  "dfdfffdf7ffe7fffffffdffdffffffff4g11/5ff5ffffffffdffdffffffffdffddfffffffdff5ff5ffdfff",
  "ffcffdfff5ffeg13/ddf4g29/46cf7g19/4fefffffdd5fdg13/ddff57ff7fffffff4fcg16/dffffddg10/7",
  "7ffff57f7g20/7ff7fffffffffdfffffdf7g14/dg17/dg124/"]

/-- Packed bitset 23 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask23 : Nat := sunMask% [
  "g176/6ffeg38/6fffff7fffffeffeg25/5g18/5ff7g19/75ddg15/dg17/5fdfff7ffffdffdg26/ddg16/dg",
  "12/7ffffdffffff7g34/d5ffff77fffffdg44/7g17/7fffffeg37/efffffffff7ffffeefffef6g20/dg59/",
  "dg42/dg11/dg19/7g37/dfffffffddffdffdg10/ddffdfdf7fffefeg145/ddg34/ccg16/dg23/ccffffdg1",
  "1/cg20/dff77g35/7ffff7ffdg33/7fdg39/7g11/7fffffffdg12/7g20/7fdffffffffdffdg30/7fffdg18",
  "/dg26/57ff7ff7fffff7dfffffffffd7g13/dfffffffff7fffff7ff7fffdfffffdg21/ddg16/dfffeg14/c",
  "g16/dg23/dcg10/dg161/7g29/7fdfffffffffdfffffffdg15/dfdfff7fffffdfdg27/dg35/dg17/dffdff",
  "ffffffdffdg26/dg127/dg59/dg17/dg23/dg174/dffffffffdg13/ddg16/dg17/dfffffdfffdfdfffffdg",
  "40/7ff7g115/7g11/57fffff7fffffffdg17/dg23/dg152/ddg16/deffeg14/dffefdg20/dffdffdffffff",
  "ffeeg18/cg21/57fdg15/7g10/cfffffd7g28/dffdffffffffc7g10/cffdff5fffffffdg10/dg35/7g11/7",
  "g19/dg15/5dg11/ddff5fdg18/dffdg11/7fff7fdffdffffffff4g11/7g11/dffdffffffffdffdffffffff",
  "dffdff5ffdfffffcffdfff7g19/5g15/7g13/57ff7ff7g16/5fffffffddffdffdfffffffff7ddff57fd7ff",
  "fffffdfdg21/ddg16/57g22/7g12/7g23/5g16/dg124/"]

/-- Packed bitset 24 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask24 : Nat := sunMask% [
  "g146/7g22/6fffffe6ffef77ffffffefffefeg22/6effff7g34/5g18/5g17/7ffff75ddfffddfffdg24/5f",
  "dfff7g138/eg49/7fffffeg37/efffffffff7fffffffffef6g20/dg29/eg23/eg23/eg24/dfefffffffffd",
  "ffffffdfffffeeg43/dffdfffffdffdffdffffffffdfddffdfdf7g151/ddffffeg11/dg17/ccg11/cffffd",
  "g23/ccffffdg11/dg20/dff77g35/7ffff7ffdg20/7ffdfffffffff7fdg39/7g17/efdg15/7g17/7fdffff",
  "ffffdffdg26/efffffffdg15/7ffdg26/57ff7fd7fffff7dfffffffffdg14/dfffffffff7fffff7ff7g15/",
  "cg33/dfffefffffffcffffffcg11/effffdeeg22/eg37/dfffffdg14/5g11/5fff7g19/5ffdfffffdg23/d",
  "7g31/dfffffffff7g33/dfffffffff5g29/7g32/dffdffdg32/dg17/dffdffffffffdffdg26/dg143/dg26",
  "0/defffffffcg11/dfddffffcg29/cfffffdg52/7ff7g62/7ff7g37/7g11/7g11/47g13/dffffffff47fff",
  "ffffdg23/dffffffffeg143/ddffffeffeefffffffdeffeg14/dffefdg20/dffdffdffffffffccfdg14/ef",
  "efeg19/57fdff7g11/76fdffffffffceffffd7g11/eg16/5ffdffffffffc7g16/5g18/dg10/77g23/7g11/",
  "7fffffdg13/dfffffdfffffffff5g16/5g20/dffdffffffffe7fffffffdffdffffffff4g11/7g11/5ffdg2",
  "0/dffdff5ffdffffffff5fff7g16/dff5fffff77ff7g19/57ff7ff7g12/dfff5g11/5ffdfffffffff7ddff",
  "57fd7fffffffdg23/dg17/57g22/7ffffffdfffff7g23/5fffff7g10/dg124/"]

/-- Packed bitset 25 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask25 : Nat := sunMask% [
  "g139/ccfffff7ffff77g16/5ffffff4ffff55g12/effffdffff7g12/cfffff7ffffeceg10/dg11/dffff55",
  "g17/5ff7g19/75d5fffddfffddg12/dg10/df5ffffffff5ff5g150/eg11/7g17/7fffffeg22/77ffff7fff",
  "fffffefffffffff7ffffeefffff6g26/7g47/7g48/dfefffffffffdffffffceffffeefffff7g28/dg17/d7",
  "fffddg16/df7fffefeg145/ccfeffeeffeg25/ccg11/cffffdg23/ccffffdg11/dg20/dff57fffff7g29/7",
  "ffff7ff5fff7f77g11/7f5ffdg11/5ffffffffdff5g26/56ffeffffffff7fffff6f5efffffff7ffffff6ff",
  "eg14/7fdffffffff5ff5ffffffffeef7g14/6fffeg22/5g26/57ff7ff7fffff7g10/5ffffffff7fffffdg1",
  "1/7fff7ff7ffffdg10/cg15/ddffeg13/dfffeg14/dg11/ecffffdg23/eg10/dg26/dfffffdg12/7f5g11/",
  "5fff7g10/7ffffffff5ffdfffffd7g22/d7f5ff7g35/77f7g17/5fdg17/dfff5ffffffff77f7fd7g14/7ff",
  "fffffd7g26/dffcg48/7fdffdffffffffdffdg26/dg143/dg43/dg41/dg156/7g17/7ffffffffdfdg11/dd",
  "ffffdg35/dfffdfdg46/7f77g29/7g28/7fff7ff7ffff7g32/7g23/57fffff7g16/dg185/ddffffefffeff",
  "fffffdfffeg14/dffefdfffffffeg27/dg17/efffeg19/4efdff7g11/5eg10/dfffffdg12/eg16/5ffdfff",
  "fffffdg11/cefdff5ffffffdg11/dg11/7f77g20/7g11/7f7fffdg13/7fff7f7fffffffffdg37/dffdffff",
  "ffffe7fffffffdffdffffffff5g11/5ff5ffffffffdffdfffff5g14/dff5ff5ffdfffffcffdfff7g16/dff",
  "5fffff77ff7fffff7g13/57df7g15/dfff5fffffffff7f57g16/57ff7fffffff5g18/dffffddg16/57f7g2",
  "0/7ff7fff5f7fff5fffffdf7fff7f7fffffffffdg16/dg124/"]

/-- Packed bitset 26 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask26 : Nat := sunMask% [
  "g137/bg31/6fffff66ffef67ffffeeffffff7g22/67ffff77fbg50/5g16/55ffff755dfffddfff9fdffffd",
  "g17/5fdff37g138/7g17/7bg14/a7faffffffffeeff3ff7ff6g22/bfffffbffffffffe67bfff77b3ffffff",
  "fff6a2g20/dg29/eg47/cg24/5g11/dffffffdg26/dfff7fffff6feg11/dfddffffffffdffdffffffffcf5",
  "dffdf5f7g151/9dfbg14/9dg16/ccffffddffffcfffff9ffbg20/8cffff9g11/cffbeg16/dff777g33/76f",
  "f6f6fecffeeg16/7ffdfffffffff77dffffff7g31/b7g16/ccfcefffffff8eff7ffdff6ffdfcfffffffff7",
  "f9ffffffffdffdg11/bg14/efff2fff5g15/7ff9g15/ef8efffffff46ff7fe6fffff75fffffffffdf5ffff",
  "ffbfffff9g10/cbfff7597fffffffffeaeg38/cffefffffffcffffffcffefefffffeeffffdg11/dg11/eeg",
  "144/7fffffffffbff9g44/5fddffdfffff1fffffffdbfffff9ffffffffd75dff777bg29/dffdffdg32/dff",
  "f7ffffeffdfffffdg11/dffdg26/dffeg140/dff9g26/5fff7fffffff77fdg20/dg19/7d7g31/d77g19/3g",
  "11/3fd5ffbfd5dg17/dfffdg11/955ffffddg13/bfff5fffffffffbfffbfbf7g15/affc2fffffff8fff7fe",
  "fffffcf4cffcfcg11/dg17/4fffff5f3fffffffdf7g21/bg18/7fb7g17/7g13/bffbg26/b7ff7g49/2g11/",
  "07g10/efcdffffffff5f5fffffddg22/5dffffffffefebg140/ddg16/ccfeefffffffbfffbffdffafcffff",
  "fcfffff9fd9fffff9ff9ffdbfffffff8ce9ffffffbfffffffffefbg123/5g10/df9ffd5fdg27/7g10/755f",
  "ffdddg12/9fffffdfffffffff55g15/df7bg18/bfdg17/cfffbfffffff4fffffffffbf6fffffefffff5g11",
  "/dfffbfffffffdfffff7fffbfffffffdfff3fffffbg13/1ffbg26/57ff7f7fff7f555dffdddfff1f5fffff",
  "d9g15/55dff15f93fffffffdf7f7g14/df9bfdg17/55f9bg19/7ffffffdfffff7f9fffffdff5ff9fffffff",
  "ff5fffff7g10/dffb3g120/"]

/-- Packed bitset 27 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask27 : Nat := sunMask% [
  "g137/bg38/6ffeg38/6fffff7ffbg50/7g17/7ffff77g35/7ffff37g188/3fffffeg37/effffffffb3ffff",
  "fffffea2g20/dg29/eg47/eg24/dg11/dg57/dg23/dfddffdfdf7g151/ddg16/bdg16/ccg16/9g23/8cfff",
  "f9g11/cg20/dff77g35/6ffef7ffdg33/7fdg39/7g16/ecfdefffffffeeff7fffffeffdfdfffffffff7fdf",
  "fffffffdg29/efff6fffdg18/dg15/efaefffffff46ff7fe6fffff7dfffffffffdg25/ebfff7fb7fffffff",
  "ffebeg38/cffeg14/cg16/dg23/eg203/7fdfffffffff1fffffffdg15/dfdfff77g31/dffdg53/dg41/dff",
  "eg170/dg14/dg41/dg32/dg36/dffffdddg17/dfffdg11/dddfffffdg31/bg22/cafffffff8fffffefffff",
  "dfddg16/dg17/cfffffdg87/bg29/bg53/3g11/17g13/dg17/dg23/dg11/bg140/ddg16/cefeefffffffbf",
  "ffbffdffafdg11/9ff9fffffdff9fffbfffffffaefbffffffbfffffffffefbg123/dg10/dfbffd7g29/7g1",
  "0/75dg18/dg15/5dg15/dg23/dg17/cg11/4g11/7g11/dg11/dg11/dfffff7g11/dfff7fffffbg13/5g29/",
  "57ff7g27/ddg15/5ddff17f93fffffffdg23/dg17/57fbbg19/7g12/7fbg21/5g16/dffbg121/"]

/-- Packed bitset 28 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask28 : Nat := sunMask% [
  "g137/bg38/7ffeg38/7g59/7g16/77ffff7g11/bg24/7g200/eg37/eeg18/ee6g169/dfffffffffeg13/dg",
  "23/dg180/dg16/ccg16/9g23/ccg40/7g36/effef7g78/7g17/cffefffffffefffffffffeg14/7g44/6fff",
  "dg15/7g18/efaffffffff4fffffe6ffffffdg35/ebg16/eag39/cffefffffffcffffffcg16/dg23/eg205/",
  "dg17/dg17/dg39/dg53/dg44/eg170/dg89/dg21/bg11/bffdffbfdfdg17/dg15/dddg19/bg13/bfffbg19",
  "/effebfffffff8fffffefffffdfdg17/dg17/cg93/bg83/eg11/2g13/dg17/dg35/ebg364/dg10/dfbffd7",
  "g40/7fdg34/7g58/cfffbfffffff4fffffffffbf7g35/dg21/7g139/dg17/ddg22/7g12/7g23/5g141/"]

/-- Packed bitset 29 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask29 : Nat := sunMask% [
  "g176/7g11/effffff7g22/77ffff7g53/7g16/d5ffff7f5dfffddfffdfdg22/7fdfff7g156/7g27/efffff",
  "f7g40/eefffff7g12/6eeg169/dg11/eg11/dfddg20/cf5dffffdg171/dg17/ccffffdfffffcfffffdg23/",
  "ccffffdg11/cg20/dg83/dg56/dffdffffffffdg24/7fdg38/eg23/7g29/4fffffe6ffffff5fffffffffdf",
  "5g23/effff7g12/eg51/effffffcffffefffffeeffffdg23/eg205/ddg33/75dg35/dffdg44/effffffffd",
  "g41/dffeg140/dffdg26/5g11/7ffdg41/dg32/df7g33/ddffffdfdg33/d55ffffddg54/dffffffffdffff",
  "fefffffcf4cg34/4fffffdfffffffffdg108/7g64/6g11/efcdg17/dg22/ddffffffffefeg376/dfdffddg",
  "40/7f5fffdddg12/dg15/77g15/dg263/dg17/57g22/7ffffffdfffff7g23/7fffff7g135/"]

/-- Packed bitset 30 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask30 : Nat := sunMask% [
  "g169/6fffffe6ffff7ffffffeg29/6fffff7g53/7g16/d5ffff7fddfffddfffdg24/5fdff77g172/eg11/e",
  "eff7g43/eeffffffff7fffffffffee6g123/dg18/dg50/dffdg20/dfddffdfdf7g151/ddg16/dg17/ccg10",
  "/cfffffdg23/ccffffdg11/cg20/dff7g36/7ffff7ffdg20/7ffdfffffffff7fdffffff7g49/eefdg15/dg",
  "17/7fdffffffffdffdg26/efffffffdg15/7g18/effefffffff46ff7fe6ffffffdfffffffffdg25/effff7",
  "df7fffffffffefeg38/effefffffffcffffffcg10/eeffffdg23/eeg204/dfffdfffff5g23/dfdg36/dffd",
  "ffdg32/dg11/dfffffdg11/dffdg26/dffeg140/dffdg26/dg14/dg41/d7g31/dg36/dffffdfdg21/dg11/",
  "dddffffddg54/c7fffffffcfff7fffffffdfddg34/cfffffdf7g50/7ff7g62/7ff7g49/6g11/47g12/ddff",
  "ffffff7ffffffffdg22/ddffffffffefeg141/ddg16/cefeeg14/dffffdfffffefffffdffdfffffdffdffd",
  "ffffffffccfdg16/eg136/dffffddfdg27/7g10/7fffffddg13/dfffffdfffffffff5g16/dg23/dg17/cg1",
  "1/4g11/7fffffefffff5g23/dfffff7g11/dfff7g19/5g29/57ff7g14/ddfff5g24/5ddff55fd7fffffffd",
  "fff7g16/dffdg17/57fdg20/7ffffffdfffff7fdfffffdfffffdfffffffff7fffff7g135/"]

/-- Packed bitset 31 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask31 : Nat := sunMask% [
  "fffdg15/5f5dfff6fe6g26/6g11/64f7fceccfffeeeff7g11/e6eeffdfddffffffffcf6eg20/7e6ffff6ff",
  "6g19/6fff7fe7ffff6fefff766fff6f6ffffeeg17/effff77f7g33/ddg32/dfffff7f5dff7f5fffdfdg12/",
  "dg10/ddff7f7fffffffffdf7g135/eeefefff6fefe6ff6g11/7fffffffeefe7ff6ff7ffffffff6ef7g25/e",
  "6feg14/ef6eg124/dg12/ceffffdfffffeefffffff7fff7f5fdf7f4ffd7fffffff6ffdffff5e7f5fddffff",
  "ffff5ffdffffffff6ffeff5f5d7g26/efffffefffff6g10/5fff7fdfff7ff7ffffd6ff7g13/56g10/5g12/",
  "6ffff5fff7g37/eeff7fffffff5fff7f5dff7fffffffccffff5fffffcefe7f4cfeg20/4cffff5dg10/cfff",
  "fffdg13/dff7d7dg33/7ff7fffffff577f7g13/5ffdffffffff75fdg38/eefdg14/d7fdfff7ffffd7fdfff",
  "6ffffcffcfffffffff6fdfffefcffdffdffffffffeffeg14/effeffffdg15/6ecfffe6ff6g14/7ff7f46ff",
  "7fc6ffffff5fffffffffcf4g23/effff75f7g14/ddg40/dffffeffffffcffffefffffeeefffcccffffffff",
  "fdg11/eeeg35/cdefffddg14/5fff7fffffff4fff7fffffffcf4fff7f6f7g13/7ffdg16/dd7g38/7ff7g11",
  "/7f57dfffdg11/dfddffdfffff5ffdg11/dffffffffdfddg35/cffcffdg20/dfff7feffeffffff7ffffeff",
  "cfff7fcffcfffffeffdffdffffffffeffeg14/cffeg123/dg40/5fffff57fdfff7ff7ffffdg20/5g19/7d7",
  "g14/ddg15/df5fffffff7g11/7ff7ff7ff7ff7fddffffdfdfffffffffd5g10/dg12/7fffffddg30/eg23/d",
  "7fffff7fdfff7fecffffcffcffceceg10/ecffdffdffffffffcfcfffdd5f7fffffffdg18/effffeeffffee",
  "ff7g20/7ff7fefff7fffffffefffffeeg22/eefffff7ff7g41/7g13/7fff7f47fcffcfff7fefccffffffff",
  "47dfffffecg22/dd7fffffffefeg141/ddg16/dfffffdg12/dffffcfffffeffeffccfcfffffdffdffdffff",
  "ffffccfcg14/eg126/dg13/cffcd6dffe7feg14/7ffffff7fcffc5ffff7f7fffcfefffcfecffffecg15/7e",
  "g15/cf6eg123/ddg11/dfff5fdffff7ff7fffffff57fd7f5ddfff57fd7fffff7f5f5dffdfdfff555g22/5d",
  "dff55fd7fffffffdg20/eefdfffeffefeefffffff77ff7ff5ff7g13/7ffefff7fe7ffcfeffffffff5g12/e",
  "fefffdg13/eg121/"]

/-- Packed bitset 32 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask32 : Nat := sunMask% [
  "fffdg15/df7g51/dg29/dfdfffffffffdf7g22/eeg33/e7ffff6feffff6efffff7ffffeeg17/effff7g70/",
  "dfffff7f5dffff5fffdfdg12/dg10/ddff7g157/6feg25/eeff7ffeg14/7g25/eeg18/6eg124/dg18/dg26",
  "/5ffd7fffffff6ffdffff5f7fdfddffffffff5ffdffffffffefffff5f5f7g32/eg16/7g12/7ffffd6g16/d",
  "7g10/5g12/6ffff5fff7g49/dg17/ccg10/cfffffdg23/ccffffdg11/cg20/dff7f7dg33/7g10/777f7g13",
  "/5ffdfffffffff7fdg39/eg16/d7fdffffffffd7fdfff7g17/7fdffffffffdffdg26/eg23/6eeg27/46ff7",
  "fc6ffffff7fffffffffdf7g23/effff77f7g61/effffffcffffefffffeeefffddg10/dg11/eeeg203/dg35",
  "/dg36/dffdffdg41/effdfff7fdffdfffffeffdffdg26/dffeg170/5g14/dg40/7d7g31/dg35/ddffffdg2",
  "3/dg18/ddg54/d7fffffffdfff7fffffffcffcffdfdg11/eg17/cfffffdg118/7ff7g61/47fdffffffffef",
  "cdffffffff7fffffffecg22/dfffffffffefeg141/ddg16/dg18/dffffdg11/ddfdfffffdfffffdfffffff",
  "fdcfdg155/dg33/7fdfff7ffff7fffffcg14/cg15/7g16/cffeg140/5g29/57fd7g13/dfdfff5d5g22/5dd",
  "ff55fd7fffffffdg23/dfffeg14/7g22/7ffefff7ff7ffdg10/5g12/efffffdg13/eg121/"]

/-- Packed bitset 33 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask33 : Nat := sunMask% [
  "g19/dg77/efeg40/eeg27/6fffffe7ffff6feffff67fffff7ffffeeg17/eg75/dfffff7f5dff7f5fffdfdg",
  "23/ddg160/7g27/effffff6g11/7g28/eeg18/6eg158/7fffff5fdfff5ffdffffffff6ffdffff5fff5fddg",
  "63/eg16/dfffffdg12/7g16/d7g23/6g58/dfffffddg10/ccffffdfffffcfffffdg23/ccg16/cg20/dffff",
  "fdg77/dg38/eeg17/7fffff7ffffdffdg21/7fdg38/eg23/6feg27/4fffffcfffffff5fffffffffdf5g23/",
  "eg81/efffffefffffdg23/eg187/dg17/ddg34/ddg35/dffcffdg20/dfffffeg14/effffffffdffffffffe",
  "g32/cffeg164/7fffff5ffffff7g82/df7g33/ddffffdfdg34/7g70/dfffffefffffcffcffdfdg11/eg17/",
  "cg15/dg167/7fffff6ffdffffffffefcdffffffff7fffffffecg32/efeg378/dffdd7dg20/7ffffffffdff",
  "ffffff7f7fffdfffffdffffffffdg15/7g18/7g261/dg17/77fffff5g16/7ffffff7g171/"]

/-- Packed bitset 34 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask34 : Nat := sunMask% [
  "g141/effff6g28/e7ffffefefffff7fffef7ffffeeg17/eg42/dg32/dfffffffddff7f5fffffdg23/ddg14",
  "/dg149/e6ffeg26/6g12/eg27/eefeg14/efeeg149/effffffff7fffff5fdfff5ffdffffffff6ffdffff5f",
  "ffffddg69/7g16/dg12/7g16/77g23/7g46/eeg10/5fffffddg10/ccffff5fffffcfffff6cfeg20/4cg37/",
  "dfffffdg44/dg30/dfdg38/eg18/7fffff7g11/6ffffdffcfffffffffefdfffffcg17/eg14/effeg20/6ff",
  "fffeg23/5fffffcg17/ef6g23/eg81/efffffefffffeg23/eg59/7g11/7g13/6g82/7g18/dg17/ddg11/dg",
  "22/dg39/cffdg20/dg20/effffffffeffcg20/effeg14/cg167/7fffff5ffdfff7g82/dg24/7g16/dg36/7",
  "g70/dfffffefffffcffcffffdg11/ecg14/cfcg15/dg167/7fffff7g13/cfffffffff7fffffffeeg34/eg1",
  "41/dg23/dg17/dg12/cfdg21/cfeg155/dffff6dffeffeg14/7ffffffffdffe7ffff7f7fffcfefffefffff",
  "ffecg15/7eg15/cf6eg136/dfff7ffffff7g16/7ddfff7ffdffffffff7f5dffffffff75dg22/5ddg38/dff",
  "feffeg10/77fffff5g16/7ffefffffffffcfeg41/eg121/"]

/-- Packed bitset 35 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask35 : Nat := sunMask% [
  "g29/eg39/eg11/eg15/eg17/efeg23/6ffff6g28/e7ffff6fefff7f7fff6f7ffffeeg59/ddg32/dfffffff",
  "ddffff5fffffdg12/dg11/dg14/df7g135/eeefefff6fefeeffeg26/eg40/eefeg14/ef6eg137/eg11/eg1",
  "4/5fdfff5ffdffffffff6ffdffff5fffffddffffffff5ffdg57/7g16/dg11/d7g17/7g10/5g12/7g46/eg1",
  "1/5g17/ccg16/6cfeg20/4cg37/dfffffdg44/dg17/dffdfffffffffdfdg38/effdg15/7fffff7ffffdffd",
  "fff6g17/7fdfffffcffdffdffffffffeffeg14/effeg20/6fffffefffeg19/5fffffcg17/ef7g105/effff",
  "fefefffefcfffffffffdg11/eg43/ddg14/7g11/7g13/4g101/dg17/ddg23/dg47/cffcffdg41/effcffff",
  "ffffdffffffffdffdffffffffeffeg14/cffeg164/5fffff5ffdg11/dg20/5g53/dg35/ddffffdg23/dg12",
  "/7g70/dfffffecffffcffcffffdg11/eeffdffdffffffffdg17/dg167/7fffff5g11/efceffffffff6fdff",
  "fffeeg32/efeg141/dg23/dg17/dg12/cfcfffffdg15/cfcg155/cffffffffeffeg14/7ffffffffdfff5ff",
  "ff7fffffcfffffeffffffffcg15/7g16/cffeg140/7fdffff7g16/7ddfff7ffdg20/75dg22/5g40/dfffef",
  "fefeeffffffff7fffff7g16/7ffefffffffffefeffffffff5g32/eg121/"]

/-- Packed bitset 36 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask36 : Nat := sunMask% [
  "feccdff5fc4ffffffff55f5ff76ff6f77f7g19/5f4dffffffff7f4cff744ccf56ee4655fd7fffffff7e6f7",
  "fdddddffeeeff7cfe6ffeeffef5fef6ddfffffc6efffe6ff6f77g15/df7ff7fc6fff657eff557fff5cfeff",
  "feeefe57g10/7dffff5f7ff76c6eg12/dff5fddfddffff55ffdg13/5fff5g13/7fffff77fd5f5ffdffddfd",
  "ffffffffdffddg11/5f55ff5ff5ffff55g127/eeffffffffeeefe7fee7e7eeffeffff77feef76g10/77ffe",
  "fffffffff7ffff7ffffff7eff767fff7fffffff7eef7f7ffff77feefe7efe6g121/eeedcefdfccecfffcf4",
  "f6fde667feeff7g15/d57dd75f6dfff4ffcf4fede75d7ddf46efc6d5fddfffffff7e6fff557dd7666efeg1",
  "3/4ff47ecefcfeeefff666fffffffff64efc7ffffffff7f5f6d6fff667f6f676f676f6fcff6ef5f75ff5ff",
  "fffff7f6f5fffffd7e66fff6fff7g12/7ffffffcccffff6ff76f7fff755ff77g13/ccfff75df6f4fcf67f4",
  "cfeg19/5ccfffdddfffeccffe55ff7fffdfdfffff77ddffdff55fdg31/7f7fffff5f5f777f77ffffff57ff",
  "7755ffdfffffff7f5f5fffff7775ffff55ff7g14/cefcf446f5ffffffff77f7ff46f5fffffffd57f5f4f6f",
  "ffffffff67ef6f5f7fdf46ef4fd57f5fffffff7eff7fffffffe4fffff4ff6fefffcffdffceffffff46ce5e",
  "fffffff77ff7efefeeffffffd57f576c4fffff7fcfffffff5cffff46ef46dfffdfffffff5f5f7f5f5f5766",
  "4efecffeefeefcg14/ccdefeg12/cccffeffffffdffdffcfcdffeeffffefccffddddffffffffddfdffffff",
  "fffeefffffffffeddcffddffffefffdff5ff5fddffdfdfffdeeffffeffff7745g10/d5fd57effdfff5fc7f",
  "f5fcf7f5fcdfdfffd7g12/5dff5f7fff57f5fcfeg13/7ffffddg11/77f77f7ff7g13/d57dfffffffffdddf",
  "fddddff55ffff7fff7755fd7g14/55d7fff5dfffffffffeffcffeffc7dfffcf7cffdg12/7dg16/75dffff7",
  "fffef5dfff7fdffdffeffcffdffdfffffff7eg16/5cffeg128/5ff57ffffffddffdfffffffff7f7g13/df7",
  "f5fdffdfffffddfffffffdfffdf5ffff7f77f7g13/df7d57fdfdff5g132/efe6ffdefee7fff7g11/7fff4f",
  "46ffffffdd7df75f5dff6c7c4fcfccefffffff4ffef6fdfd5fffffff5dffffdfddff6c5cfe5fff7g12/7g1",
  "7/7ffffffff7f77g14/7g14/7g26/7fffff7ff7ff7g12/ccef5ff56g12/7fff77ffff776f7f66ffffffd57",
  "d5f4f7dfffefccf4fffff647dffc7fec6g18/dfff57fffcffcefeg129/cfcfeffffffdddfffeeffeefffff",
  "fdccfeeg12/cfcdfffcfcffefefefcccccfdfffdfdffddfffffffddcfdg13/ceffeffefdcffefefffcfcff",
  "f4ffdff7ff7ffffffff4ff4ffffffffdfdfffdfdfffffffff5fe6g14/5fd5ffffffffcfffff5fdfffcfcff",
  "f5fffffecfcffcffffcfefcfffffffe66f6g19/df7f5fcf4fffef7f6ffdcfefffffffcfef4fd57f5ffffff",
  "fde4fffffffffe5fffff4ff6g123/dddff5fdf7ddffdf55ffff777ff7fffff7f55fdfffffffd57dd7fd5df",
  "fffffffddddff55ddff5ffff7557fffffffff5f5fffd55fd7ffffff55g17/dffeeddfffe7f6f66ffffffff",
  "7f77g11/77d5ffff7ffef5f4f675f4fef57ff77757f7fffffffdd4fffdfdfff77fffe7fff6g121/"]

/-- Packed bitset 37 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask37 : Nat := sunMask% [
  "ffccg15/5df5ff7fff7f77f7g21/eg11/4ffff54eefffee6ff7fd7fffffffff6f7ffdfddfffeefffdg23/c",
  "eefffe7ffff77g17/7ffffceffff57g12/effffeefff7g11/dffffff7ffffc6eg27/7g20/dg20/7fd5ffff",
  "dfffdg26/5fffff5ff5fffff5g147/efefffffffff7ffff76g11/7g28/76ffff7ffffffffefffffffff7ff",
  "fffeg129/dfeg10/cfffffdeffffeeg31/dffdffffffffdffdfffffc6fdfddg14/dfdfffffefeg19/eefef",
  "feeffff66g10/7efdg14/deg11/6f77ff6fcfffef5ff5ff5g11/5fffffd7f66g28/ccffffefffefffffff5",
  "ff7g14/ccffff5df7fffcffff5g23/ccffffdg11/dg20/dff57g41/7f5fff7f77g11/7f5ffdfffffffff7f",
  "5g32/eefcff56g11/7fffff6f5ffffffff7ffffffeg11/efffff7fdfffef6ff5ff5ffffffffeff7g14/6g2",
  "3/7ff5ffffffff77ff7g13/57ff7ffffffff7g10/dffffffff57ffffdg11/7fff7ff7g15/eg17/efeg44/e",
  "eg28/eg37/dfffffdg11/77f5g11/5fdf7fffffff7ff7ffffdf7f5ffdfffffd7g22/57f5g38/77f7ff7g14",
  "/5fdg17/dfff5ffffffff77f5fd7g14/7fffffffdg24/cffdffdg12/7g17/7g17/7ffffdfffffcffdffdg2",
  "6/dg187/dg45/dfdg142/efeeffff7g15/6f76g20/7f7fffeeg11/efeg25/e7efeg46/77g56/7fffff7ff7",
  "ff7g58/57g22/47ffffffeg33/eg143/ddffffeg11/deffeg14/cffffdffffffeg28/dcg16/eg17/efffff",
  "4ffdff7g11/5ffdffffffffdfffffdg29/5ffdffffffffdg11/cfffff5ffffffcg11/efdffffffffe6f6g2",
  "1/7fffffcfffff7f7fffcg13/5fff7f5fffffffff4g10/dfffffdg140/dff5fffff77ff7fffff7f57fdfff",
  "fffff57df7g15/dfff5fffffffff7f5g12/7ffff57fd7fffffff5g23/dffffffff7fffffffff7f7g15/dff",
  "ff7ffffff5f7fff5fffffff7fff7f7fffffffff5g141/"]

/-- Packed bitset 38 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask38 : Nat := sunMask% [
  "fffdg15/5dfdffffff7g26/7g11/7ffff55dfffffffff7g12/7ffffddddffffffffdg24/eefffe6ff6g23/",
  "7fe6ffff77g10/efeffffeeg22/7ff7g31/5g41/7fddffffdfffdfdg12/dg11/dg14/5g127/eg17/efeffe",
  "g26/7ffeg14/7g25/eeffffffff7fffffffffeg125/dfeg16/deffffeeg31/7ffdffffffffdfddffffffff",
  "5ffdg14/5fdf7g32/efffff6g10/7g12/7ffffd6g17/6g10/5g12/7ffffffff7g31/ccffffeg11/dg17/cc",
  "g11/effffdg23/ccffffdg11/dg20/dff5g36/7fffffffdfff7ff7g13/5ffdfffffffff7fdffffff7g32/e",
  "g17/7fdfffffffff7fffff6g17/7fdffffffffdffdffffffffeg17/eg23/7eeg27/57ff7fc6fffff7g10/c",
  "ffffffeg23/7ff7fffffffffefffffcg33/ddg17/cg11/eefffdddg22/eg37/dfffffdg14/5g11/5fff7ff",
  "fffff7fffffffff7g34/d7g41/7g19/dg11/dfdfffdfdfff5g62/dffdffdg32/dg11/dfff7fdffdfffffef",
  "fdffdg26/dg402/dfd7fffffffdfff7ffdffffdffdfffecg11/efffdffdg15/ddg52/7ff7g62/7ff7g61/5",
  "7g12/ddffffffff47ffffffecg32/eg143/ddffffeffeefffffffddg17/dffffdg20/dfffffdffffffffdc",
  "fdg14/eg23/4ffdg14/5ffdffffffffdfffffdg11/dg17/5ffdffffffffcg17/5g20/dffffffffe7feg21/",
  "7fffff5fffff7ffffdg14/dfffffdfffffffff5g16/5g140/dff5ffffff7ff7g19/57ff7g15/dfff5ddfff",
  "ffffff5g12/5ffff55fd7fffffff5g23/dg18/7ff7g19/7ffffff7ff7ffdg10/5g12/7g141/"]

/-- Packed bitset 39 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask39 : Nat := sunMask% [
  "fffffff7feeg18/6g26/6g12/efff77g10/7g11/e6g16/effefffeffef7fef6g13/e7g23/7ff7fe6ffff7f",
  "efff7fffffefeffffeefff7g18/7ff7g16/dff5ffdg29/dg20/7fddffffdg30/dff7ffdffffffff5g127/e",
  "g21/eeffeg23/7ffeg14/7g25/eeg16/effeg124/ddffdfccfffffcg11/eg20/5ffdffffffff6ffdffffde",
  "fffffdffffffff5fddg14/5fddg20/dffffffeg11/6g10/5g12/7ffffd6g17/6g10/5g21/7g23/7g13/eff",
  "f7fffffff5g17/ccg13/e7f6cfeg20/ccffffddg19/dffffff7ffffdg39/7g10/7fff7g13/5ffdffffffff",
  "f5fdg56/d7fdffffffff5ffdfff6g10/7ffffff7fdfffffdff5ffdg26/6g11/dfffeg37/57ff7fc6g16/eg",
  "24/7fffff7ff7g15/cg33/dg31/eg15/dfdg10/eg25/dff7ffdfffffdg20/7g11/7fff7fffffff7fcfff7f",
  "ef7g34/d7g19/7g21/7g19/dg11/dfdfffdfdfff7g13/dg39/effe7ffffcg47/effdfff7ffffdfffffeffd",
  "ffdffffffffeg17/cffeg128/dffd7g38/7fdg32/77g20/7g139/efeeg42/7fffffffeffeffffeeg10/eg6",
  "7/7g68/7fffff7ff7g19/5fff6g17/7g19/dg11/efcfffffffff67ffffffeg25/7fffffffeg131/dg29/dg",
  "18/effffdffffffffefffcfcfffffdfffffdfffffffffcfdg26/efffffefeg21/7g29/7feeg14/7g11/eg1",
  "7/7ffffffdfdffcffffffffcffffffffeffeg21/7fdfff5g10/dg14/cfffffdffffffffe5g16/4ffeg123/",
  "dddff5fdf7ffffdfffffffff7ff7fffffff57fdffffffff57fd7fddg10/dfdg15/dg12/5ffff55ff7fffff",
  "ff5g30/efeeffffffff7g22/7ffefffffe7ffefeffffffff57g11/eg19/eg121/"]

/-- Packed bitset 40 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask40 : Nat := sunMask% [
  "ffeefff7g21/6g26/efffffffff7ffeff766eff77fff777g11/e6g10/eefff7eg11/5g17/e7g23/7ffffce",
  "ffff57fff77ffff7ffefffeeeff77g11/dffffff7ffffd7g13/dffdfddfdg23/7fffdg19/77fddf5ffdffd",
  "dg26/dfdfffdff5ffff55g127/eg21/eg15/eg11/7g12/7g11/7ffff77g12/eg15/e7eg124/efeddefdfdd",
  "fcfffcfffffff6efffeg24/dfedfff5ffdffffdeffdffdf46effef5fdg14/d5fddff6effeg13/dfff7eeef",
  "ffffffff6e6fffffffff65eg15/edefff7f7g16/6efff75g21/7f66fff6g16/7g13/efffefffffff5g17/c",
  "cfffffffffcffffff4efeg20/ccfffdddffffcfffeffffffffdfdffffff7dfffdg47/df77fff7ffffff77f",
  "ff7f5g12/5fdg13/55g17/eefdg21/efdfffffffddg16/67ffff5f7fdf46ffdff57g28/5g11/dg40/d57ff",
  "7fddg15/5dffff57fff7g14/7fffff5ff7ffdg12/eg65/eg28/eg28/7ffdfffffdg19/67g11/7fff7effdf",
  "ff7fffffffcf7f7fefffffff7g16/dfffffd7f7fffeg13/7g21/7g18/d5g17/dfdff55ffff7ffff775fdg1",
  "5/5dg25/d7g54/7dfff7ffffdffeffcffdg11/eg16/5cg131/dffdg37/dfffffdfffffffffdfffffffdfff",
  "dfdg35/dg139/efeeg20/6ffeg18/7f7fffeffeefffffff6ffefeg26/7ffe7g103/7fffff7fffff7g16/7f",
  "ff7g12/7g48/67ffff7fef6g31/eg148/eg13/cg15/cfcffffdg16/dg19/cg15/cfffffffffdffffffffeg",
  "23/5ffdffffffffdfffffdg11/5ffeg14/5g11/dfffffdfffffdfffff5ffffffcfdfffffffefefdfffffff",
  "ee6feg19/df7fffcfcfffff7ffffdg10/dfffdffdg12/4g10/dfffffdg127/ddff5fdf7dfffdfffffff7f7",
  "ff7fffffff57fdfffffffd57ff7g12/ddfdffffffff5ffff775g12/7fffd57ff7ffffff75g28/7f7g11/7g",
  "16/dfffff7ffff5g17/757g22/7ffff7g125/"]

/-- Packed bitset 41 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask41 : Nat := sunMask% [
  "g120/aca8fa2160f27028f2f8f8fa2820f2fc64ff2020f2a42ff2bf3ff320a4fbe46cf675f5ff60a4f7202",
  "0ff31f1fbffffffff38f2b021f6f1f1f32062ffd9f9df20f14640f9d603f14e2ff36ff8f54646f54e85f1f",
  "effffff00f3f764f54f04f546c0f166ffffff39ff5ffffffff4f94e80f146f1f1ff00f3cfc88c8a6040426",
  "22bfa51f113580422f8000240200fc410f2f53f1b4180f367666644f0c240000644200e7191fffffffff60",
  "f82c00186f1f1f3c5420f9aa8cb726062f22af2dff446fa20f2fa2282f2200296a0f2933f1357e4f7776f4",
  "657f1135220061fbf1b33331bfffffff66c46fa318ff3f3f312f20ffcf89fa66272f4289f04ff120c0072f",
  "cccdeffffff8c89fa957f932680f3e4f456ffffff44003604201ag13/e0812c40116fffffffccedfaaaeaf",
  "a8cccf44ff8f00f44f0804ffff040fa0f40fc44cff913f1f0f84ff66c44ff4f48f59151f0024ffb1155g13",
  "/81050ff1f7ff00460fecccff7c4cf7e46cf766feff6c4cfffcccff646ff7e4fcf7f57ff76cccf76c4cf7f",
  "ffffff44ef764fcff755dfffffffff44df7e45df7f5fdf7755ffffc888f204066c8a8ce88f88e080066fc5",
  "447913117ffffff913f5f0080f7ffffff0ff806408406g19/40c06800106f1f1f7ffffffccfdce6fc546dc",
  "eccef4f5464c4466fcccee666666g12/54e4f7ffffff44f546fcfecec4644ef5555ffffffff45c46ffffff",
  "fdf5f744464f889f8effffff4c6f8a00ff0aff0f2af90f0f082f0a850ffa91ff1b008fffeccfce04ff4a48",
  "0f0e446f4e311f1ffffffff40f0a800ffef1fffbf44f0f88aeff204ff2402ff282f2f288aafaf806f288fa",
  "faf402f299bffb00c2fbffffff04f2f258f2f640f2fa3313fffffffff40af28003f6f1f3f30042ffc8f8ae",
  "ffffff4f2fa640f0a65f33b7ff2426402f6fc522f6ff3f3f4fb0f7646f6e46f02e502026ffffff71b1bfff",
  "fffff42826c66567fff5ff51733faa888e224146733fd723f886fffffffe444e222006e66ff6b33f172f80",
  "f76644f626f006722226a222feb3511ffffffff60806af1106g12/889faf22424f4028f201f0f6080222ff",
  "f4c60822f28424f2953f1346c4f76444568cf88b400f4e08300b31191ffffffff4f882800106f9f9fb02f2",
  "0fccceef6c4647ffffff4cf647ccdeeffc6e47cc66ffcc46f7ddffdf4dd7f76f6e476cf6475fdf57fc664f",
  "fddfdffffffffe4e47cc4f4ffff7f74c5ecfefeeef2f40cf4f698f8ff00f0f402fff404f0f600fffffff9f",
  "7f1f8fc0ff6fff4f8ff00f4f400f0f6fff3ff33fffffffffc82f8f410ffff1ff2f662f8c8aaa244242442a",
  "82ffffff2a2222f80a02ffffff8402f2d57f5f0082ffeccececffa8a4202060022fa31131bfffffff40a42",
  "80f316ffffff0452ffccccce644446ff7ccf54f6466e6666fccccec4f446f444f6d5fff744c4f7f44f56cc",
  "f44f44f5fefe644e755f5ffffffffe6e67cc4df6f5f5fff4466fd9f99baa406f597d930af00288c8aaffc0",
  "f20860228e40f2997ff708c0ff6c4f4f4ef0024f41060cf00af9511bfffffffc488f88c9fefff1f308420f",
  "fddddff04443f06c83f0ff02fb26a6ff0402f0f60ff504f2f13f13f084f3f46446f6f62aff050ef22f2ag1",
  "3/40cf2f88d8ef9fdfbffffff88c8af2048724028af44fc66080826f898aaffffff8428f291ff3300c8f3f",
  "44ce6ffffff400826c4fc6eg13/4083f800926f1f9f388caaf8888aa22f04250289280f012090823f80802",
  "4030028420f2913f3300f0ff6644f66ffc46d88a8effffff31115ffffffff4880a820f86f1fffb00420fff",
  "bb9fa9cadb41baa345f647199333f9f2271fa20385e6f391bf3301c2f365c64705f30341862701a60b3b93",
  "1bfffffff78a07fffffff9f3fb01cf5ffafaaefaf27bf6feeef2f2aafbf22afaf2fff2f22afffffff3ffbb",
  "f2f6fbfefffef6f22afef66ef6f22af3f33bfffffffefaaaf2f32ef3f3fbf6f23f988c8f3041ff72288f1f",
  "f00f58002ffc444f12226f9400ff913f1f1080ff74644f9cf88fd888ff14200f31111ffffffff4080fb801",
  "0ff1ffff30420f8c888a26626244f89f45fa0a4c0222fc00f20c20828c10ff957f531ca0f366444624f002",
  "f4040e04300ag13/73b33f4454ef5f1f30d420ff8888a31f153553993f4f0023a2a22f8888f9020f29400f",
  "2953f535084f374c44734f80250000650200ab99ffbfffffff40822900ff6ffffff104f4f88aa9a206142f",
  "fffff00f0021f2022ffa88a133113c420f2ffffff00a1f3f464c706f002e8e98effffff313f1bfffffffca",
  "88a822106f1f1f32f6a2g121/"]

/-- Packed bitset 42 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask42 : Nat := sunMask% [
  "g120/a8a8fa2060f26028f2f8f8fa2820f2fc64ff2020f2a42ff2bf3ff320a0f36464f675f5f76020f6202",
  "0ff31f1fbffffffff28f2a021f6f1f1f32062ff99f9df20f14640f9c600f1462ff36ff8f14644f54684f1f",
  "6ffffff00f1f764f54f04f14640f146ffffff31ff5ffffffff4f94680f146f1f1f700f34fc8888a6040426",
  "22af251f113480022f8000240200fc400f2d13f134080f366666644f00240000640200a7111fbfffffff40",
  "f02c00106f1f1f340420f9aa88a326042722af25ff446fa20f2fa2002f220029620f2933f1356e4f7766f4",
  "617f113522006133f1b33311bfffffff66c46f2210ff3f3f312620ffcf89f266272f4289f04ff120c0032f",
  "cccdeffffff8c88fa953f130480f364f456ffffff44001604201ag13/40812840116fffffffccedfaaaeaf",
  "a8cccf40ff8f00f40f0804ffff040f00f40fc444ff913f1f0f84ff64444ff4f40f51151f0024ff31151g13",
  "/80050ff1f5ff00460fecccff644cf7646cf766fef76c4cf7fcccff646ff7e4fcf7f57ff764ccf7644cf7f",
  "ffffff44cf764fcff755dfffffffff44cf7e44df7f5fdf7755ffff8888e204046c8a88e88f88e080026fc4",
  "446113117ffffff913f170080f7ffffff0ff006400006g19/40806800106f1f1f7ffffffccfcce6f4446cc",
  "eccef4f4464c4466fcccce666666g12/44c4f7ffffff44f446fcfcce44644e75555ffffffff44c46ffffff",
  "f5f5f744464f888f8affffff402f8a00ff0aff0f2af80f0f002f0a840ffa91ff1b008ffbeccfce04ff0a40",
  "0f0e446f4e311f1bfffffff40f0a800ffef1fffbf04f0f888aff204ff2402ff200f2f2888afaf802f288fa",
  "faf402f299bffb0082f3ffffff04f2f240f2f600f2fa3113fbfffffff40af28003f6f1f3f30042ffc8f8ae",
  "ffffff4f2fa640f0265f3137ff2026402f26c420f6df3f374fa0f7646f6644f026402026ffffff71313fff",
  "fffff42826c46566fff5f751733faa888e224046733f9722f006fffffffe4446222006e64ff6b33f172f80",
  "f76644f626f0066222262222fe33111ffffffff60806af0106g12/888f8f20404f4028f200f0f2080022ff",
  "f4460020f28400f2913f1344c4f76444468cf88a400f0600200a31111bfffffff4f802800106f9f9fb00f2",
  "0fcccecf6c4647ffffff4cf647ccceeffc46474c66f7cc46f7ddffdf4cc6f76f46474cf6475d5757fc664f",
  "fddfdffffffffc4e47cc4747fdf7f74c464fefeeef2f404f4f688f0ff00f0f402fff400f0f600fffffff9f",
  "7f1f0fc0ff6fff4f0ff00f4f400f0f6fff3ff11fffffffff480f8f410ffff1ff2f622f888a8a204242402a",
  "82ffffff2a2222f80202ffffff8402f2d57f570082ffeccece8ffa8a4002060022fa31131bfffffff40a02",
  "80f306ffffff0042ffccccce644446ff6ccf44f4466e6666fcccce44f446f444f6d57ff744c4f7f44f4644",
  "f44f44f4f6f4644e755f5ffffffff66e66c445f6f5f5f7f4464f99d99b28404f59799308f00288c8aaff40",
  "f20860028c40f2997ff308c0ff6c4f4f0cf0024f400608f00af9511bfffffffc480f88c9fefff1f308420f",
  "fddddff04442f02c82f0ff02fa2622ff0402f0f40ff404f2f13f13f084f3f44446f6f622ff0406f22f2ag1",
  "3/40cf2f88d8ef9fdfbffffff8888af2048624028af44fc66080822f888aaffffff8408f291ff330088f3f",
  "44c66ffffff40082644fc6eg13/4082f800926f1f9f388caaf88888a20f04240288200f002080022f80002",
  "0020028400f2913f1300f0ff6444f64ff446c8888effffff31111bfffffff40802800f06f1fff300420fff",
  "9b9ba9cacb41aa8345f647199333f9f2030fa2038582f391bf130182f365c64705f20341820701a20b3193",
  "1bfffffff58a03fffffff1f3f301cf0ffafaaaf2f26af6feeef2f22afaf22afaf2fff2f22afffffff3ff3b",
  "f2f2fbfefeeef6f22af6f66ef2f22af3f33bfffffffefaaaf2f32ef3f3fbf2f22f98888f3040ff50288f1f",
  "f00f18002ffc444f10200f9400ff913f1f1080ff74444f9cf88fd888ff10200f31111ffffffff4080f9001",
  "0ff1ffff10420f8c888a26626244f88f04f0020c0022fc00f20420028400ff953f130480f364444604f002",
  "f4000604200ag13/73b33f44546f5f1f304420f98888a31f153513993f0f0023a2222f8888f1020f29400f",
  "2913f131080f374444614f00250000610200ab99ffbfffffff40802900ff6ffffff104f0f88a88a206042f",
  "fffff00f0020f2022ffa88a1131138420f2ffffff00a0f3f4644604f002c8a88effffff313f1bfffffffca",
  "88a802106f1f1f32f622g121/"]

/-- Packed bitset 43 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask43 : Nat := sunMask% [
  "g120/aca8fa2160f27028f2f8f8fa2820f2fc64ff2020f2a42ff2bf3ff320a4fbe46cf675f5ff60a4f7202",
  "0ff31f1fbffffffff38f2b021f6f1f1f32062ffd9f9df20f14640f9d603f14e2ff36ff8f54646f54e85f1f",
  "effffff00f3f764f54f04f546c0f166ffffff39ff5ffffffff4f94e80f146f1f1ff00f3cfc88c8a6040426",
  "22bfa51f113580422f8000240200fc410f2f53f1b4180f367666644f0c240000644200e7191fffffffff60",
  "f82c00186f1f1f3c5420f9aa8cb726062722af25ff446fa20f2fa2282f2200296a0f2933f1357e4f7776f4",
  "657f1135220061fbf1b33331bfffffff66c46fa318ff3f3f312f20ffcf89f266272f4289f04ff120c0072f",
  "cccdeffffff8c89fa957f932680f3e4f456ffffff44003604201ag13/e0812c40116fffffffccedfaaaeaf",
  "a8cccf44ff8f00f44f0804ffff040fa0f40fc44cff913f1f0f84ff66c44ff4f48f59151f0024ffb1155g13",
  "/81050ff1f7ff00460fecccff7c4cf7646cf766feff6c4cfffcccff646ff7e4fcf7f57ff76cccf76c4cf7f",
  "ffffff44ef764fcff755dfffffffff44df7e45df7f5fdf7755ffffc888f204066c8a8ce88f88e080066fc5",
  "447913117ffffff913f5f0080f7ffffff0ff806408406g19/40c06800106f1f1f7ffffffccfdce6fc546dc",
  "eccef4f5464c4466fcccee666666g12/54e4f7ffffff44f546fcfecec4644ef5555ffffffff45c46ffffff",
  "fdf5f744464f889f8effffff4c6f8a00ff0aff0f2af90f0f082f0a850ffa91ff1b008fffeccfce04ff4a48",
  "0f0e446f4e311f1ffffffff40f0a800ffef1fffbf44f0f88aeff204ff2402ff202f2f288aafaf806f288fa",
  "faf402f299bffb00c2fbffffff04f2f258f2f640f2fa3313fffffffff40af28003f6f1f3f30042ffc8f8ae",
  "ffffff4f2fa640f0a65f33b7ff2426402f6fc522f6ff3f3f4fb0f7646f6e46f02e502026ffffff71b1bfff",
  "fffff42826c66567fff5ff51733faa888e224146733fd723f886fffffffe444e222006e66ff6b33f172f80",
  "f76644f626f006722226a222feb3511ffffffff60806af1106g12/889faf22424f4028f201f0f6080222ff",
  "f4c60822f28424f2953f1346c4f76444568cf88b400f4e08300b31191ffffffff4f882800106f9f9fb02f2",
  "0fccceef6c4647ffffff4cf647ccdeeffc6e47cc66ffcc46f7ddffdf4dd7f76f6e476cf6475fdf57fc664f",
  "fddfdffffffffe4e47cc4f4ffff7f74c5ecfefeeef2f40cf4f698f0ff00f0f402fff404f0f600fffffff9f",
  "7f1f8fc0ff6fff4f8ff00f4f400f0f6fff3ff33fffffffffc82f8f410ffff1ff2f662f8c8aaa244242442a",
  "82ffffff2a2222f80a02ffffff8402f2d57f5f0082ffeccececffa8a4202060022fa31131bfffffff40a42",
  "80f316ffffff0452ffccccce644446ff7ccf54f6466e6666fccccec4f446f444f6d5fff744c4f7f44f56cc",
  "f44f44f5fefe644e755f5ffffffffe6e67cc4df6f5f5fff4466fd9f99b2a406f597d930af00288c8aaffc0",
  "f20860228e40f2997ff708c0ff6c4f4f4ef0024f41060cf00af9511bfffffffc488f88c9fefff1f308420f",
  "fddddff04443f06c83f0ff02fb26a6ff0402f0f60ff504f2f13f13f084f3f46446f6f62aff050ef22f2ag1",
  "3/40cf2f88d8ef9fdfbffffff88c8af2048724028af44fc66080826f898aaffffff8428f291ff3300c8f3f",
  "44ce6ffffff400826c4fc6eg13/4083f800926f1f9f388caaf8888aa22f04250289200f012090823f80802",
  "4030028420f2913f3300f0ff6644f66ffc46d88a8effffff31115ffffffff4880a820f86f1fffb00420fff",
  "bb9fa9cadb41baa345f647199333f9f2271fa20385e6f391bf3301c2f365c64705f30341862701a60b3b93",
  "1bfffffff78a07fffffff9f3fb01cf5ffafaaefaf27bf6feeef2f2aafbf22afaf2fff2f22afffffff3ffbb",
  "f2f6fbfefffef6f22afef66ef6f22af3f33bfffffffefaaaf2f32ef3f3fbf6f23f988c8f3041ff72288f1f",
  "f00f58002ffc444f12226f9400ff913f1f1080ff74644f9cf88fd888ff14200f31111ffffffff4080fb801",
  "0ff1ffff30420f8c888a26626244f89f45fa0a4c0222fc00f20c20828c10ff957f531ca0f366444624f002",
  "f4040e04300ag13/73b33f4454ef5f1f30d420ff8888a31f153553993f4f0023a2a22f8888f9020f29400f",
  "2953f535084f374c44734f80250000650200ab99ffbfffffff40822900ff6ffffff104f4f88aa9a206142f",
  "fffff00f0021f2022ffa88a133113c420f2ffffff00a1f3f464c706f002e8e98effffff313f1bfffffffca",
  "88a822106f1f1f32f6a2g121/"]

/-- Packed bitset 44 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask44 : Nat := sunMask% [
  "g120/ecfcffe56cfffcecfffcffff6c76ffffffff7575fffcefffff7ffffcefffe56cff75f5ff66f6ff746",
  "eff77g18/75fff5f5ff75f7fffdffdff5fddfddfddg19/5fffdg13/7fffff77ffdfdff5ffd5g23/dffdfd5",
  "f5dff5f5ff55f7dg123/eeef7e6eeefeeefefff6fffe67fefffffffff7fffeeefeff7fffffe6ffffffff7f",
  "f7fffffeef7fffff7ff7fffffffffe6feeff77fffff7ff7effeg121/eeefffedcccfcfffcf6cf6ff4c6g16",
  "/44cffd57fdf4fc4fff6f4effffdef5d57df546ffff555dg13/d555dff5f7g14/7c4ffffdffffeeffff6c6",
  "fffffffff757g10/57fff6dcfff6c4g11/4ffff4ffff755g10/cg11/5ffff7g11/77dfffcceeceecffff6c",
  "f6eefffffff5f7dg13/5cc6ffffffff4ffeeef4c6eg20/ccfcefffffff5g13/ddfffdfffddfddff5f7g14/",
  "7777g14/5df7ffffffff55f5fffffffff57fdff5fddfffffffff5fdg10/5ff55f7dfefffdfffffffffefdf",
  "6g21/dfff6fffdfffdf4fefffffffffcfffff5f7fdf5fffdf7f7fdg13/df7g13/dfedefffe44ffffdfffff",
  "6f7ffcceffeg13/c4ffeddffff5dd7g11/7fe5cf7ff54fffe7757fffffffffd5ffef5f7fff5f7fffff7ffe",
  "cfceeg13/dffffdg11/557ffff56ffeffffff5ff5ffecefef67f6ef5577ffffffff75f5fffffffffeefeed",
  "775fffffdff55f7ffffffde77ffdfffffdf7g17/77fffff7fffef7ffdf6ffcff67fcff6ffcfefffffff7ff",
  "fff7fddg11/deffffdg14/dffff77dfdg14/dg17/5fdffd7ffffdffdffffdddfddfdff55ffdf7dffff75fd",
  "dg13/d5dfdfffffff57ffdffcefff7d5fdfffffff7cffffdcg17/cefffddffdf5ddfff7f6fef7dffef5fdf",
  "dffc6fcffddfdffffffffe4fcg13/5cffcfffffff6fffdfcfefdfffffff4f6fffffffff5f7fdfffffffdf7",
  "fdfcfcfffffffffefffffefefff5f7fff7g13/cfffdg11/6g11/646eeeffefceffffffeeeeeeg13/66efed",
  "f7fdfcceefffeeeffcffeee46efcf56eefef777g14/d5f7dfffffff44f6fffffffffd5dfffffddf7df7ff7",
  "f77ffffffffddf5dfff7fffddffff5dd5fffd5fdfddfdffddf7ffffffdf7d5fdfffffffff7fffdd5dg20/e",
  "e6eefffffff7ff7g21/e6efeff7fff7ff7ff6e7fefeffeee6f67ff7ffeeeg13/e7g12/7ff7ffffffffdfff",
  "f6efffcfceffcffffff6feffffffffdf7dfffeffffd7fdffde4g12/efffefcg20/c6ffffdfffffdfdfffff",
  "ffffdecff644ffedcecff64feff4cfefeg13/6fffeffffff4fccfffeccffffffff444fffd4fefeg13/c4g1",
  "0/5fdffcefeffeffeeg19/6ffeffffffff7ffffffffefeg15/6ff6ffeeefffeefffffff7g15/eeg12/6ff6",
  "efffffffedceffcdffefedfeffdg11/dffffffdffffddffffefeefffdeecfffffefcdceefddefcfffdfdff",
  "fffffffcfcffffffffdffffcdffdffefeeffefffffefeeg10/7fffffffff7g17/ef6g11/eeffffffff6fee",
  "ff7f7fffffffffeffeff7f7fffffffff7f7fffeefcff64ffffeefcfffffffde6feg14/44fffd57fdfddfff",
  "ff76fefddffefdfffffd76fcff55fdffffffffc4fcffffffff5fffff4ffcg122/dfdff75fdffddfdfff5ff",
  "ff7f7fffffffffd575fff55dffd5ffff5dd5fff7f7fffdfdffffffff5d7ffffdg11/d5fffd55fffffffff5",
  "5ffffedfffef76feeffffffeffeff5f66eeffffffff75fff57ffeffffff6de5fff766ef4ff4eeedefeffff",
  "fff757g10/defeefffffff5fdff6fffeg121/"]

/-- Packed bitset 45 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask45 : Nat := sunMask% [
  "g121/efffff5fffffdg11/eg11/7g17/cfffff5ffff75ffff7ffffffeffff77g23/dg14/dff5ffdfddg22/",
  "7fffdg19/77ffdfdfffffdg24/dffdfddffdff5ffff55g128/effeffeefefffefffffffefffeg36/7g11/7",
  "fffff7g12/effeeg12/7effeg133/cfffcfffffff6g23/d5ffdfdffffff7ffffffffefffffdf57fffff5g1",
  "6/d5ffdff7g17/cg17/eg10/75g16/edffff7dg17/6ffff75g11/cg11/7g17/7g17/effeefffffff5g17/c",
  "g10/cffffef6ffeg24/efffffff5g14/dfffffffddffdg49/55g11/7ffdff5g14/dg13/5fffdfefffdg11/",
  "dg23/dfffffffdfffdg13/cg11/5fffdg19/dg15/dffffffff7g40/ddffffddg16/5fffff57ffff77g11/d",
  "fffff7g53/dg23/dg23/dg15/eg13/dffffffffdff7ffdfffffdg19/77g11/7ffdfeffffff7g23/7g14/df",
  "ffffdg20/7g40/d7g17/dffff57ffdf7fffff77g17/5ffdg259/e4ffeeg12/eeffeeg18/dfffdfdcg16/46",
  "ffcf5ffffef7g28/4g135/eg49/7fffffefffeeffffff7fffeeg30/7g18/dg23/dffdffffffffdffdg23/d",
  "g20/dfffffdfffffdg17/6fffeg12/7efffeg42/76fffff6fffeg31/effffefffeg19/6g11/7g29/6fffee",
  "ffffefffffff7g15/eeg24/efffffcg41/eg17/cfffffdg35/cffffffeffeffffffffeffeg20/7g17/eg14",
  "/eg14/7g29/7fffffeffdffeffffffffdffffffffeg22/dfffdfddg11/dg10/dfffdffdg11/cffdfffffff",
  "fdfffffeg131/5ffffddg10/7g12/5g10/d5fffffdg11/dg10/5ffffffdg16/d5g10/55ffffeg23/7fffeg",
  "25/edfffff7ffff5fffffefffefffffff75g14/effffffff7ffff6fffeg121/"]

/-- Packed bitset 46 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask46 : Nat := sunMask% [
  "g127/7g11/efffffe7g28/eeffff7feff77f7ff66f6fffeeeff77g18/77g21/5ffdfffffdg19/7fffdg13/",
  "7fffff77ffdffff5g30/dff5f5dfffffff75f7dg134/eeefefff6fffe6ffefffffffff7fffefefefffffff",
  "fe7g11/7g17/7fffffffffe6g16/eg131/dfddfefffcf6ff7ff6eg17/4fcfff5ffdf7ff5fff6f4fffffdeg",
  "14/5fddg14/5ffdg20/dg10/efffff6f7fffffffff75g16/6dffff6g18/7ffff75g28/7g23/ecfffffeg11",
  "/5g17/ccfffffffffefffeff6cfeg20/ccfeg35/dff5f7g32/7ff7ffffffff75f7fffffffff7fffff5ffdf",
  "ffffffff5fdg13/75f7dg19/6g21/dfff7fffffffdf6fefffffffffeg11/7fffdf7f7fdg15/7g22/5g11/6",
  "g23/e4ffefdffff7dd7g14/7ef7fffeffffffdg11/5ffffff7g57/dfffefffffffffdffedffffeffeg15/d",
  "fdg27/dg11/7ffdfffffdf7g17/77fffff7fffef7ffdfeffdff67fcfffffcfffffffff7fffffffddg17/dg",
  "20/7g35/5fdfff7g13/ddffdfdff77ffdf7fffff7ffddg14/5dfdg23/dfffffff7cfffffeg17/cefffffff",
  "ff7fdfffffffeffdffefffdfdfffefdffddfdffffffffe6feg13/7cffcg128/5g36/7fffffffdg19/77ffd",
  "ffffffff77g18/7dg10/7g140/7g24/eefffffffff7ff7ff6effefeffeefffffff7ffeeg52/cfffcffffff",
  "6g22/dffdfffe7g16/efdg20/c6ffffdg23/5g16/7g18/7fffeffffff7ffdfffffcffffffff67fffff7feg",
  "35/eg129/dg11/dg23/dg10/effffffdffcfffffefefcfefffffdfffdg11/cfcg17/dg14/efeeg20/7g31/",
  "eeg26/effeff7g11/7g18/efcffffffffeefeg15/5fffffffdffdg11/dg12/efcg14/e4fcg14/cffcg128/",
  "7fdfffffdfff7ffff7f7g10/775fff75ffff7ffffffd5g11/dffffffff7g19/5fffffdfffffffff77g28/7",
  "f6feeffffffff75ffff7fffffffff7df5fff7ffef7ff5efffefefffffff757g27/7fffeg121/"]

/-- Packed bitset 47 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask47 : Nat := sunMask% [
  "g128/7g15/7g14/7g26/7ff7ff7fffff7fffff7g42/dfdffddfddg23/dg13/7fffffffffdfdffdffdg27/d",
  "g13/75ffdg142/7g17/7g29/7g17/7g10/7g153/dfffdfffffff5dg17/7fffffdffdf7ff7fff7f5fffffdf",
  "fffffff77fffff5fdg39/dfffffdg10/7dg34/7dg17/5ffff77g41/7ffffddffdffdfffffdg11/7ffdg25/",
  "dffffff7g54/dfffddffdffff7g35/7fffffffff5f5fffffffff5ffdff5fddg11/dg13/7ff7dg17/dg27/7",
  "fffffffdg25/dfffdfff7fdg29/dg25/dg29/7ff7g11/7ff5fffffdfffff7f5g11/5g64/dg13/7fffdffff",
  "fff7g15/df5g27/df7ffffffff77g35/7fffff7g10/77ffff7g12/7g46/77g35/5g20/dfddffff57ffdf7f",
  "ffff75ffdg278/57g35/7fffffffdg19/77ffdf77fffff77g28/5g12/7g35/7fffffffff7g43/7g75/7ff7",
  "ff7g11/7g41/7g18/dfdfffdg29/dg48/7g27/757g15/5dg17/7g10/7ffffffffdffffffff77ffffd5g34/",
  "dg29/7g38/7g20/7g29/7ff7fffffffffdffffddg10/dg18/dg17/dffdfffffffdfffffdfffdfffdg27/dd",
  "ffdg129/dg15/dg19/5ffffdffdg13/ddffffdfffffdfffdg15/5fdg146/7fdfffffdfff7g17/77ffff75d",
  "g11/7fff7f7fffffdg28/5g16/7g11/77g29/75ffff7g12/7g11/5g15/57g153/"]

/-- Packed bitset 48 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask48 : Nat := sunMask% [
  "g186/7g11/7fffff7g36/dffdff5ffffddffdg43/77ffdfdg33/dfd5ffdff5ffff75ffdg385/7dg17/7fff",
  "ffdg11/7g16/77fffff5g17/5fffff5g16/7dg29/5g11/5g10/7dg17/5ffff77g23/5g16/77ffffddffdff",
  "fffff7dg11/7ffdg25/dffffff7g26/dffffffff5g134/dg11/dg23/dg11/dg25/dfffdf7g17/dg15/dfff",
  "fffff7fffffdg29/dfffffdg28/55ffff77g17/dfffff5g11/dg41/5g17/dg11/7g11/5g29/5g10/77g35/",
  "7g22/7g12/7fffff7g35/dffff77g35/5fffff7g14/dfddfffff7ffff7fffff77g17/5ffdfffffff5fffdg",
  "127/7fffffffffdfffffff7g15/dg11/dg49/dg11/7g12/5ffffffffdg35/dg13/dffffff7ffff57fffff7",
  "g16/d5ffdfffffff57g184/7g53/7g18/dg23/dg11/dffdg56/dg11/dffff75ffffdg11/5dg17/7g29/7ff",
  "ffd5g29/5ffffdg29/7g59/7g42/dffffddg10/dg18/dfffffdg11/dg16/dg30/dfffffdg128/dg38/dfff",
  "ffdffdg13/ddg10/dfffdg17/dffffffffdg137/7g29/7fffff7g17/7g41/7g11/7fffffdg22/5g18/dg22",
  "/5g17/75g28/7g125/"]

/-- Packed bitset 49 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask49 : Nat := sunMask% [
  "g126/e76ef6fffffffefffeee6g26/76ef7fff6fefff7f7ff66ffff6eeeff77f7g11/ef7g24/75ffdfddfd",
  "dffffdg17/ddfdg11/5dfffffffddfd5f5fffffdg12/dg10/ddg13/7df7dg128/eeef6feeefefff6f6fe6f",
  "feg13/efef6fffff7ffe7f7fffffffff7f7g15/7fffffffffeeg16/efeg128/edfccfcfffcfffffff4cg11",
  "/7fffff4fcfff5ffdf4ff5ffe6f4dffff4g15/5fddg38/dfcfffdffffeffeff6d7g16/5fdf7ffffff6dfdf",
  "76dfcfffffffff77efff5ffff757dg10/7ff7g12/7f7g11/dfffdcefceffffffcceg10/5g17/ccff7fffff",
  "fcffff7f6cfeg20/4cfe7g26/dfffdcefcefffdg32/ddg10/dcfdffffffffcceecffdfddfffffffffdfcg1",
  "4/ccecg19/66ffffff7g11/7fffd57ffff5ffdf4cefffecffcff5ffff6fffdf44ffcf757fdffffffff4ffc",
  "g14/e6fefffffff7c4ff6dffffff6fff6cceffeg13/64ff6fdffff6cc7g14/7efeffccffff775g11/5ef7g",
  "14/dg27/5g17/d5fffeffffff4ff5ffecffff66f7ff76fdffffffff75f5fffffffff6g16/5df7ffffffff6",
  "7g10/77fff7g13/7fffff7fffef7fff7eff7f767f6g15/7g46/7f7fdg13/ef6feg13/dffdffffffff4ffdf",
  "7effcdfcffcff6fffcf7fffff7ffdg11/cg26/7f5fd7ffffff7cffffccdfeffffffffd7fffdc4ff7ffffff",
  "5fdff7ffffeffcfff7ffdfdffdefdfffdfdffffffffe4fc7g12/5c5fcg127/755fdg32/d5ff7f5ffdf7ff7",
  "ffffffdfffffff775g10/55fdg26/d57g10/7ff7ffffff7effffeeeffeg13/e6ffffffff76eeff7ffffffe",
  "effffeefffffeeg17/7ff7g14/efffffffffeefeefddffdf7ffff7g15/dffdefffffdfff74cf5ff6cffcfd",
  "ffdff6ffdcf4ffecffdf5dffffffffcfcg14/ddffdffffffffeceffffeedff6fff7ff6g22/7ffd7fee7f7f",
  "ffefffff7ffffcfdff6eg16/64eg26/657ff6g12/5dg17/7fef6f5ffff5dfdf7f7fcefffffff67ffffc5fe",
  "eg31/dffeeg127/edffffcdffef75ffffdfdg15/d5fffff7ffff6fffff65ffcf67ffffefcg11/dg10/7cfc",
  "g13/5dcfdg128/ccdfffeefef7ff4ffdcefeg13/df5dffffffdf5cc5ff7ff7ffdcfcffffddff5ceecg14/e",
  "6eeg14/ce6cg127/77fdd7dffdfff7fdf77f7g10/77dffd75df7f7ffdf7fd5f777f5df77fff7ffffff5g19",
  "/7ff7g12/5f5fdffffffff76feg10/cfeff6feefffffff77dffff7ff7fffffffdf5fff7f6effff4f7ffede",
  "ffffffff57g29/6eeg121/"]

/-- Packed bitset 50 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask50 : Nat := sunMask% [
  "g127/7g15/efe6g28/efffff6fefff7f7ff66ffffffeeg45/5ffdfffffdffffdg18/dg13/7dfffffffddff",
  "7f5g30/dg13/7df7dg134/eeefefff6fefe6ffeg13/efefeffffffffe7g29/7fffffffffeeg16/efeg129/",
  "dfddfefffcfffffff6cg17/4fcfff5ffdf7ff5fff6f4dffff5g15/5fddg38/dg10/efffff6d7g16/dg10/6",
  "dg17/77fffffffff757g27/7g30/cg11/5g17/ccfffffffffeffffff6cfeg20/ccg37/dffffdg45/dfdg15",
  "/dfddg11/dg37/6g25/7fffffffff6fefffefffcg13/7fffcf7f7fdg29/effffffffdg11/6fffeecfffeg1",
  "7/efdffff7df7g14/7eg93/efffffffffdffeeffffeeg17/dfdfffffffffeg17/dg11/7g29/7fffff7fffe",
  "f7ffffefffffeff6g101/dg17/ddfffffff7fffdf7fffff7ffdg42/dfffffff7cffffecg11/d7ffffcefff",
  "ffffff7fdfffffffeffcffffffdfdfffefdfffdfdffffffffe6feg13/7cffcg128/dffdg32/d7ffff5ffdf",
  "7ff7g27/57fdg28/7g20/7g25/7fffffffff7g43/7g39/7g24/efffffdffff6ef5ffecffcffffdffffffff",
  "7ffecffdf5dffffffffcg17/dffdg16/efffeffffff6g25/dfffe7g16/efdg20/eeg28/5g16/7dg17/7fef",
  "ef5ffff7dfdfffffcffffffff67fffffffeg35/eg129/dg11/dg23/dg10/effffffdffcfffffffefcg11/d",
  "g11/cfcg146/dffffffffeffffffffeffeg15/5fffffffdffdg11/cg14/cg14/e7feg14/cffcg128/7fdff",
  "fffdfff7fdff7f7g10/77ffff75dfff7ffdf7fdfff77f5dg13/7g19/7g15/7fffdffffffff7g13/dfeffef",
  "eeffffffff7fffff7g10/df5fff7ffeffff5ffffefeffffffff57g31/eg121/"]

/-- Packed bitset 51 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask51 : Nat := sunMask% [
  "g143/eg33/7fffefffffff7ffeefffffffeg59/dg33/dffffffffdff7f5g18/dg10/ddg14/dg508/edg17/",
  "5g29/77g23/7g17/7g28/cg11/dg17/ccfffffffffeffffffecfeg20/ccg34/eeffeg49/cg10/efeeeffdf",
  "fdg11/dg38/6g18/7ffff57g11/efffecffcff5ffffefffdfefffcff5ffdffffffff6ffeg14/e6feg20/6f",
  "ffffcg23/dfffffcf7g15/efeffeg20/eg67/efffffffffdffeefffff6fffff6fdfffffffff5fdffffffff",
  "f6g17/dg41/7fffff7fffff7fffffff7ffeff6g101/dg14/effcdfeffeffefffcg10/dg11/cg57/d7ffffc",
  "4g11/dfffffffeffcffffffdfdfffefdfffdfdffffffffe6feg14/cg181/7g27/75fdg27/57g26/eefffeg",
  "14/7g21/efffffeeg24/7g37/dg26/efffffdfffffef5ffecffcffffdffffffffeffecffff5dffffffffcf",
  "cg15/dg18/efdffeg35/eg18/cfdfffeg16/ecg64/7fefff7fffffffdfffffcffffffffe7ffffeffeeg34/",
  "eg141/5g23/dfffff7g11/5ffcfffffffefcg11/dg10/7cfeg15/cg139/effff6ffffffeg23/dfffdfffff",
  "f7fffffeg11/ecg15/7eeg16/6eg136/dfff7fdg15/77ffff75dfff7ffdffffffff7f5dff7g30/7g42/dfe",
  "fffffefffffff77fffff7g16/7f7effff5ffffedeg39/6feg121/"]

/-- Packed bitset 52 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask52 : Nat := sunMask% [
  "g192/effffffffeg48/dg28/ddg23/dfddfdfffffdg24/dg14/dffdg488/dfdg15/dg17/dfdg29/eg176/d",
  "eeg52/cg10/dfeecg17/cg38/eg23/dg12/efffecffcffdffffefffdfffffcg14/dffdg14/eeg27/dg53/d",
  "g65/dg22/efffffffffdffeeffffeefffffefdg21/eg16/ddg51/eg12/effeg66/dg34/dg11/dffeffddff",
  "fffffefffcg53/dg13/ddg11/dfffffddg11/dfffffffeffcffffffffdfffffdg15/cfcg13/dcdg130/dg3",
  "6/dg70/ddg69/eeffffeeffffffeg35/eg15/dfffdg43/efffcfdfffffeffdcfdffecg35/dg20/eg36/eg1",
  "7/cfffffeg16/ecg45/dg20/efeg15/cffffffffefffffdffeg32/dffeg129/dg11/dffffdg18/dg17/dff",
  "cfffffffefcg39/dfcg132/dffffffeffffcg35/dg11/cffffdffffffedg17/eg17/dg130/dfffffdfffff",
  "dg17/dffffddg17/dg77/dfeg15/dg17/dfffffefffffdffffedg40/eeg122/"]

/-- Packed bitset 53 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask53 : Nat := sunMask% [
  "g128/7g60/7ff7fffff7fffff7ff7g42/dfddfddg22/ddg23/dfddfdg30/dg13/7df7dg142/7g65/7g279/",
  "dfffffdg10/7dg17/5g16/7dg11/77ffff5ffff777g29/7g15/ddffdffffffffdg11/7g28/dffffff7g54/",
  "dfffddffdffffdg45/dfdfffffffffdffdffdfddg11/dg14/ddfdg45/7g19/dg13/dfffdfff7fdg11/dg25",
  "/7g17/dg19/7g12/7g14/7fffffdfffff7f5g11/5g17/dg27/dg18/dg13/7fffdffff7ff7ff7g11/7df5g2",
  "6/5df7ffffffff77g29/7fffff7fffff7g10/77g17/7g46/7fffdg34/dg17/ddfdffdff7fffdf7fffff7ff",
  "dg279/57g34/d7g28/7g11/77fdg26/d7g11/7g35/7g53/7g33/ddffdg40/7ff7dffdfffffff7fffdfdfff",
  "dfffffdg25/ddffdg127/757g15/5dg17/7g19/dffffffff77ffffd5g34/dg132/dffffddg10/dg18/dg17",
  "/dffdfffffffffdg39/dddg147/dg19/5fffffffdg13/ddffffffdfffdfffdg15/7g16/dffdg127/77fdff",
  "dffdfff7fdff7g12/77dfff75dg11/7fff7f5ff77g30/7g28/77g12/dg15/77dffff7g12/7g11/5g46/7g1",
  "23/"]

/-- Packed bitset 54 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask54 : Nat := sunMask% [
  "fcffff40ffff41g10/4bffff60ffff60ffff41ffff41ffffccffff42ffff4fffffc9g10/60ffffc4ffff50",
  "ffffd5ffffc7ffff60ffff74ff4c40fff8f4ff5cffffff48ff2f60ff1860ff2f40fff8f1ff58c8ff98f1ff",
  "0844ff5c4fff0940ff0871fffdc0fff850ff08d5ff5d55ff1f55ff5d75fffff0fff040g16/6ffff0ffffff",
  "40fff441fff0e8fff840fff04cfff4c1fff040fff1ffffffe2fff250fff0d1fff144fff840fff4f6ff22f2",
  "fff6f3ff3bfffffffefff3f2fff2faffaff3fff2f7ff76ffffbafbffbff6ffe6f3ff32f2ff32fafffaffff",
  "22f2ff22f3ff33fffffff6ff6676ff2272fff2f2ff2ag19/2ff2f72fff273ff32faffaa76fff676ff6673f",
  "f227aff2272fff2f2ff2276ff66f3ffb37fff2272ff26ffffff62fff2efff2affffff6aff2f66ff7662ff2",
  "feafffa63ff32eaffeb62ff2266ff6f73fff262ff2263fff2f3ff3772ff22f3ff33eeffaaf2ff6675ff33e",
  "9fff861ff28ffffff69fff26fff7f61ffaf63fff279ff31edffec61ff24f7ff6461ff2061ff2465fff4f1f",
  "f20f1fff0f1ff3165ff2061fff574ffa45cfff4c4ff1efffffffeff26ffffff64ff0f44fffc55ff1fccff8",
  "c44fff444ff5fffffff64fff464fff4c4ff2454ff04d5ff5744ff044fff06fcff8851fff140ff08ffffff6",
  "cff6660ff10ffffff40fff0fffffff8ff88c8ffc8ccffeef1ff0040ff406ffff0d3ff1157ff46ffffff44f",
  "f0040ff0575ff1141fff040ff89g12/e0ff10eaff8f40fff0f1ff10ccffcc40ffa0ccfffc41ff0ff0ff006",
  "4fff0c0ff0050ff00dfff135fff004fff447fff11ffffff5fff5dffffff6fff336fff116fff1f4ffff14ff",
  "f55ffffff4fff115fff554fff114fff116ffff1cfff11ffff33dfff314fff11ffff1577ff3377fff35dff1",
  "9ffffff5dff33fdff99ffff1ffdfff955ff53ddffddffffff55ff55ddff9955ff1375fff1f5ff1155ff11d",
  "5ff11ddffb977ff7ff6ff66g19/affaaf3ffb3f2ff2ff2fff2f3ff33ffffaaf2ff22f6ff7ef3ff3bffffff",
  "f2fff2faff2af3ff22ffff77feffaaf2ff26ffff9f51ffff51ff1fffffff59ff3fffffff71ff3f51ffff55",
  "ff5ff9ff9fd9ffff57ff5fffffff51ff1f71ffffd1ff9f51ff1fd1ff9f55ff1f51ff1f74ff0f42g16/48ff",
  "22ffffff6affff40fff441ff34c8ff884ffff464ff4c41ff0060ff0062fff0c4ff44fcfffcd1ff11ffffff",
  "40ff0474fff0d0fff054ff4cffffffd8ff2a72ff3270ffff50fff151ff10d9ff88fffffff4ff4451ff1050",
  "ff4070fff2d0ff0050ff00d1ff1954ff0f50ff847fff005ffff0ffff88ffffff5fff267fff10ffff0f5fff",
  "f0ffff18dfff88ffffffdfffecdfff98g11/2dfff0cdfff00dfff115fff007fff2cfffff2f4fff04fff08f",
  "fffff48ff2262ff10e4ff0f40fff041ffd4c8ff9fffffff4cff4441ff0040ff00f3fff3c0ff00ffffffd1f",
  "f11ccff8840ff067eff2f49fff048ff0fffffff68fff26bff3268ff0f58fff049ff10ccffce48ff02ccff5",
  "fffffff4aff1068fff0c8ff007aff23d9ff114cff446aff26ffffff62fffae6ff2affffff6aff22g12/e6f",
  "ff663ffb2fbfffb62ff6266ff6e73fff362ff2a63fff2e6ff66f3ffaff3ff336fffafffffff74ff4d6ffff",
  "ec4ff7cffffff4dff6e74ff5cf4ff4f44fffcf5ff5defffcc54ff5cc4ff4c47ff4cffffff64fffcc4ff4cd",
  "4ff4cffffffccffcc44ff4c74ff1050fff050ff2fffffff48fff260ff106fff0f62fff2ffffffc8ff88cff",
  "f8844ff4441ff0f40ff00ffffffe6ff0050ff02d9ffb944ff00fffffff6ff2a66fffa77ff3bffffff6eff2",
  "a6eff3a66fffff6fffa67ff3aeeffba76ff2a66ffeeefffaaffffff66fffee6ffaaf6ff2af7ffbb66ff3a6",
  "6ff2effffffc8fff940ff09ffffff49ff23e0ff117fff0f41fff341ff31c8ffa9f8ff01f4ff4541ff2140f",
  "f1160fff1c8ff89f3ff11d5ff5544ff0164ff0574ff2071fff164ff28fffffff9ff7760ff3073ff3ffffff",
  "f61ff30f8ffa8ffffffeeffec69ff2060ff2060fff4e4fff4f0ff29f1ff31ecff2060ff247eff147afff45",
  "8ff1cffffff5cff7678ff1478ff1f58fff559ff54d8ff9c58ff145cff5cdfff1c5cff54fffffffaff3658f",
  "f14d9ff155cff947aff76g120/74ff4a40fff051ff4fffffff48ff6260ff5860fffff4fff441ff50ecfffc",
  "c0ff4fccffccf3ff6f48fff060fff0c0ff4050ff40d5fff5f5ff4160ff44fffffff1g16/49ff2f6fff1f6f",
  "ff0f49ffffc9ff9fc9ff8f41ff0f45ff4f61ff0f41ff0f61ffffc5ffffd9ff8fd9ff9fffffff41ff0ffcff",
  "88fffffff0ff08ffffff6cffe671ff1ffaffaf60fff265ff54e8ff8860ff0064ffc4ffffff61fff060ffff",
  "f0ff0071ff15f1ff1164ff0f64ff5c"]

/-- Packed bitset 55 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask55 : Nat := sunMask% [
  "fcffff40ffff41g10/49ffff60ffff60ffff41ffff41ffffc8ffff40ffff4fffffc9g10/60ffffc4ffff50",
  "ffffd1ffff45ffff40ffff74ff4c40fff8f4ff5cffffff48ff2b60ff1860ff0f40fff8f1ff18c8ff98f1ff",
  "0844ff5c4fff0940ff0871fff9c0fff850ff08d5ff5d55ff1f55ff5d75fffff0fff040g16/6ffff0ffffff",
  "40fff041fff0c8fff840fff044fff441fff040fff1ffffffe2fff250fff0d1fff144fff040fff4f6ff22f2",
  "fff2f3ff3bfffffffafff3f2ff32f2ff2ff3fff2f7ff76ffffbafbffbff6ff66f3ff32f2ff32fafffaffff",
  "22f2ff22f3ff33fffffff6ff6676ff2272fff272ff2ag19/2ff2f72fff273ff32faffaa76fff676ff6673f",
  "f2272ff2272fff2f2ff2276ff66f3ff337fff2272ff26ffffff62fff26fff2affffff6aff2f66ff7662ff2",
  "feafffa63ff32eaffab62ff2266ff6f73fff262ff2263fff2f3ff3372ff22f3ff33eeffaaf2ff2675ff31e",
  "9fff861ff28ffffff69fff26fff3f61ff2f63fff271ff31edffec61ff20f5ff6461ff2061ff2065fff4f1f",
  "f20f1fff0f1ff3165ff2061fff574ff0454fff444ff1cfffffffcff26ffffff64ff0f44fff455ff1fccff8",
  "c44fff444ff5fffffff44fff464fff4c4ff0454ff04d5ff5544ff044fff06fcff8851fff140ff08ffffff4",
  "cff6660ff10ffffff40fff0fffffff8ff88c8ff88ccffccf1ff0040ff006ffff0d1ff1155ff44ffffff44f",
  "f0040ff0575ff1141fff040ff09g12/60ff10e8ff8f40fff0f1ff10ccffcc40ff00ccfffc41ff0ff0ff006",
  "0fff0c0ff0050ff00dfff115fff004fff447fff11ffffff5fff5dffffff6fff336fff116fff1f4ffff14ff",
  "f55ffffff4fff115fff554fff114fff116ffff1cfff11ffff33dfff114fff11ffff1577ff3377fff355ff1",
  "9ffffff5dff33fdff997fff1ffdfff955ff11ddffddffffff55ff55ddff9955ff1175fff1f5ff1155ff11d",
  "5ff11ddff9977ff37f6ff22g19/affaaf3ff33f2ff2ff2fff2f3ff33ffffaaf2ff22f6ff76f3ff33ffffff",
  "f2fff2f2ff22f3ff22ffff77feffaaf2ff26ffff9f51ffff51ff1fffffff59ff3fffffff71ff1f51ffff55",
  "ff5fd9ff9fd9ffff55ff5fffffff51ff1f71ffffd1ff1f51ff1fd1ff1f55ff1f51ff1f74ff0f40g16/48ff",
  "22ffffff62ffff40fff041ff10c8ff884ffff444ff4441ff0040ff0060fff0c4ff44dcfffcd1ff11ffffff",
  "40ff0474fff050fff054ff4cffffff58ff2272ff3270ffff50fff151ff10d9ff88fffffff4ff4451ff1050",
  "ff0070fff0d0ff0050ff00d1ff1154ff0f50ff047fff005ffff0dfff88ffffff5fff227fff107fff0f5fff",
  "f0ffff10dfff88ffffffdfffccdfff98ffffff7ffff2dfff005fff00dfff115fff005fff04fffff2f0fff0",
  "4fff08ffffff48ff2260ff1060ff0f40fff041ff10c8ff9fffffff44ff4441ff0040ff00f3fff3c0ff00ff",
  "ffffd1ff11ccff8840ff067eff2f49fff048ff0fffffff48fff26bff3268ff0f58fff049ff10ccffcc48ff",
  "004cff5fffffff48ff1068fff0c8ff007aff23d9ff114cff446aff26ffffff62fff262ff2affffff6aff22",
  "g12/66fff663ff32fbffbb62ff2266ff6673fff362ff2263fff2e6ff6673ff2ff3ff336fff2fffffff74ff",
  "4d6ffffe44ff5cffffff4dff6e74ff5cf4ff4f44fffcf5ff5dcfffcc54ff5c44ff4c45ff4cffffff64fffc",
  "c4ff4c54ff4cffffffccffcc44ff4c74ff1050fff050ff0fffffff48fff260ff106fff0f62fff2ffffffc8",
  "ff88cfff8844ff4441ff0f40ff00ffffffc0ff0050ff00d9ff9944ff00ffffff76ff2a66fffa77ff3bffff",
  "ff6eff2a66ff3a66fffff6fffa67ff3aeeffba76ff2a66ff6eefffaaffffff66fffee6ff2af6ff2af7ff3b",
  "66ff3a66ff2effffffc8fff940ff09ffffff49ff2360ff117fff0f41fff141ff11c8ff89f0ff01f4ff4541",
  "ff0140ff1160fff1c8ff89f1ff11d5ff5544ff0140ff0574ff2071fff160ff28ffffff79ff3360ff3073ff",
  "3fffffff61ff30f8ffa8ffffffecffec61ff2060ff2060fff0e4fff470ff21f1ff3164ff2060ff247cff14",
  "58fff458ff1cffffff5cff7678ff1478ff1f58fff559ff14d8ff9c58ff145cff545fff145cff54fffffffa",
  "ff3658ff14d9ff155cff147aff36g120/74ff4040fff051ff4fffffff48ff6260ff5060fffff4fff441ff5",
  "0ccfffc40ff4fccffccf3ff6f40fff060fff0c0ff4050ff40d5fff5f5ff4140ff44fffffff1g16/49ff2f6",
  "fff1f6fff0f41ffffc9ff9fc9ff8f41ff0f45ff4f41ff0f41ff0f61ffffc5ffffd9ff8fd9ff9fffffff41f",
  "f0ffcff88fffffff0ff08ffffff6cff6671ff1ffaffaf60fff065ff54e8ff8860ff0064ff44ffffff61fff",
  "060fffff0ff0071ff11f1ff1164ff0f64ff54"]

/-- Packed bitset 56 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask56 : Nat := sunMask% [
  "fffffffefffffbg11/bg23/bg11/bg11/bg17/eg29/effdff7fffff6ffdffffffffeffbfffff9ff6ff7fff",
  "fffff7fffffeffdfffff1ff7ff7fffff5fffff7ff7fffff6ffffffff1fffff5fffff5g14/efffdfeg21/dg",
  "17/efefffdfffffdfffffefffffcg31/efffdfffffffeffabfag21/bfffffbfeffeg17/bbg23/bfeg14/ef",
  "fffffbg19/afff2faffeag22/7ffffffff3fffafeffeffffffff7ff6ff3ff62ffff63f6fff6f2ff6affff6",
  "6fffffbffff66g13/7fff2ffffabfffffffeffag20/7fffafefffffffffbf7fffff7fff3fffff6f7fff2f7",
  "ff3fffff22ffff7g24/eg46/efffff7fffff66ffff6effff66fffff7ffff7ffffff6g25/efffff7ff9ffff",
  "ffffeffbffffffff6g11/7ffffffff9ffffffff7ff5g20/7ff3g11/dff6ff5g11/cg11/deg10/eef7ffd7g",
  "22/cg12/effff47g13/7ff5fffff76fffffff7fff6g10/d9f3fff9f7ff99g22/dffffffff3fff9g17/dg19",
  "/3ff59ffff15ffff7bffff5dg10/bbg23/3ffffb3ffffdg12/dg16/d5ffff93fffff1fffff7ffff99ffffb",
  "3fffffbg265/bff9ffffffffbffbg11/7ffffffff7ffffffffdffffffff7ff5g11/7ff7fffff7g14/dffff",
  "f5g14/7g41/7fffdffffddg10/cdg10/65f7fff5ffff4ffffffdffff5dg19/2fffff6ffccfffffffafffaf",
  "7ff33g13/7fff8fbff8ffffffff7ff44ffff18ffff66fffff2g10/32ffff5dfeffdg251/eg11/eg41/cfff",
  "ffdg29/cfffffefffffdfffffcg20/efffag35/bfffffffbfffbffffeeg10/7bfbfff2feff6eg10/7bffff",
  "eg11/cffffffef6fffcg10/eef7g17/7fffdffffcfffff5dffff7ff7ff4cfffffff6fffcf6ff4cffff5dff",
  "fffffeffccfffffffefffafbfffbf2g11/bfffaf7fff3g23/bg13/3fffffffff2g11/afffffafffffff6ff",
  "f6g10/bafffffaffffbg11/bbffffbbg17/effffbbffff3fffffeeffffbag11/efffffaffff6afffffbg19",
  "/efff9f6fffbg37/efffffffff9fffff5f7fff5fffff1fffff1fefff9fffff1fffffff6fff5g17/5ffffed",
  "g16/75g17/cffffedg11/cffff6cffff7ffffff4fffffeffff7g11/ecfffffffeffbffeffffffffbg17/3f",
  "feg17/effbg11/7g20/eff3g290/bg23/bg11/bg11/bg11/bg68/3ffeg45/af6ffffffff3fffff3fffff7b",
  "g12/"]

/-- Packed bitset 57 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask57 : Nat := sunMask% [
  "fffffffefffffbg47/bg11/bg17/eg29/eg11/6g41/eg35/6g35/efffdfeg21/dg19/eg21/cg35/dg35/bg",
  "28/bbg67/efffefffffag22/7ffffffffbfffbfeffeg14/3ffe2g16/6eg16/66g17/7fffffbg10/bg24/bf",
  "efffffffffbg11/3g13/7ff3g36/eg52/7g11/eeffffeg65/bg29/9g35/3g11/dffeff5g11/eg23/eff7ff",
  "f7g22/eg17/e7g31/7fff7g17/dg28/dffffffffbfff9g37/3ff59g16/5dg35/bffffbbffffdg12/dg22/d",
  "g17/99g11/bg265/bg14/bg11/7g50/7g20/5g60/dg28/7g11/7g11/7dg25/efffcg11/ef7ff33g17/dfff",
  "feg17/98ffff6g23/ddfeffdg498/efefffcg10/eeg23/dffffcg17/ccg16/7g14/effeg20/3g15/bfffff",
  "bg23/bg13/bg21/bg13/7fff7g11/efffffeg65/ag29/bg67/eg53/6fffdg23/dg16/75g17/dffffeg18/d",
  "ffff7g12/eg16/eg14/eg47/eg35/effbg338/bg166/"]

/-- Packed bitset 58 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask58 : Nat := sunMask% [
  "fffffffefffffbg11/bg47/bg17/eg29/efffff7fffffeg11/eg29/eg29/7fffff6g39/dfeg21/dg19/eg1",
  "5/efffffcg35/dg133/afff2ffffeag22/7ffffffffbfffbfeffeffffffff7ff6ff3ffe2ffff63f6fff6f2",
  "ff6fffff76g10/76g13/7fff2ffffabfffffffeffag26/efffffffffbf7fffff7fff3fffff6f7fff6f7ff3",
  "fffffbeg82/7fffff66ffffefffff66fffff7g37/eg50/dg11/5g23/7g11/dffeff5g35/effffff7g22/eg",
  "17/e7g22/77fffffff7fff7g10/d9fffffbg28/dffffffffbfff9g17/dg19/3ff7fffff55g10/5dg40/bff",
  "fffdg12/dg16/ddffff9bfffffdg10/bfffffbbg271/bff9ffffffffbffbg11/7g26/7g23/7g20/5g14/7g",
  "45/dg17/dg10/75f7fff5ffff7g11/7dg25/effccfffffffefffeffff33g17/dg13/7ff44ffff98ffff66f",
  "ffffag10/baffff5dg461/7g41/efefffcg10/eeg23/dffffcg17/ccg16/7fffff5dfffffffeg11/efffff",
  "bfffffag11/bfffafffff3g23/bg13/3fffffffff7g17/afffffff6fffeg11/afffffag17/bg41/efffffa",
  "g23/ag29/9g43/efffffffff9fffffdfffffdfffff9fffff9fefffffffff9fffffffefffdg40/7g23/eg23",
  "/7g17/7g23/bffeffffffffbg17/bg23/bg11/7g20/effbg290/bg47/bg11/bg154/"]

/-- Packed bitset 59 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask59 : Nat := sunMask% [
  "g30/7g23/dg11/7g17/7g11/7fffffdg11/7ffffffcffffd5fffffcg11/efffffdfffff4g17/cfffff5fff",
  "f55g10/54ffff75fffff6ffff7cfffff5fffffdffff55fffffdfffff1ffffe8g16/7g23/eaffff5fffff4f",
  "fffef5g16/e2fffffcffffd9fffff4ffff40fffeg127/afffafaffeag19/6ff7fffffff73ff7bfaffebfff",
  "fff77ff7ff7ffef7bff7b72fffaf6ff6f7eff6eg11/a72ff6effffffe6fffaefffbbffffff6eff3g19/77f",
  "fffeefffb77ffffeffffff7ffff7effff67fffef7ff3f7eff3af7ff3ffffffff7ff7ffdffbbffffffefffa",
  "affffff6bfffa7ffffff5g10/79ff3befffeff5ff7ff7ff6ef9ffbff1ff2e65fffefbffbffffffff1ff3ff",
  "5fffa71g11/cfffeg13/efffeffffff64g10/75ffffefffff7dffff75g11/4fffe75ffffe6ffff7cg11/6f",
  "ffeeffffeffffffd1fffbe9ff8affffff6fff6e79ff5bg19/9ff8bffffffcffffef1ff8g14/3ff3f5fff5e",
  "fffffff5fffa51ff1ffdff9bdffffbf9ff9bg13/bffbbffffdffffffff9ff9bg12/ddg11/1ff9b75fffff3",
  "ff3f7dff1g12/b5fff5fffffdg25/7fffbf6fffdfffffff5fffdg13/5fffdfffff9f5fffff6fffffefffff",
  "ffffbbdfffbg11/dg49/ddg17/dfffffdffffddg16/ddfffffdfffffdg35/bffbbfffffff7ff7g11/bbfff",
  "ffff7ff7ff7ff7ff3ffbffffffff7fffffbff3fffff3bg13/7ff7fffff9ff3fffffbff9ffffffffbffbfff",
  "ffff77ff7fffffff77ff5fffffdfffffff7g11/73ff5ff7fffff7ffff7fff5ffbff9ff7ffffffff5ffdff9",
  "fd3g17/bff3bg18/53ff3fdfffdfffffff75ff5ff1ffdf79ff3b73fffbf7ff7fffffffd5ff1fffffff53ff",
  "1ffcfffaf8fffffcffcefffffffafffaffff7g13/79ff9bf9ffcbfffffffdff4ef9ff9f78ff4af9fffafff",
  "fff7eff3ag12/7affaeffffffdfffffffffcg23/4g11/5fdfffcg11/efffffdg17/6fdfff4fdg11/7fff6f",
  "fffffff4fffeffffceffffff6aff6e7fff1g13/dfffdfd8ff9fffffff5fffdff3ff8f50ff8ef3ffffe2ff2",
  "ffffffff3ff3ffcfffe46ff0eg127/affffeeffaag37/bffff7fff7fefffeeffffff7eff2a6bfffbg10/af",
  "fbffbg14/cffeffffffffdg10/6fffef7fff5ffcff4ffffffffdff5fefffcffdffffefffefffffcg14/eff",
  "7fddff5ffffffffcg17/2fffafag10/7afffe7bfffb7g22/bg13/3fffff6fffeg12/7efffafffffff6g14/",
  "aaeffffaffffbfffffff7fff3b7fffbb6g11/7fff3g11/7f6fffeeffffafffffff7ffffeffffafffff2aff",
  "ffbffffffaffff6effffffcafffbeeg10/ebfffffbg16/dbfffbcafffbg13/bfffffbfffbeafffbeafffff",
  "ffffbdffffffefffbeefffffcffeff9ffffecffaffffffffbffff79ffff77ff7fffffff79ff3ff8ffaffff",
  "fffefffefffffff74ff2f64ffffe6fffffdff3ffbff3ffdffff71ffbffeff9efafffef8ffdefffffffeff7",
  "ef9ff1ffeff7fffffffd9ff5fd9ff9fffff7fddff5effffffdcff5efffffffaffbfdcff1efffffffcfffef",
  "aff7eg121/dffffd1fffffdg10/7bfffff9ffff75g10/d5fffffdg10/ddg10/59ffff71fffff3ffff5dfff",
  "fd5fffff5ffff71g28/6bff2f7fff1f7fff5fffffffdfff9fe9ff9ff5ffff45ff4ff1ffaf5fff0f71ffffe",
  "7ffffdfff8g13/4fff0g121/"]

/-- Packed bitset 60 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask60 : Nat := sunMask% [
  "g54/dg47/dg18/effffd7fffffeg11/eg11/7g17/eg10/77g10/5effff77fffff6ffff7g30/7ffffeeg16/",
  "7g23/eeffff7fffff4ffffef7g16/eg18/6g137/efffefffffeg22/7ffffffff7fffffeg11/7ff7fffffff",
  "7fff7f76fffef6ff7f7fff7g12/eg12/e7fffeeg11/eeg23/7ffffeeffff7g12/7ffff7effff67fffef7ff",
  "7ffffffeg30/eg41/efffffffff7fffff7eg10/7f6ffffeg16/7g20/eg17/eg10/7g17/efffff7fffff7g1",
  "7/7fffffefffff7g12/eg22/eg11/6fffff7g35/cg24/7ff7f7fff7ffffffff7g14/dfdfffffffffdg23/d",
  "g50/7ff7f7fff5g49/7fffffefffdfffffffdg17/5fffdfffffdf5fffffefffffeg77/dg29/dg17/dg159/",
  "dg19/77ff7ffffffff7ffffffffdfffffff7g11/7fff5ff7fffff7g14/dff7g16/d7g40/d7g23/7ffff7ff",
  "f7f77ffffffff7g11/7g20/efffffeffdefffffffefffeffff7g35/5effffdf7fff5ffffffeffffff7fff7",
  "eg145/efffeg12/eefffeg25/effdg17/dfffffdfffffffeeg17/efffeg133/effffeefffeg42/7fff7fef",
  "fffeffffff7fffff6g59/6fffffffffdg23/dg17/dg14/eff7fffff5ffffffffeg17/efffffeg10/7efffe",
  "7fffff7g36/7fffff6g21/efffffff6g15/eeffffeg24/eg27/7feffffeg28/7eg24/cg17/eg29/cg29/ef",
  "ffffeg156/eg46/dfffffffff7fdfff7fffffffdfff7ffffffffeffffdg149/d7g16/7g11/77g10/d7g34/",
  "77fffff7ffff5ffffff7fffff7g58/dg29/dg17/dg143/"]

/-- Packed bitset 61 in the quad geo6r03pos y certificate. -/
noncomputable def certificateQuadGeo6R03PosYMask61 : Nat := sunMask% [
  "g54/dg11/7g17/7g11/7fffffdg11/7ffffffefffff5fffffcg11/efffffdfffff7g17/cfffffdffff77g1",
  "1/effff77g10/7cg16/75g11/5fffffdg46/7fffff5ffffff5g23/dg11/5ffff55g131/efffefefffeg19/",
  "7g11/7fffffeg11/7ffffffffef7fffff77g10/7effeeg11/e76g136/efffefffffff6g45/eg56/cg17/eg",
  "10/65g11/5ffffefffff7dg17/6ffff7dg11/cg11/6ffffeg11/d5ffffedfffeffffff6fffeefdg34/cfff",
  "fef5ffeg19/5ffffefffffff5fffeg10/dfdffffffdffdg62/7ffff75g10/7fffdg13/5g45/dfffffffdg1",
  "7/dfffdfffffdf5g89/ddg23/dffffdg17/ddg149/7ffffffffdg19/77g11/7g16/7g18/7g10/7fffdffff",
  "fdff7g16/d7g40/d7g17/dfffff5ffff7fffff77g17/5g10/57g251/4fffeg12/eeffeeffffdg13/dfffff",
  "dcg17/7ffcf5ffffef7g17/7fffffcfffe46g131/eg52/7fffffefffeeffffff7effeeg16/eg32/dg20/df",
  "fdffdg20/dg14/dg20/dg11/dg17/6fffefeg10/7efffeg43/7fffff6fffeg12/7efffefffffff6g14/eee",
  "ffffeg12/7g11/6g29/6fffeeffffefffffff7g15/eeg11/eg12/cfffffeg11/eg29/cg59/effffffeffef",
  "fffffffcg17/dfffff7g11/dfffffcg14/eg14/5g23/dfffff5fffffeffdffeffffffffdffffffffefffff",
  "dffdg13/ddffffddg10/ddffdfffffffdfffdg13/dcffdffffffffdg137/5fffffdg10/7ffffffdfffff5g",
  "10/d5g17/dg16/75g10/5dffffd5g10/75g28/7g30/dfffffdg11/dg10/77g10/dg17/7g125/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R03PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R03PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R03PosYMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := certificateQuadGeo6R03PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo6R03PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo6R03PosYMask5
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R03PosYMask6
private noncomputable def m10 : Nat := certificateQuadGeo6R03PosYMask7
private noncomputable def m11 : Nat := certificateQuadGeo6R03PosYMask8
private noncomputable def m12 : Nat := certificateQuadGeo6R03PosYMask9
private noncomputable def m13 : Nat := certificateQuadGeo6R03PosYMask10
private noncomputable def m14 : Nat := certificateQuadGeo6R03PosYMask11
private noncomputable def m15 : Nat := certificateQuadGeo6R03PosYMask12
private noncomputable def m16 : Nat := certificateQuadGeo6R03PosYMask13
private noncomputable def m17 : Nat := certificateQuadGeo6R03PosYMask14
private noncomputable def m18 : Nat := certificateQuadGeo6R03PosYMask15
private noncomputable def m19 : Nat := certificateQuadGeo6R03PosYMask16
private noncomputable def m20 : Nat := certificateQuadGeo6R03PosYMask17
private noncomputable def m21 : Nat := certificateQuadGeo6R03PosYMask18
private noncomputable def m22 : Nat := certificateQuadGeo6R03PosYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo6R03PosYMask20
private noncomputable def m23 : Nat := certificateQuadGeo6R03PosYMask21
private noncomputable def m24 : Nat := certificateQuadGeo6R03PosYMask22
private noncomputable def m25 : Nat := certificateQuadGeo6R03PosYMask23
private noncomputable def m26 : Nat := certificateQuadGeo6R03PosYMask24
private noncomputable def m27 : Nat := certificateQuadGeo6R03PosYMask25
private noncomputable def m28 : Nat := certificateQuadGeo6R03PosYMask26
private noncomputable def m29 : Nat := certificateQuadGeo6R03PosYMask27
private noncomputable def m30 : Nat := certificateQuadGeo6R03PosYMask28
private noncomputable def m31 : Nat := certificateQuadGeo6R03PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo6R03PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo6R03PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R03PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R03PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R03PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R03PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R03PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R03PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo6R03PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo6R03PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo6R03PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo6R03PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo6R03PosYMask42
private noncomputable def m43c450 : Nat := certificateQuadGeo6R03PosYMask43
private noncomputable def m44 : Nat := certificateQuadGeo6R03PosYMask44
private noncomputable def m45 : Nat := certificateQuadGeo6R03PosYMask45
private noncomputable def m46 : Nat := certificateQuadGeo6R03PosYMask46
private noncomputable def m47 : Nat := certificateQuadGeo6R03PosYMask47
private noncomputable def m48 : Nat := certificateQuadGeo6R03PosYMask48
private noncomputable def m49 : Nat := certificateQuadGeo6R03PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo6R03PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo6R03PosYMask51
private noncomputable def m52 : Nat := certificateQuadGeo6R03PosYMask52
private noncomputable def m53 : Nat := certificateQuadGeo6R03PosYMask53
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := certificateQuadGeo6R03PosYMask54
private noncomputable def m56c0 : Nat := certificateQuadGeo6R03PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R03PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R03PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R03PosYMask58
private noncomputable def m60 : Nat := (sunMask% ["g3600/"])
private noncomputable def m61 : Nat := (sunMask% ["g3600/"])
private noncomputable def m62 : Nat := certificateQuadGeo6R03PosYMask59
private noncomputable def m63 : Nat := certificateQuadGeo6R03PosYMask60
private noncomputable def m64 : Nat := certificateQuadGeo6R03PosYMask61
private noncomputable def m65 : Nat := (sunMask% ["g3600/"])
private noncomputable def m66 : Nat := (sunMask% ["g3600/"])
private noncomputable def m67 : Nat := (sunMask% ["g3600/"])
private noncomputable def m68 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [88363, 219402, 34169, 49468, 49488, 27907, 163212, 134813, 131333, 85359, 50745, 214691, 261,
    30043, 9318, 29889, 22578, 54884, 33640, 9418, 53969, 340, 31423, 63401, 167, 249169, 48168,
    22535, 143029, 131707, 63335, 54983, 83160, 104146, 22749, 246964, 129903, 256884, 152879,
    146731, 9855, 146666, 170027, 35295, 214994, 224031, 263177, 91589, 100762, 196772, 301652,
    265244, 100930, 270196, 154024, 276157, 226005, 317400, 196944, 89092, 279291, 261711, 111925,
    35686, 82382, 250798, 237734, 89438, 64091, 181382, 103966, 41182, 302229, 170210, 80306,
    48388, 64703, 170512, 64053, 195249, 50307, 316176, 224049, 104399, 175430, 279012, 161226,
    700, 55685, 37957, 104402, 146793, 185185, 109637, 114161, 76124, 53034, 10276, 340962, 83401,
    252650, 33688, 260724, 144856, 103507, 64376, 276316, 80486, 51693, 103988, 1024, 50276,
    55638, 111582, 926, 31524, 22904, 104240, 31291, 104375, 1210, 10198, 104419, 88934, 100808,
    160917, 51134, 249221, 1613, 30201, 1296, 160585, 159322, 41248, 261809, 114274, 321804,
    65140, 155862, 175587, 102835, 100298, 308654, 266349, 90024, 267355, 144900, 28488, 160483,
    51323, 91054, 104785, 185840, 35872, 155813, 35728, 155685, 82388, 80840, 117948, 196262,
    65262, 176760, 131892, 215623, 25147, 39185, 337680, 90984, 252704, 1972, 53329, 101038,
    87206, 53129, 81321, 121209, 12425, 12454, 51886, 202516, 92855, 92872, 1694, 177191, 226230,
    77993, 1792, 166024, 90003, 181415, 121930, 34396, 90041, 28211, 120780, 171168, 135087,
    195410, 176487, 163326, 87401, 147312, 147341, 129610, 173500, 100027, 192124, 317092, 147761,
    258572, 112396, 172756, 243174, 112274, 210036, 81338, 220149, 36217, 12471, 262673, 137407,
    66042, 223645, 265334, 238006, 2424, 66526, 185518, 299543, 340990, 173791, 224341, 130338,
    24497, 131510, 24057, 38875, 242115, 247209, 93693, 39382, 164071, 164061, 137853, 190262,
    267552, 226880, 144921, 147926, 153802, 153333, 98933, 4490, 247575, 68101, 171455, 290696,
    156361, 48876, 4192, 78624, 183677, 290988, 165866, 110299, 12851, 177648, 81602, 132160,
    102547, 59093, 136665, 271254, 163662, 30113, 147753, 14146, 105882, 12975, 303392, 207150,
    38859, 314804, 105917, 78244, 284205, 147805, 58763, 188999, 226981, 251061, 39013, 58053,
    207256, 279297, 242705, 337514, 13237, 227001, 102987, 14318, 147384, 189083, 176848, 81406,
    102746, 258772, 118207, 185695, 235065, 39418, 33993, 93085, 58240, 14504, 186053, 147608,
    80733, 147960, 145963, 3684, 300646, 58312, 106141, 14632, 203792, 92410, 58365, 67776,
    253037, 183343, 84252, 173854, 210705, 84259, 138911, 15486, 309532, 68721, 192200, 25753,
    4053, 159614, 241370, 156587, 3013, 219888, 3030, 138716, 300628, 166445, 220265, 42809,
    12725, 90313, 122498, 121865, 278595, 122530, 308876, 173906, 32479, 25776, 13792, 175672,
    203368, 190309, 190324, 84337, 173609, 67282, 143406, 123244, 320267, 123259, 175833, 200973,
    225807, 118414, 136334, 290486, 162545, 68336, 221646, 90397, 68402, 4760, 160676, 67420,
    122824, 145730, 155993, 190183, 3172, 127951, 78795, 313027, 165965, 43045, 24201, 113053,
    181894, 103015, 25044, 25067, 188839, 80944, 12570, 112552, 284213, 192245, 135160, 222396,
    106029, 257610, 66806, 223669, 94182, 191367, 215800, 100408, 144016, 93770, 181770, 295092,
    39515, 54113, 15444, 93852, 171357, 307491, 192183, 3838, 33773, 67915, 328075, 93222, 156255,
    121720, 41864, 148122, 3005, 54186, 68093, 176995, 289211, 38883, 66187, 38900]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [138965, 14843, 138307, 132143, 221498, 242053, 243735, 222070, 183557, 112985, 24971, 332853,
    24188, 173313, 318251, 154448, 341002, 325892, 101898, 148393, 257942, 341011, 258985, 285319,
    26028, 341029, 328180, 238460, 341053, 305049, 320500, 328748, 320655, 154525, 341064, 320677,
    323565, 287405, 107103, 271364, 207783, 309604, 116068, 267820, 296981, 198429, 190455,
    139444, 69540, 341081, 189286, 148653, 5205, 327639, 314904, 224940, 16155, 210781, 192744,
    69812, 183074, 271453, 332670, 167167, 54688, 294786, 321507, 53583, 107312, 227422, 52239,
    278065, 116431, 5385, 280090, 337964, 70214, 257467, 208075, 265829, 252482, 208092, 329146,
    337799, 149094, 116729, 341098, 341109, 280174, 242065, 309828, 334468, 287689, 278150,
    263950, 341126, 341141, 214170, 5790, 186673, 259322, 341165, 162058, 26198, 208271, 212322,
    318791, 44745, 309883, 341182, 319227, 6009, 341193, 17197, 94972, 178685, 94977, 278915,
    17210, 327396, 79212, 29458, 276743, 79228, 79235, 326014, 186817, 17272, 264078, 59321,
    143472, 341207, 244764, 149598, 223929, 128728, 340341, 341219, 193274, 333440, 274583,
    313993, 103187, 208343, 341237, 238864, 146138, 162139, 268259, 244888, 268293, 304287,
    123674, 322304, 87936, 145415, 257509, 272326, 26343, 327760, 341262, 144621, 306576, 341272,
    59991, 264269, 341291, 225351, 178943, 134695, 145644, 17845, 71794, 149913, 195753, 160231,
    232244, 167959, 280511, 261089, 334486, 341297, 280561, 275469, 268489, 239120, 172111,
    140567, 270726, 225424, 283448, 309137, 337592, 272693, 140658, 239171, 157912, 244984,
    283472, 193838, 307989, 337679, 271813, 150133, 140700, 288115, 239246, 150202, 341317,
    315647, 270062, 99330, 306036, 133889, 306055, 341340, 248057, 18245, 124403, 103237, 46132,
    204762, 341346, 341366, 322534, 303720, 297597, 143725, 314112, 146271, 79410, 145227, 228667,
    46245, 273867, 184482, 223975, 133209, 133220, 62111, 292696, 117093, 341377, 218712, 308346,
    199391, 107989, 188054, 180345, 341398, 341422, 113373, 312565, 235396, 230971, 103887,
    191526, 282313, 231132, 20736, 334177, 330248, 255375, 241566, 237047, 314363, 20919, 182844,
    108419, 318104, 126469, 37539, 133947, 299192, 331148, 255576, 137095, 180779, 322692, 334690,
    322719, 47700, 136026, 341424, 142503, 337631, 200725, 234744, 318568, 341452, 304871, 299288,
    229796, 206169, 201509, 75009, 169690, 113577, 181165, 319894, 109208, 229857, 319940, 341469,
    277935, 312614, 33449, 103725, 246790, 341486, 182948, 129275, 40222, 142892, 316172, 98276,
    117706, 117719, 109410, 314476, 129363, 176269, 98331, 270939, 246878, 297177, 219361, 133615,
    27414, 310522]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [221763, 102197, 27465, 22383, 71, 30931, 9163, 110, 75508, 50714, 9074, 249199, 100608, 40795,
    219431, 246928, 83531, 219463, 31008, 104107, 27537, 151918, 27688, 75694, 144823, 75913,
    83117, 100698, 33581, 23031, 235924, 22858, 37248, 111885, 99632, 261606, 63197, 40970, 35351,
    214890, 256856, 27824, 127245, 129422, 86818, 642, 119703, 271080, 109629, 91623, 111089,
    91466, 111526, 80367, 83408, 31137, 63677, 136891, 120121, 38414, 104180, 188637, 9606, 63612,
    86332, 82224, 104354, 214250, 219602, 303367, 211755, 143084, 99966, 52913, 37316, 104574,
    56065, 240198, 164529, 48270, 1659, 1674, 232145, 38933, 111906, 83386, 211770, 183829, 35596,
    85887, 10000, 109719, 55886, 221480, 89347, 81353, 34449, 234867, 82319, 75881, 24279, 98514,
    89396, 130281, 37888, 75828, 76610, 230887, 1168, 55831, 136906, 237114, 28433, 219648,
    131778, 265355, 51754, 2308, 232686, 243151, 121572, 58690, 258649, 32259, 175712, 13290,
    294988, 232887, 80399, 120725, 77195, 135069, 1411, 23368, 99628, 38506, 247057, 1247, 34300,
    119732, 86840, 30181, 38759, 31328, 56036, 10231, 88680, 11456, 81114, 114213, 309562, 159165,
    100580, 87180, 3351, 303625, 12258, 211801, 252802, 153300, 57739, 248778, 162665, 207234,
    121325, 144242, 127785, 122878, 11310, 109944, 33941, 101232, 247174, 242332, 93673, 132374,
    186167, 76738, 58139, 121639, 243551, 58270, 78320, 215784, 235099, 133745, 186270, 313042,
    51994, 93162, 58546, 219863, 106444, 223757, 68246, 13948, 238309, 171696, 189964, 28353,
    88877, 104512, 101095, 197346, 170998, 236702, 251600, 23599, 120579, 76789, 111561, 231687,
    56005, 81044, 84065, 76426, 91846, 235665, 114111, 219975, 100994, 89996, 28876, 65322,
    134168, 164209, 155728, 137427, 131387, 128048, 215313, 128077, 146953, 171163, 83662, 2560,
    263315, 52807, 260817, 114379, 143306, 50647, 53412, 12539, 198185, 105923, 144990, 284322,
    105983, 226785, 25491, 135144, 15259, 58038, 189064, 92978, 222313, 250955, 205700, 143327,
    203688, 263362, 101670, 24584, 300128, 247563, 203143, 250817, 155119, 281798, 233005, 39462,
    161686, 4497, 58302, 67731, 58330, 271197, 32401, 162418, 159546, 176986, 105489, 111292,
    68675, 171427, 121800, 67005, 115366, 213816, 278735, 106517, 106540, 148178, 48837, 198042,
    122572, 303639, 111357, 13773, 32481, 101391, 156453, 106628, 147734, 112924, 114904, 148219,
    78733, 207602, 294032, 244036, 177773, 338139, 103056, 204130, 212153, 209498, 148813, 276661,
    107366, 287741, 327683, 70462, 44524, 341490, 272392, 70884, 59300, 249757, 341518, 123408,
    296554, 271501, 291666, 341529, 204435, 182330, 294222, 308806, 6259, 103675, 209634, 341545,
    341558, 6920, 258055, 140382, 193677, 273645, 341571, 141870, 191077, 129009, 315949, 341595,
    180318, 316301, 200802, 246211, 113980, 74114, 262985, 341610, 281189, 188231, 326968, 223991,
    310844, 327501, 142400, 117482, 108996, 307206, 265066, 288908, 199951, 199958, 74892, 299316,
    286795, 117593, 316351, 181205, 30870, 296394, 100574]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9070]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9070]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [75400, 54813, 30947, 63164, 172811, 63218, 99561, 50756, 80543, 98453, 143020, 75665, 34756,
    10058, 31083, 502, 133619, 55349, 112047, 83237, 31213, 31155, 37624, 160515, 27754, 31117,
    48274, 89918, 86966, 91826, 36182, 36287, 155305, 164486, 129962, 92060, 237290, 24369,
    274504, 122215, 249323, 127426, 241189, 89567, 76130, 250463, 98787, 37358, 28860, 57676,
    25193, 146960, 136690, 101599, 278833, 127504, 104877, 173832, 156140, 36256, 13367, 249384,
    278623, 156351, 177132, 287205, 341620, 259015, 119640, 192784, 116621, 95039, 17238, 299769,
    260607, 85207]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75400, 54813, 48197, 30947, 63164, 100653, 27574, 50756, 143020, 48274, 34762, 307419, 10058,
    31083, 236548, 55349, 112047, 83237, 31155, 28126, 89918, 76262, 54906, 27754, 158916, 55123,
    37624, 64229, 211736, 98505, 36287, 145406, 127316, 51670, 53997, 241189, 76130, 55569,
    164486, 2362, 24369, 215677, 156351, 9459, 243087, 1381, 226149, 101116, 170292, 28749,
    250463, 184613, 127605, 98787, 28860, 23973, 133636, 25193, 31761, 127504, 104877, 181529,
    118173, 274504, 43372, 192312, 226636, 121849, 177132, 29276, 287205, 341640, 119640, 192784,
    16516, 339377, 17238, 291656, 59743, 157458, 341660, 328123, 260607, 341672, 195065]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [221763, 230811, 75400, 22383, 110, 90934, 219431, 50714, 27537, 27778, 75665, 40795, 104107,
    83531, 31008, 219463, 63197, 246928, 22813, 27688, 99561, 83117, 75913, 49516, 164312, 37316,
    37248, 235924, 100698, 252296, 22858, 83312, 321811, 196715, 111885, 261606, 144835, 98453,
    99632, 127245, 91623, 133619, 642, 31213, 271080, 63677, 104180, 294834, 303367, 136891,
    91466, 80367, 55280, 83386, 219602, 41355, 502, 38414, 104354, 86966, 64121, 155177, 75845,
    31117, 23250, 82224, 99966, 160515, 64389, 129962, 27844, 76610, 127998, 143109, 76262,
    164005, 206001, 89347, 37888, 37612, 1411, 119732, 56182, 54015, 183829, 164529, 236219,
    80399, 55906, 89396, 127426, 120419, 55831, 104574, 242015, 28876, 146960, 41089, 64006,
    34449, 10000, 82319, 38582, 28036, 222017, 135069, 170998, 236702, 27887, 76789, 111561,
    35611, 247071, 10231, 28433, 38933, 11456, 41569, 56712, 24369, 134168, 128048, 2465, 176794,
    136690, 42360, 101232, 219863, 234867, 1394, 104512, 130281, 101095, 230679, 99708, 56005,
    173191, 86840, 38759, 235679, 87091, 56065, 88680, 297411, 1724, 92060, 98780, 321448, 265355,
    104631, 237290, 65265, 238210, 207097, 100994, 89996, 65322, 236205, 28908, 23771, 57676,
    155728, 226329, 153300, 248778, 144242, 42265, 11279, 11310, 278833, 52815, 121115, 104690,
    85953, 127530, 173832, 144990, 226785, 267542, 289240, 135144, 15258, 93673, 222313, 250955,
    281798, 58270, 36321, 138536, 313042, 51994, 67731, 14775, 121800, 249323, 213816, 77636,
    13773, 341692, 156411, 185392, 166575, 106628, 13948, 106709, 171696, 88869, 98514, 63767,
    99628, 215160, 89567, 84065, 83341, 32178, 91847, 160509, 83638, 88949, 37358, 234971, 89654,
    80666, 28895, 211801, 57689, 163124, 76723, 57089, 263315, 11321, 260817, 41746, 127504,
    109808, 143306, 252763, 53412, 251763, 132335, 12539, 231468, 200337, 284322, 105983, 25491,
    90135, 66640, 207418, 252996, 36229, 58038, 226841, 110011, 76742, 253020, 247539, 263362,
    293890, 156140, 156159, 34922, 12642, 247563, 203143, 88510, 196822, 222557, 250817, 155119,
    215784, 134241, 4497, 112680, 181586, 312673, 32401, 101774, 184242, 106195, 88742, 166332,
    267620, 223619, 138238, 28317, 162418, 159546, 176986, 14714, 148104, 115315, 68675, 171427,
    303773, 156317, 135311, 136282, 118320, 249384, 238137, 106444, 67005, 278623, 106540, 148178,
    128590, 153201, 39622, 67189, 66294, 115396, 311092, 30498, 170845, 32066, 226688, 114824,
    94022, 82456, 66325, 77735, 251831, 148219, 294032, 15926, 341699, 341717, 300700, 111387,
    341641, 116165, 253699, 212153, 148813, 164120, 206737, 116601, 116621, 198663, 167493,
    202295, 85773, 341731, 341490, 263969, 113260, 70842, 132624, 79153, 247886, 70884, 95085,
    204401, 341518, 340526, 123450, 182330, 17504, 299769, 294222, 290197, 337009, 337530, 6259,
    267126, 88618, 211218, 341754, 302732, 193443, 341768, 341558, 306021, 6920, 123885, 193677,
    130654, 273645, 270704, 270039, 45728, 145139, 298392, 258257, 220862, 337609, 335739, 150176,
    228615, 315949, 293514, 246211, 196023, 281189, 229498, 326968, 310844, 97728, 266726, 234623,
    341784, 332529, 137111, 133400, 108857, 130917, 21555, 250739, 307214, 265066, 299316, 319907,
    278435, 181205, 30870, 296394]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [9070]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [80203, 82039, 29845, 214789, 37266, 9074, 75498, 40898, 75694, 9455, 22573, 75446, 242839,
    80543, 137140, 27707, 86818, 85371, 9493, 134053, 170082, 109629, 40953, 119959, 48272, 41189,
    75641, 35596, 35502, 24265, 23949, 219550, 247006, 147446, 48256, 109699, 170511, 89574, 1514,
    184664, 309678, 271282, 23991, 232960, 225775, 11224, 28270, 58330, 119789, 105629, 223757,
    257392, 278748, 31137, 86332, 89918, 101077, 30135, 63788, 75836, 88917, 63845, 31601, 52564,
    207011, 76503, 238037, 336806, 161094, 28915, 166069, 234989, 122878, 241242, 341803, 13290,
    77035, 200226, 163526, 189093, 77565, 233005, 58302, 161705, 266840, 143251, 198325, 24740,
    123086, 207301, 78651, 38137, 122655, 253361, 78703, 105757, 25893, 177723, 341808, 334753,
    178100, 157114, 17385, 228152, 95467, 167926, 161486, 341571, 183096, 88651, 316660, 188189,
    143842, 341835, 293189, 275636, 117518, 322731, 199897, 331204, 117593, 338561]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [80203, 29845, 214789, 37266, 54813, 63218, 63164, 235642, 89203, 30947, 75694, 40898, 9455,
    75446, 22573, 80543, 214822, 86818, 221784, 85371, 9493, 99538, 63562, 170082, 24265, 247006,
    35502, 75641, 35351, 1548, 243098, 40953, 9802, 158986, 242883, 159010, 64202, 89574, 1514,
    207011, 104270, 309678, 225775, 11224, 43208, 171631, 257392, 48274, 22929, 104923, 1021,
    10416, 63788, 88917, 63845, 127366, 197290, 89755, 3351, 53296, 234989, 241242, 242322, 77035,
    294988, 4552, 287318, 161705, 237970, 266840, 143251, 123086, 122655, 77696, 78703, 105757,
    220456, 157114, 59300, 204435, 258055, 167926, 337566, 72025, 254454, 168109, 341854, 274856,
    213970, 239725, 74151, 117518, 199897, 316351, 341864]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [102197, 80203, 54813, 100608, 71, 63164, 249199, 30947, 22573, 63218, 9074, 75694, 172811,
    80543, 31083, 33581, 27824, 164330, 86818, 214822, 119703, 23031, 40970, 109629, 63562,
    111089, 55886, 35351, 214890, 9493, 143084, 144823, 52913, 111526, 158986, 232145, 114239,
    31581, 48270, 27766, 63612, 101400, 38506, 136906, 56036, 89574, 164486, 240198, 211755,
    114213, 271282, 332928, 2308, 109944, 33941, 13290, 274504, 235099, 133745, 223757, 188637,
    31137, 28353, 1659, 10416, 30181, 31328, 237114, 219648, 159165, 3351, 171163, 25193, 162665,
    65005, 101599, 122878, 114379, 242322, 198185, 106013, 143338, 294988, 13367, 233005, 39462,
    58302, 237970, 144735, 121778, 48837, 156351, 87642, 303639, 287205, 259015, 259086, 272392,
    95039, 193242, 59300, 296554, 204435, 153919, 95467, 258055, 275453, 326076, 341571, 274856,
    316301, 274277, 74151, 188231, 223991, 327501, 322729, 199897, 117593, 316351, 341864]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [80203, 27442, 75400, 54813, 219431, 30947, 50714, 63164, 27778, 89203, 63218, 80543, 104107,
    144823, 99561, 164312, 172811, 49516, 22858, 235924, 214953, 98453, 48274, 40970, 232534,
    89271, 55206, 195, 35351, 83257, 98474, 63562, 40305, 127260, 197666, 127366, 206330, 188637,
    243098, 164529, 75845, 38414, 232145, 112047, 34778, 10836, 91888, 136906, 143109, 112112,
    191294, 30073, 89347, 214250, 23178, 55362, 119972, 91518, 10416, 37888, 27887, 160509, 89574,
    88680, 164005, 86966, 222017, 89396, 32178, 131786, 10014, 1548, 28036, 28063, 63767, 135069,
    159010, 170292, 88435, 235036, 171113, 104710, 34449, 80399, 101077, 104482, 1216, 56005,
    63990, 89415, 54591, 112110, 11060, 176345, 164486, 302521, 173083, 117850, 155327, 3351,
    220014, 211801, 136690, 52815, 121115, 109850, 109808, 143306, 27846, 111559, 76359, 23250,
    56036, 91728, 83552, 50413, 102784, 238220, 326509, 35920, 185217, 42098, 83662, 137692,
    105046, 35961, 197451, 58690, 136254, 58732, 93673, 237970, 24166, 50993, 103494, 197346,
    170998, 257070, 235665, 88949, 2182, 93512, 197290, 100994, 231194, 28895, 134168, 232403,
    171163, 163124, 275281, 31761, 39340, 25420, 207396, 289240, 15235, 135144, 147560, 115128,
    226413, 122188, 247563, 43319, 52582, 122215, 235099, 32374, 112718, 138217, 252944, 58546,
    68675, 68699, 121800, 114745, 67094, 77636, 243720, 115396, 341872, 122655, 41960, 287370,
    106709, 284557, 148219, 35046, 290179, 161845, 3134, 99035, 99802, 100087, 99054, 207352,
    32139, 104939, 247057, 76426, 83341, 28433, 98780, 37358, 104690, 127504, 197464, 121601,
    163558, 207418, 39366, 106013, 110011, 263362, 34922, 163526, 294988, 13367, 88510, 196822,
    222557, 185791, 156192, 67818, 216031, 215832, 226449, 32447, 201379, 66932, 68023, 326540,
    176984, 14714, 195481, 148104, 14737, 111292, 243674, 118320, 132122, 13660, 262712, 206472,
    121778, 216201, 39596, 290945, 111326, 67055, 4159, 106540, 200405, 156351, 177405, 122552,
    100060, 66294, 185406, 78661, 189964, 132588, 52131, 68837, 77776, 68380, 115558, 119294,
    262276, 39695, 12893, 121872, 43013, 166662, 39132, 100001, 283052, 315141, 210152, 219905,
    112507, 93472, 295190, 294032, 159865, 259015, 94487, 15926, 341699, 300700, 341892, 341909,
    101934, 279993, 253699, 307721, 148813, 161017, 253802, 341920, 206737, 319402, 16720, 182166,
    149158, 238675, 70427, 263984, 272614, 162083, 160091, 91287, 220614, 17176, 329449, 264010,
    70842, 241103, 79153, 26257, 95039, 130604, 222871, 59300, 154754, 123408, 337976, 204435,
    153919, 309904, 308718, 182330, 285803, 294222, 251338, 45028, 341549, 328096, 283296, 193437,
    6920, 258055, 341943, 295612, 322411, 167926, 140429, 273645, 341957, 72025, 270704, 82927,
    189534, 99300, 132836, 172149, 239215, 341978, 133911, 158067, 245072, 168392, 262819, 160259,
    332900, 72469, 26646, 212793, 259814, 30694, 274856, 20315, 337380, 334164, 328196, 239725,
    188030, 33299, 316301, 274277, 246211, 341992, 20573, 196023, 327501, 264824, 208794, 255536,
    234659, 133400, 108857, 151674, 214578, 196943, 250739, 21648, 126690, 333292, 325290, 252526,
    316097, 342015, 255917, 278435, 316351, 109223, 201269, 27355, 195122, 126793, 301997, 342020,
    113699, 188575, 98309]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [221763, 102197, 22383, 22813, 100608, 219463, 27688, 75913, 75665, 83117, 34762, 27754, 83531,
    40795, 127245, 31008, 37248, 23031, 71, 100698, 31083, 31213, 642, 27824, 214822, 63197,
    214890, 80367, 229954, 111089, 76130, 104354, 48270, 271080, 109629, 133619, 111868, 10058,
    37316, 86818, 31155, 99966, 211770, 155305, 91826, 111526, 63677, 23824, 83386, 303367,
    143084, 136891, 31137, 104180, 136968, 101400, 34256, 219648, 183829, 76524, 321448, 28860,
    243151, 57676, 109944, 258649, 83408, 41089, 28353, 101103, 1411, 55831, 48369, 38933, 82224,
    250463, 258520, 129962, 265355, 87180, 128048, 43208, 81353, 36287, 58270, 215784, 58302,
    133745, 93162, 133763, 106444, 111885, 131727, 234867, 82319, 38582, 55906, 127426, 99628,
    38506, 76610, 120419, 86840, 38759, 215088, 104574, 56065, 76454, 219602, 92060, 159394,
    234971, 159165, 41569, 191682, 11310, 33941, 121186, 200337, 90135, 66640, 15259, 58038,
    186167, 92988, 222313, 250955, 143338, 243551, 203143, 281798, 161686, 138536, 145014, 153363,
    106381, 112871, 249384, 238137, 278735, 144552, 198042, 87642, 68246, 111357, 13773, 311092,
    106628, 287205, 238309, 204055, 103056, 204130, 259086, 119640, 192784, 209498, 280058,
    164120, 272392, 193242, 95085, 341518, 298207, 299769, 259418, 88618, 302732, 84756, 301045,
    326076, 322387, 220813, 315949, 262985, 326968, 310844, 260607, 342032, 117518, 21626, 108996,
    142568, 182902, 299316]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [221763, 37266, 80337, 75665, 27537, 131572, 75446, 22813, 63197, 214822, 83117, 235642, 100698,
    27688, 31008, 261607, 117784, 83531, 83312, 37248, 31213, 99538, 88427, 196715, 144835, 27824,
    127245, 127078, 31083, 85371, 133619, 85833, 642, 221784, 104354, 136891, 242702, 76437,
    10231, 203607, 215121, 252462, 63677, 82319, 1411, 104560, 83386, 202243, 128048, 31117,
    89240, 9802, 24265, 55738, 76610, 76262, 262529, 54015, 99966, 237891, 303367, 183829, 76524,
    54075, 11279, 111885, 40953, 49587, 104180, 41089, 224974, 219708, 230679, 183531, 120419,
    38759, 81057, 120548, 92060, 234971, 104631, 207097, 236205, 57676, 226329, 215670, 43208,
    81353, 258649, 200337, 24584, 58270, 133745, 93162, 249323, 156411, 24781, 77691, 122656,
    64006, 104923, 234867, 1394, 55920, 236702, 127426, 100926, 215160, 99708, 88917, 55831,
    86840, 64202, 63845, 64389, 219602, 202464, 321448, 89654, 80666, 41569, 28876, 56312, 90135,
    66640, 15258, 252996, 58038, 250955, 127863, 86342, 203143, 281798, 215784, 138536, 191923,
    161705, 48736, 267620, 28317, 14775, 135311, 153363, 130381, 266840, 249384, 166402, 213816,
    144552, 77622, 311092, 170858, 171631, 114824, 94022, 77696, 92451, 251831, 214456, 342054,
    198663, 337826, 298118, 327305, 95085, 249757, 341518, 299769, 337530, 88618, 211218, 223471,
    220775, 299867, 220813, 45728, 332134, 335739, 150176, 228615, 213970, 315949, 262985, 326968,
    310844, 342065, 264890, 117518, 293026]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [88377, 22337, 22381, 249192, 75665, 75454, 235642, 131572, 224845, 22813, 100776, 215, 214822,
    37652, 127176, 9559, 71, 117784, 31083, 144835, 27824, 28400, 86668, 80243, 129924, 33841,
    76130, 232133, 252462, 27754, 133619, 23824, 76437, 104354, 40336, 119529, 242702, 196715,
    111868, 55738, 1411, 104560, 120114, 83408, 278686, 24265, 250439, 76533, 35917, 235955,
    31117, 54363, 31342, 64202, 55769, 31626, 296416, 258520, 184881, 11422, 109897, 238287,
    234971, 28860, 66505, 215670, 109946, 293957, 51936, 49587, 89240, 36119, 34256, 23045,
    230679, 63923, 99708, 84065, 88917, 91846, 81057, 263210, 76524, 166711, 28274, 58812, 135311,
    198042, 342084, 77691, 85972, 122656, 284639, 103638, 53936, 226017, 243087, 38582, 120419,
    160542, 63830, 221481, 250463, 76454, 55455, 104270, 225711, 92060, 159394, 41569, 43208,
    11363, 200337, 37376, 226867, 112630, 197009, 106088, 138536, 101307, 145014, 121694, 177574,
    13595, 14775, 106349, 78446, 12713, 198319, 249384, 211386, 266977, 77622, 93987, 24781,
    42897, 13887, 77696, 281491, 77807, 305269, 283059, 77118, 342104, 214456, 204055, 204156,
    119640, 253874, 333853, 70334, 275769, 337826, 16632, 342114, 342142, 70498, 103093, 72072,
    225455, 313770, 235285, 160254, 7532, 342159, 144089, 338456, 338981, 342169, 310844, 272125,
    260607, 117518, 142560, 342184, 74778, 308559, 293049, 143992, 248653, 278478]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [54771, 102197, 75391, 22337, 214852, 131572, 100608, 100776, 235642, 27690, 27754, 129924, 215,
    34762, 75454, 100698, 37652, 9428, 9559, 237, 188643, 214822, 75913, 31083, 109629, 27824,
    11100, 120161, 31155, 111868, 10058, 250439, 71, 22608, 229954, 101400, 48369, 50429, 31471,
    91826, 143084, 10390, 76533, 40795, 31008, 111885, 242702, 104180, 101103, 76130, 55455,
    119529, 278686, 136968, 31342, 10231, 82224, 35383, 183829, 265355, 243151, 66505, 109944,
    186167, 41089, 226149, 38582, 23824, 76789, 76610, 81044, 55769, 38933, 219648, 159165, 53101,
    3382, 241243, 81353, 15259, 2763, 133745, 68456, 226017, 155262, 243087, 28353, 36119, 34256,
    23045, 99708, 86840, 104542, 250463, 109897, 238287, 159394, 147014, 28860, 35917, 284168,
    80666, 207377, 128048, 207234, 65494, 33941, 11363, 263359, 258649, 134004, 143338, 36287,
    276492, 203143, 281798, 215784, 58302, 58808, 271197, 68246, 191786, 238309, 281491, 3137,
    305269, 50036, 114975, 297534, 53020, 220391, 336369, 212048, 203274, 333853, 275769, 16632,
    110652, 287727, 70471, 186618, 342142, 70498, 254027, 84625, 190646, 193242, 193288, 6258,
    342203, 132752, 88618, 124325, 235285, 160254, 7532, 217775, 241493, 144089, 218669, 304649,
    315949, 117184, 262985, 342211, 299316, 143992, 188537, 48105]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [102197, 27442, 75400, 54813, 71, 30947, 75508, 50714, 63164, 219431, 40795, 31008, 100608,
    214852, 104107, 34762, 27690, 80543, 83531, 227, 143020, 75913, 144823, 50756, 27574, 27754,
    100698, 33581, 48274, 9428, 31083, 23031, 175641, 83274, 50267, 158916, 214822, 229954, 40970,
    55206, 83257, 98474, 195, 145406, 214890, 226017, 271080, 27824, 232534, 119703, 83408, 31137,
    104180, 109629, 111089, 127605, 22608, 83237, 188637, 10058, 127366, 111526, 31155, 241189,
    11100, 55349, 196600, 214250, 303596, 80560, 112047, 9606, 109719, 143084, 35351, 34449,
    101400, 232145, 76130, 243098, 219602, 303367, 10390, 86818, 38414, 155262, 10416, 38582,
    76789, 82224, 50429, 191294, 30073, 155305, 55569, 183829, 85887, 10000, 1334, 136968, 23824,
    27887, 170292, 81044, 10231, 38933, 37624, 56065, 111906, 164486, 159389, 251046, 137635,
    235036, 91518, 41089, 134927, 80399, 243087, 1381, 55906, 28063, 34256, 30181, 31328, 104542,
    250463, 50413, 117825, 321448, 243151, 171111, 52807, 109944, 121115, 241243, 28353, 1371,
    226149, 120725, 104512, 37902, 183523, 136906, 86840, 152017, 219648, 112110, 76643, 76454,
    91058, 131778, 258520, 265355, 159165, 100580, 3351, 220014, 53101, 183603, 282943, 278833,
    114271, 127504, 104877, 214033, 53406, 81353, 258649, 93673, 36287, 24166, 236702, 251600,
    111561, 35611, 99628, 38506, 76610, 55831, 91846, 257070, 173711, 202464, 93512, 159394,
    114213, 65322, 303625, 226329, 256267, 171163, 133636, 207234, 33941, 121554, 263359, 284322,
    186167, 36256, 122188, 58270, 215784, 235099, 58302, 133745, 192361, 258819, 156281, 111292,
    12713, 133763, 156351, 266977, 68246, 29276, 284557, 238309, 90362, 115558, 290189, 248749,
    122804, 43013, 58621, 262731, 114975, 99802, 145591, 315141, 207366, 37473, 219905, 32139,
    1659, 104931, 77195, 101103, 197346, 170998, 76359, 76426, 215088, 56036, 28433, 102586,
    164799, 28860, 284168, 80666, 326509, 207377, 290472, 11310, 296625, 77464, 121601, 128180,
    105118, 144990, 66640, 15235, 15259, 92988, 222313, 111207, 143338, 13367, 122936, 247563,
    203143, 196822, 222557, 52582, 281798, 272917, 233005, 39462, 243571, 192312, 271197, 2901,
    256345, 122401, 177384, 153363, 14792, 114685, 106381, 243674, 121800, 39596, 112871, 111326,
    106444, 278735, 144552, 263092, 122552, 87642, 111357, 132520, 68279, 84334, 146045, 341872,
    156453, 41960, 287205, 148219, 123283, 166621, 89156, 132588, 306233, 68380, 119294, 110347,
    263021, 68456, 3137, 121872, 50036, 297534, 39132, 100001, 128650, 118454, 210152, 135390,
    91158, 220391, 192433, 336369, 321832, 207602, 258216, 177773, 259015, 321992, 203274, 178070,
    341640, 204130, 253699, 119640, 192784, 256448, 161017, 253802, 280058, 164120, 249713,
    107496, 16632, 273308, 186618, 342142, 70498, 332600, 193188, 182213, 186668, 162083, 79153,
    26257, 95039, 130604, 339377, 59300, 341518, 154754, 123408, 285807, 251338, 254249, 308806,
    6233, 45028, 289133, 341549, 309061, 6759, 146510, 6920, 258055, 123885, 84756, 140382, 17988,
    124325, 245109, 273825, 160259, 332900, 263049, 26646, 60149, 217775, 26681, 60242, 301834,
    241493, 337380, 218669, 246154, 141939, 151136, 315949, 316301, 274277, 246211, 324083,
    108072, 341660, 188182, 286552, 326968, 308409, 224769, 341784, 288831, 260607, 21626, 108996,
    142568, 126690, 199951, 199958, 182902, 299316, 342015, 50155, 336068, 256008, 201269, 143994,
    195157, 62864, 175336, 40752, 342231, 48105, 328260]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54771, 52896, 75391, 27465, 30931, 110, 100653, 9074, 104168, 22383, 48197, 27537, 75694,
    136159, 209092, 80243, 80367, 55007, 9545, 102362, 219463, 28126, 127245, 63197, 158948,
    50209, 120121, 234867, 34488, 117850, 111885, 113789, 37316, 82319, 51670, 1674, 98514, 38759,
    104558, 64737, 64229, 219975, 160620, 51754, 293946, 215677, 32259, 91012, 89396, 64484,
    221480, 165142, 11456, 104989, 89654, 89996, 23973, 134168, 211801, 121325, 144242, 122878,
    131983, 260817, 25491, 101670, 243551, 155119, 232842, 101733, 177132, 284640, 328585, 338184,
    315396, 95085, 209634, 342242, 341610, 281189, 328123, 296344, 74892, 286795, 195065]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [30931, 27465, 110, 9074, 27778, 104168, 136159, 22383, 75694, 27537, 63218, 172811, 98453,
    214953, 219463, 80367, 261606, 83117, 235924, 37248, 127245, 63197, 158948, 63677, 143109,
    89574, 99966, 173083, 120121, 234867, 98514, 211749, 89996, 136891, 37316, 40305, 82319, 1674,
    38759, 197666, 211770, 164529, 117850, 219975, 23973, 122878, 31761, 32259, 122215, 93162,
    111885, 48270, 89396, 63767, 135069, 1411, 56005, 160509, 221480, 104574, 88680, 176345,
    86966, 120161, 31471, 76533, 11456, 87180, 134168, 211801, 153300, 83662, 136690, 260817,
    41765, 105983, 25491, 58038, 76738, 243551, 155119, 161686, 156192, 121778, 198042, 177132,
    147734, 283052, 296924, 294032, 338184, 148813, 276661, 139623, 315396, 95085, 182330, 294222,
    259418, 45289, 220813, 322411, 273645, 311235, 237022, 281189, 310844, 108857]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54771, 75391, 22337, 9074, 110, 27778, 63218, 80243, 98453, 129924, 37652, 281735, 55007, 9888,
    214953, 102362, 9545, 300121, 188643, 50209, 119972, 197666, 55455, 55362, 111885, 120595,
    143109, 76845, 34488, 31471, 164529, 117850, 160620, 242702, 1674, 23245, 104558, 89574,
    250439, 11060, 35379, 165142, 66505, 23973, 54408, 3382, 188914, 289240, 115171, 122215,
    84407, 14070, 51670, 222017, 91012, 89396, 63767, 28749, 48369, 64737, 88680, 84106, 231194,
    256906, 134168, 211801, 127633, 122860, 104667, 252745, 41765, 197456, 114489, 147596, 232842,
    101733, 156192, 28637, 225188, 13999, 115577, 53020, 14168, 149158, 238675, 315396, 99859,
    153919, 193288, 158067, 126106, 144089, 20315, 342270, 281189, 328123, 328650, 324818]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [221768, 54771, 75391, 22337, 27465, 30931, 100653, 9074, 214869, 37652, 80243, 129924, 102362,
    48197, 55007, 9632, 63218, 9545, 55455, 300121, 50209, 34882, 250439, 219463, 120595, 1674,
    31304, 104558, 64523, 11060, 160620, 188914, 185374, 32259, 247174, 148269, 206192, 120121,
    98514, 91012, 23245, 64484, 28749, 48369, 221480, 64737, 165142, 114178, 84106, 89996, 23973,
    54408, 232842, 101733, 156192, 38108, 28637, 66327, 275369, 225188, 70471, 315396, 209634,
    144089, 342270]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [80203, 34145, 50205, 49468, 49502, 27907, 9163, 27537, 219431, 27778, 91365, 40837, 22813,
    22858, 235473, 75845, 49516, 22578, 75665, 80543, 158888, 269, 27707, 235642, 136891, 31423,
    35296, 40324, 28096, 54916, 235924, 85371, 53969, 9455, 88427, 143029, 224845, 104141, 402,
    261607, 31117, 22749, 113819, 119959, 53944, 40953, 263177, 144835, 38414, 55280, 9802, 9814,
    270196, 196715, 34813, 103784, 133619, 145373, 50844, 197254, 35556, 83211, 55198, 24265,
    99708, 1506, 89396, 37888, 56001, 88917, 86840, 224974, 170998, 120419, 1296, 302229, 50328,
    164529, 252462, 101077, 247006, 202243, 170220, 10014, 104931, 27887, 1411, 23250, 153579,
    10276, 88934, 28433, 104560, 81057, 252650, 175563, 28778, 82506, 104270, 76437, 91728, 76403,
    83552, 64303, 86966, 161045, 104923, 91888, 861, 257215, 127384, 53953, 41121, 103494, 101420,
    219708, 91054, 231687, 32178, 104410, 112112, 109759, 117813, 103966, 76300, 203624, 35701,
    40400, 127436, 160542, 164005, 104340, 197666, 279729, 104354, 85387, 91864, 1548, 63767,
    10198, 143109, 63845, 55587, 27844, 257066, 55920, 103507, 31598, 100926, 92060, 184664,
    309678, 175587, 65733, 54075, 222351, 41569, 34396, 12281, 337680, 146953, 2465, 215670,
    224432, 57072, 195354, 43208, 147761, 41746, 314804, 38875, 48719, 89574, 65019, 114274,
    238287, 234971, 242231, 12066, 118023, 117934, 82390, 114239, 12100, 130412, 155728, 236219,
    166711, 232403, 250301, 144304, 1894, 272908, 163326, 65780, 53329, 247121, 121424, 56544,
    201461, 136993, 28270, 52815, 104690, 215368, 231203, 121209, 243357, 236771, 58690, 76874,
    77260, 77993, 171063, 104631, 42094, 173712, 220014, 231194, 173735, 266349, 128077, 83662,
    76941, 77362, 57788, 120863, 105046, 57908, 43217, 258572, 53143, 127504, 109808, 104710,
    241214, 51886, 197464, 114427, 127863, 24584, 152068, 163526, 196822, 93726, 36305, 15375,
    236904, 106131, 68093, 237970, 161773, 4022, 67055, 106507, 24740, 122530, 77636, 175814,
    24781, 89077, 85972, 122732, 257392, 181814, 181830, 77220, 165230, 64867, 155862, 57676,
    234989, 56830, 230907, 261715, 261853, 39225, 121019, 41674, 177204, 57818, 24429, 103859,
    165438, 51830, 232169, 121077, 166198, 147312, 132318, 186156, 25420, 98848, 200337, 289240,
    263269, 202595, 226867, 86342, 105277, 189093, 186226, 235065, 181755, 101268, 118239, 201667,
    138536, 105381, 92410, 171357, 67889, 28317, 132061, 88752, 68671, 111299, 322995, 198319,
    13660, 156325, 123048, 110257, 138307, 220265, 128561, 106540, 155981, 186289, 243720, 342084,
    175602, 177081, 67189, 123086, 185391, 13822, 84334, 98997, 156411, 32066, 309404, 13887,
    226688, 290166, 166503, 77696, 185392, 106620, 243735, 78680, 123246, 156465, 86477, 81542,
    136326, 91146, 81562, 35046, 93395, 262276, 15554, 161845, 3134, 39720, 34035, 99802, 283059,
    211845, 186122, 112507, 93472, 3212, 215955, 188841, 249082, 56848, 35761, 50377, 105917,
    13151, 90135, 58763, 251061, 203872, 279297, 13237, 198201, 156140, 101670, 34922, 159444,
    257610, 234932, 232729, 200244, 200267, 106088, 93095, 15398, 36058, 93162, 191923, 15408,
    181770, 101753, 32394, 161705, 32405, 83912, 105469, 114578, 29182, 215880, 68638, 176984,
    14737, 58546, 156269, 2954, 14775, 223713, 165717, 118320, 66971, 66187, 200387, 144414,
    170477, 153201, 263474, 30498, 123172, 190309, 24862, 253135, 166539, 166575, 122736, 225175,
    110299, 200973, 106709, 166597, 68837, 14997, 15077, 160678, 12893, 77807]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [24969, 237337, 159644, 103638, 271252, 77118, 190203, 39013, 13218, 290811, 257871, 37675,
    4497, 3684, 110129, 156192, 203157, 132457, 159563, 148066, 14714, 15486, 42630, 253080,
    135311, 266840, 249384, 238155, 13718, 78570, 143251, 122616, 32481, 82681, 92451, 136767,
    15516, 59101, 4333, 240462, 249522, 68929, 78822, 26028, 106977, 307373, 319296, 342279,
    274515, 106998, 341064, 259015, 311981, 267671, 320677, 287405, 107103, 309604, 296489,
    190434, 15934, 341699, 342299, 300700, 101934, 211503, 154562, 259066, 271394, 253699, 308939,
    342314, 207849, 271453, 212153, 44228, 70065, 330956, 107312, 206501, 5443, 192907, 84525,
    342320, 294766, 319402, 334747, 116629, 157114, 149033, 337795, 342338, 113208, 16758, 167418,
    227628, 209513, 342363, 238675, 242065, 85773, 70427, 311484, 52667, 342114, 266176, 16877,
    50487, 342372, 263984, 113260, 261026, 186673, 342396, 336883, 197315, 274789, 160091, 275985,
    17043, 5869, 268065, 326669, 17176, 298118, 217035, 153832, 217053, 17197, 94977, 232444,
    326014, 17272, 315512, 342407, 204401, 340043, 342416, 36709, 59338, 128704, 182303, 103162,
    154754, 304223, 244754, 264147, 296537, 298167, 268105, 146098, 244770, 296555, 193274,
    153919, 236369, 299769, 266207, 6124, 342441, 251338, 254281, 342462, 71287, 59569, 267093,
    123489, 157392, 267126, 186964, 342478, 71399, 45129, 289454, 268293, 228152, 193379, 341549,
    71486, 87936, 211218, 328855, 6629, 261331, 206827, 193503, 6749, 306576, 342493, 223471,
    342505, 71754, 320940, 157727, 167926, 160229, 342524, 324258, 149957, 217447, 161486, 157800,
    342543, 223037, 300344, 275469, 95581, 228453, 239120, 285858, 337141, 319499, 99300, 258257,
    157912, 153051, 217612, 30679, 337679, 332480, 157966, 140700, 124212, 320984, 157999, 288207,
    300511, 124324, 7334, 88811, 322490, 187210, 245170, 124407, 297031, 230267, 26646, 204770,
    262835, 341364, 217752, 85781, 292012, 7616, 261344, 128927, 60164, 275523, 168446, 314112,
    323153, 326775, 251398, 273867, 79498, 299480, 292116, 283627, 251001, 135658, 140924, 60432,
    198853, 305836, 189646, 286048, 150413, 342554, 294322, 194102, 150484, 202333, 150518,
    289867, 312446, 259898, 153528, 124905, 146272, 326377, 60755, 231272, 310628, 282467, 96399,
    257319, 198934, 39896, 60992, 342568, 269178, 282525, 280754, 134437, 225513, 330725, 306856,
    324603, 150746, 144203, 141314, 307316, 150812, 73162, 130799, 214343, 19595, 179851, 308303,
    128973, 53791, 46944, 187562, 252134, 96939, 88073, 290055, 125666, 290389, 290076, 52359,
    205148, 281564, 150977, 205196, 342585, 287159, 20100, 213255, 62057, 129009, 73934, 130855,
    205375, 241923, 199391, 299096, 126247, 231948, 342597, 282739, 99877, 188149, 142066, 342621,
    327472, 97640, 326968, 262904, 260405, 313541, 342169, 310844, 229516, 232323, 264824, 241552,
    342065, 246360, 199534, 182844, 288631, 188315, 21095, 324297, 47440, 74451, 328513, 316012,
    126304, 288751, 126336, 47518, 21228, 265711, 246467, 342639, 324617, 118770, 175167, 299168,
    332264, 137111, 275623, 342649, 117483, 342665, 108857, 21500, 342680, 117518, 332303, 307214,
    318568, 329713, 27249, 52451, 219192, 205560, 102137, 201509, 276097, 325290, 252518, 200013,
    88250, 319907, 229857, 342691, 310485, 175251, 256034, 33449, 103725, 113673, 195122, 281636,
    40222, 311018, 342715, 337484, 129314, 151889, 98309, 98323, 22172, 102509, 219384]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [88363, 221763, 230811, 219402, 75400, 214789, 75454, 29845, 37266, 50714, 34169, 22573, 40898,
    63197, 249169, 137140, 163212, 99561, 54884, 35502, 30037, 9318, 99538, 9531, 98453, 83117,
    37248, 54983, 48272, 104107, 40882, 75641, 83312, 340, 63333, 49587, 184803, 242839, 31213,
    50745, 38293, 100930, 85833, 256884, 170027, 9855, 642, 88414, 34504, 29984, 83160, 158986,
    317400, 276157, 35295, 100698, 85887, 226005, 63677, 83589, 33688, 303367, 119732, 89347,
    181382, 83401, 219602, 31662, 100762, 80306, 82319, 1024, 22906, 76124, 91698, 83386, 700,
    86923, 41061, 64006, 1394, 55946, 28036, 247071, 279018, 316176, 134927, 80399, 135069, 83333,
    144856, 54015, 120468, 207011, 995, 55972, 76332, 104375, 75836, 160509, 235679, 87091, 76133,
    76262, 170512, 23991, 11279, 235777, 234867, 185207, 30135, 37612, 221784, 35611, 75898,
    183531, 55831, 56182, 155472, 76853, 202464, 76701, 131892, 242015, 28876, 28908, 90024,
    247454, 54448, 42360, 143306, 202516, 51994, 290945, 31291, 103988, 10836, 215160, 64202,
    76254, 88680, 88949, 2182, 11456, 98780, 321804, 65140, 92648, 215293, 89755, 89996, 134168,
    308654, 171168, 144242, 51466, 11224, 185288, 87206, 173832, 262673, 241631, 84165, 231468,
    112523, 185609, 207418, 112418, 102987, 114433, 250955, 197984, 76742, 253020, 164061, 242340,
    103597, 112680, 43819, 287318, 115315, 216066, 4053, 290700, 166445, 128590, 278595, 308883,
    25776, 215589, 165799, 25802, 311092, 29315, 242053, 122655, 106690, 236702, 55638, 38759,
    91847, 1613, 170307, 104785, 37358, 77268, 166024, 161094, 39185, 185217, 211801, 128044,
    163124, 220043, 54430, 101038, 65484, 224341, 35788, 131510, 317092, 11923, 341803, 166279,
    132335, 284183, 36229, 247209, 222396, 291000, 263366, 190262, 293900, 200226, 77565, 222557,
    153333, 94182, 215784, 134241, 93770, 87503, 14632, 67731, 226607, 67799, 232741, 258787,
    221794, 135262, 93852, 88742, 203429, 307491, 223619, 303773, 171447, 289211, 67005, 213816,
    144552, 186281, 32479, 39622, 66294, 207301, 170891, 38137, 84345, 143406, 134672, 78703,
    285220, 294032, 342724, 154525, 334753, 309419, 198419, 342738, 249653, 148813, 171841,
    273141, 183968, 110568, 257467, 116601, 198663, 16742, 275973, 341731, 263948, 329449, 132624,
    94962, 247886, 186817, 95085, 284241, 143472, 212415, 336971, 182330, 103187, 294222, 337530,
    337035, 267087, 300955, 6259, 334825, 6517, 302732, 26374, 193453, 6918, 337551, 318806,
    130654, 157759, 273645, 261089, 140481, 280561, 270704, 72033, 275485, 172111, 157842, 168109,
    337594, 272693, 174533, 307991, 335739, 288115, 97472, 292696, 315949, 33299, 246211, 180412,
    33339, 230971, 196023, 336610, 97728, 237047, 293189, 133400, 307168, 130917, 117494, 27229,
    180880, 142503, 250739, 200725, 199897, 304871, 337643, 229796, 21808, 181165, 319894]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [82039, 246928, 82089, 75607, 102346, 301652, 134053, 41355, 27688, 104146, 321811, 104180,
    252296, 127245, 29889, 63401, 271080, 237891, 40795, 27522, 83531, 9493, 41089, 1208, 249221,
    127998, 146793, 52564, 219550, 35686, 119863, 101095, 24290, 63788, 41189, 170511, 10231,
    10684, 64091, 35728, 111885, 160585, 51693, 130281, 64703, 51323, 104419, 84065, 215088,
    56037, 38933, 31601, 35596, 177191, 336806, 238210, 100994, 232960, 248778, 87401, 336791,
    77016, 12642, 105629, 66325, 48256, 100808, 109699, 76614, 30205, 82382, 10894, 294834,
    175430, 41182, 1694, 132214, 41455, 121930, 104680, 122878, 100027, 11321, 260817, 12425,
    101232, 263359, 66042, 35974, 251763, 284205, 66640, 135144, 226841, 337508, 115059, 247563,
    203143, 185695, 226904, 248924, 58270, 106104, 147960, 300646, 242382, 114546, 295092, 153363,
    129535, 222601, 198325, 30521, 82456, 173609, 253361, 248793, 320267, 341808, 70938, 17385,
    123450, 337009, 271559, 59538, 266489, 88618, 233608, 299867, 337566, 183096, 220862, 337609,
    286817, 316660, 143842, 282455, 218821, 218840, 264890, 319829, 260596, 47713, 169578, 206169,
    338561, 30870]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [88375, 40781, 82039, 22286, 126983, 9183, 242672, 219443, 82089, 102346, 195, 206991, 158859,
    232011, 252296, 214691, 27688, 203531, 206939, 48194, 27522, 127176, 75607, 119863, 28347,
    40973, 219550, 119534, 29903, 24290, 76359, 215088, 10684, 91745, 266413, 83531, 75767, 91518,
    159010, 63788, 41189, 52564, 237891, 56742, 121930, 232960, 336791, 185348, 222601, 105629,
    171631, 238244, 253361, 83297, 11055, 100808, 160917, 57635, 109699, 170360, 30205, 117885,
    63825, 91782, 23925, 31601, 243042, 1694, 127715, 236205, 41455, 133657, 166123, 104680,
    100027, 11321, 251763, 105958, 248924, 58270, 51966, 147960, 313042, 114546, 90240, 144728,
    13751, 92422, 12791, 30521, 82456, 316398, 138988, 159693, 113146, 267904, 337826, 337009,
    266489, 88618, 45730, 329168, 337609, 286817, 26579, 191132, 21507, 196564, 319829, 260596,
    47713, 47765, 169578, 308559, 30870]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [88377, 40781, 90910, 54813, 9183, 54799, 214691, 102346, 206991, 203531, 232011, 195, 219443,
    83080, 104146, 28347, 134863, 63562, 206939, 27522, 91518, 40973, 127176, 119534, 119863,
    29889, 75767, 261787, 159010, 76359, 11060, 34521, 35686, 313369, 10416, 55904, 249221, 63788,
    41189, 56037, 30062, 219550, 177191, 311024, 336806, 56742, 232960, 67925, 105629, 171631,
    80243, 63389, 1021, 160917, 57635, 1143, 23925, 145522, 1694, 127715, 41455, 121930, 133657,
    166123, 104680, 250803, 35974, 251763, 52582, 90240, 191975, 216203, 38067, 67094, 66257,
    237993, 92422, 211694, 78651, 316398, 86460, 207644, 113146, 204156, 198599, 311137, 336859,
    238749, 266489, 135476, 306570, 329168, 152414, 26579, 136009, 260596, 47765, 308559, 229839]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [88377, 54813, 30947, 63164, 102346, 22535, 48168, 214691, 301652, 119972, 206939, 127245,
    104146, 63401, 104180, 27688, 131707, 63562, 195249, 29889, 127176, 237891, 83531, 9418,
    159010, 1210, 249221, 215088, 294834, 64091, 243098, 302521, 35686, 41182, 35728, 91518,
    51693, 10416, 55904, 63788, 127998, 31601, 177191, 313369, 11310, 185348, 12425, 173906,
    290988, 171631, 66325, 160585, 1021, 100808, 160917, 57635, 64703, 51323, 104419, 109699,
    76359, 30201, 10079, 146793, 175430, 1694, 238006, 102784, 197290, 336806, 132214, 257582,
    121930, 267355, 340990, 100027, 81321, 260817, 101234, 66042, 251763, 135144, 81406, 3574,
    247563, 52582, 93085, 58270, 147960, 300646, 295092, 216203, 82456, 316398, 320267, 86460,
    337826, 16720, 238749, 208343, 271559, 88618, 135476, 299867, 140567, 265926, 220862, 329168,
    337609, 286817, 26579, 213970, 218821, 339579, 208794, 199515, 264890, 169578, 286657, 299288,
    113577, 229839, 30870, 341864]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [221763, 90910, 230809, 88375, 40781, 75400, 54799, 37194, 37838, 214789, 75454, 37266, 126983,
    22286, 54813, 29845, 9183, 48194, 22573, 158859, 102346, 83117, 83080, 54884, 9531, 203531,
    195, 232011, 214691, 40898, 119863, 40882, 155138, 100698, 219443, 85436, 27522, 35502,
    137148, 91518, 48272, 99561, 206989, 38278, 38293, 37248, 75928, 127176, 75641, 85833, 40973,
    99538, 134863, 9854, 134079, 50745, 242837, 151942, 100930, 35295, 170187, 119734, 63389,
    158986, 1394, 279044, 75767, 80243, 49587, 28347, 226005, 1005, 57635, 83333, 144856, 1618,
    219602, 63333, 91782, 303367, 181324, 64653, 37973, 29984, 83297, 1021, 50931, 127681, 236702,
    91745, 700, 207011, 219550, 119534, 64006, 76332, 75898, 75836, 134153, 41189, 76359, 127463,
    76133, 83386, 34521, 206311, 38552, 64614, 127715, 160917, 55972, 103988, 221784, 30205,
    76262, 23925, 52564, 86923, 37358, 89996, 192089, 166123, 197854, 57061, 171284, 35974,
    128240, 177314, 78651, 171631, 317307, 134927, 1143, 159010, 183531, 215160, 30062, 145522,
    23138, 80576, 287342, 313369, 23991, 288948, 220016, 232960, 128044, 25232, 215472, 76952,
    51226, 3512, 159107, 53370, 336660, 252340, 42360, 173832, 222396, 122896, 250953, 177299,
    98921, 51502, 37643, 94182, 243592, 135262, 123002, 223619, 115315, 38067, 83964, 39622,
    25802, 249127, 211694, 29315, 242053, 248792, 76254, 56182, 54015, 104813, 118927, 89755,
    242015, 185236, 56742, 232772, 65841, 92148, 249338, 221820, 51448, 267524, 231739, 56425,
    65484, 104680, 54448, 38670, 11279, 131510, 184204, 11923, 341803, 104904, 84165, 159224,
    114433, 43318, 88510, 207160, 153333, 235802, 43817, 51994, 67731, 114546, 232741, 221794,
    90240, 203429, 67925, 29160, 181806, 209354, 191975, 144728, 287288, 216203, 290700, 238136,
    4087, 66990, 4116, 213816, 66257, 128590, 232947, 201473, 92422, 165799, 341872, 316398,
    192059, 106690, 138988, 342755, 69331, 198396, 111230, 113146, 204156, 16349, 110568, 198599,
    223892, 116575, 267904, 198663, 332000, 291722, 337530, 337035, 267087, 300953, 327215,
    307853, 157410, 266489, 6517, 26382, 193453, 306570, 172001, 217381, 337551, 168038, 337594,
    225458, 329168, 195821, 26579, 33034, 212873, 234055, 310148, 280696, 310172, 60699, 249923,
    342772, 218226, 264609, 252179, 287030, 324561, 97472, 199395, 191132, 194756, 278337, 246498,
    342785, 250222, 133400, 21507, 129189, 136009, 319829, 180868, 27229, 21572, 142503, 260596,
    199883, 308559, 21808, 342810, 169729]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [219402, 82039, 163212, 160, 9380, 126994, 184803, 146646, 340, 31427, 22906, 181357, 29903,
    242672, 256884, 83531, 129872, 75711, 55831, 63825, 88414, 55729, 89347, 181382, 83589, 31662,
    266413, 642, 80369, 252296, 24290, 35611, 247071, 170360, 127581, 10735, 10954, 28876, 336791,
    121189, 138388, 238244, 132539, 100808, 55946, 56151, 117885, 23549, 39185, 185217, 207197,
    163124, 144242, 285154, 247454, 100027, 251763, 102987, 135194, 222557, 58270, 58830, 313042,
    128548, 186281, 311092, 30521, 134672, 159693, 294032, 295230, 333802, 342738, 302245, 275973,
    334825, 273645, 261089, 236401, 191312, 174533, 337913, 217633, 335739, 288115, 286817,
    126523, 196564, 30870]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [35269, 9119, 63110, 63121, 219402, 82039, 30936, 163212, 30995, 48176, 126994, 9380, 119894,
    160455, 30962, 225687, 100237, 184803, 242672, 129872, 146646, 34239, 22381, 31427, 275229,
    24290, 81045, 55831, 86354, 29903, 34885, 275242, 155470, 63809, 10954, 114135, 295077,
    303845, 256884, 35611, 170360, 63825, 170381, 181365, 134085, 127581, 10735, 31662, 267366,
    144243, 322019, 251759, 176426, 138388, 102987, 135194, 128548, 220310, 134672, 159693,
    333802, 302245, 256478, 5492, 275973, 81694, 266870, 236401, 337913, 217633, 335739, 288115,
    286817, 126523]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [88363, 63110, 22294, 63121, 30936, 40796, 22337, 30995, 27425, 224035, 230827, 119894, 9318,
    225687, 242672, 242688, 86298, 35351, 63562, 24290, 23354, 89347, 22381, 279721, 249221,
    63809, 295077, 25341, 34885, 261787, 111833, 88414, 2137, 155270, 109718, 56678, 81045,
    117885, 63825, 11060, 33688, 134085, 76884, 311024, 152738, 271110, 236287, 236006, 58830,
    313042, 3714, 58402, 53172, 13595, 297660, 34023, 159695, 302245, 256478, 5492, 270663,
    266870, 220790, 217633, 214575]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [88363, 219402, 163212, 30995, 242688, 184803, 35351, 256884, 86298, 146646, 63562, 22381,
    104146, 88414, 23354, 22906, 181382, 114135, 9318, 279721, 2137, 247071, 11060, 35686, 76853,
    311024, 207197, 311092, 261787, 55904, 55946, 249221, 35611, 54591, 181365, 65140, 152738,
    271110, 39185, 28908, 275806, 134168, 131187, 250803, 138388, 76742, 128384, 13595, 237993,
    186281, 132539, 159695, 333802, 342831, 275973, 257479, 334825, 288076, 313768, 174533,
    337913, 335739, 288115]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88363, 221763, 88377, 40781, 90910, 230809, 54799, 37838, 75454, 22381, 37266, 22337, 48194,
    54813, 63164, 214691, 83119, 40796, 9318, 203531, 195, 98428, 232011, 119863, 30995, 99538,
    91518, 27522, 214898, 100698, 35351, 37248, 89240, 127176, 242688, 129430, 75928, 151916,
    55051, 236766, 279721, 40898, 49587, 28347, 242839, 134849, 63562, 170187, 88414, 111868,
    33688, 129417, 9576, 219602, 230679, 83370, 89347, 119534, 35281, 86298, 2137, 31304, 30062,
    64536, 225711, 80243, 267316, 261787, 127260, 57635, 185207, 225905, 34521, 35686, 86054,
    63389, 38751, 63809, 127463, 10918, 159010, 76332, 28400, 134153, 76359, 56678, 30205, 76133,
    64002, 50931, 136975, 104970, 236702, 109718, 75898, 64202, 170367, 83613, 76884, 311024,
    102596, 332935, 36158, 127715, 215637, 313369, 257582, 171113, 57061, 38805, 28277, 203338,
    105473, 24828, 171631, 83297, 1005, 1021, 160917, 80486, 77184, 51134, 28428, 81045, 63990,
    85890, 56037, 54591, 100250, 207011, 261617, 287328, 251124, 242015, 271110, 192089, 13018,
    220016, 128044, 127747, 121282, 176471, 131908, 122852, 131187, 317092, 101209, 11951, 101234,
    325566, 159518, 123002, 13595, 129656, 12705, 216203, 66990, 166416, 13708, 25776, 165799,
    115396, 78651, 42897, 84337, 101380, 25824, 106690, 1143, 221481, 23925, 145522, 181365,
    11060, 232645, 185883, 152738, 89755, 295077, 12215, 134168, 87030, 236287, 232772, 336660,
    57868, 104680, 252340, 11279, 122869, 131510, 250803, 11923, 173832, 236244, 206443, 222392,
    122896, 114433, 99747, 147841, 231481, 147582, 293900, 177299, 103597, 207160, 51502, 52582,
    37643, 3647, 186039, 128313, 3651, 243592, 43819, 113869, 154182, 232741, 262697, 220206,
    36384, 53172, 14702, 110228, 191975, 219843, 153819, 88568, 290700, 38067, 106431, 213816,
    129538, 297660, 66257, 237993, 201473, 13777, 207301, 165045, 316398, 35013, 146051, 248792,
    285228, 190168, 192378, 154413, 207646, 294898, 69331, 156957, 111230, 342839, 113146, 116132,
    16349, 221930, 110568, 5492, 5538, 291304, 222837, 186540, 257479, 342862, 267087, 327408,
    244862, 266489, 204506, 266870, 306570, 283452, 337592, 332134, 193850, 329168, 239197,
    217633, 220904, 342864, 26579, 145427, 79354, 341855, 62145, 199331, 73970, 133246, 141968,
    246211, 214575, 194756, 21202, 278337, 21295, 342785, 129189, 136009, 219118, 21572, 151696,
    133423, 250739, 265051, 308559, 52479, 286735, 265154, 265177, 333300, 169729]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22286, 75400, 158859, 126983, 102346, 27930, 104146, 184803, 35502, 219443, 99561, 146646,
    225687, 226005, 158986, 9854, 22906, 119734, 83386, 48272, 137243, 249221, 76124, 296416,
    181382, 243098, 37651, 127187, 55972, 114135, 100930, 134927, 103988, 127681, 215160, 144856,
    91745, 303367, 86923, 206333, 92065, 37358, 23991, 120911, 275281, 35974, 153333, 267620,
    25802, 242053, 122656, 75641, 35605, 83333, 23138, 65140, 118927, 28895, 211801, 166123,
    38670, 171290, 287318, 221794, 307489, 128433, 223711, 115315, 209354, 287288, 83964, 4116,
    186281, 39622, 249127, 341872, 94022, 78661, 342755, 198396, 198599, 198663, 341731, 333995,
    337530, 302677, 135476, 6918, 318806, 265926, 288076, 150176, 328196, 199395, 326955, 246195,
    278324, 108596, 133400, 208951, 40701, 21808, 30859]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22294, 63110, 35275, 22286, 158859, 30936, 63121, 126983, 102346, 137148, 27425, 119894,
    224035, 225687, 31015, 50745, 99561, 219484, 35502, 37651, 63291, 127187, 226005, 9854,
    249221, 92065, 137243, 40973, 55972, 134085, 48272, 158986, 134927, 89316, 127681, 226169,
    155270, 303367, 80636, 37358, 3303, 120911, 144887, 35974, 153333, 267620, 128548, 25802,
    38706, 34263, 127993, 117885, 1618, 91745, 219550, 155831, 118927, 65751, 120912, 166123,
    25341, 56621, 101231, 112169, 237193, 122284, 114556, 90240, 307489, 67925, 287288, 83964,
    115378, 249127, 242053, 342755, 198396, 258237, 198663, 327215, 307853, 6298, 302677, 81830,
    72211, 208951, 21808, 30859]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22294, 214786, 35275, 30936, 102346, 131585, 27425, 119896, 99561, 249192, 130262, 256857,
    9306, 224035, 225687, 11016, 219484, 63291, 158980, 296416, 342884, 137237, 9854, 86885,
    64308, 89316, 37612, 119734, 219529, 249211, 109579, 48272, 76546, 265801, 127681, 155270,
    23045, 249237, 242220, 134085, 92065, 3303, 120911, 98838, 144887, 28302, 237193, 42980,
    34885, 22997, 28144, 117885, 190045, 91745, 243098, 102784, 93626, 252980, 120912, 166123,
    1932, 48677, 25341, 311902, 316757, 35974, 198222, 231502, 231763, 122284, 99791, 90206,
    106245, 112772, 123020, 287288, 115378, 249127, 156453, 320626, 204010, 222693, 198396,
    280009, 328791, 44472, 143491, 6298, 135478, 316923, 132872, 72211, 126292, 30829, 305188,
    40701]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22294, 35275, 30947, 131585, 27425, 249192, 99561, 22535, 119896, 224035, 31015, 104146, 9306,
    257565, 225687, 11016, 219484, 63291, 127187, 158980, 197660, 86885, 296416, 22906, 249221,
    55890, 109579, 89316, 37612, 35836, 119734, 249211, 243098, 86668, 114135, 22997, 76546,
    265801, 28036, 35605, 242220, 63830, 226120, 316190, 98780, 98804, 92065, 144887, 120794,
    28302, 237193, 222490, 175472, 94022, 242053, 10416, 23045, 144856, 117885, 190045, 321804,
    37358, 102784, 78003, 252980, 195326, 171290, 101231, 316757, 39436, 106245, 112772, 123020,
    67094, 341872, 122656, 78661, 156453, 42980, 320626, 204010, 328371, 328791, 182166, 208343,
    140175, 307853, 274630, 135478, 6918, 316923, 265926, 132872, 126292, 180788, 208951, 40701,
    341864]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [88363, 88377, 219402, 75400, 75454, 37266, 22337, 22381, 30947, 54813, 34169, 63164, 50714,
    9318, 29914, 214691, 99538, 127078, 131572, 99561, 98428, 117784, 22535, 33841, 89240, 104146,
    91518, 63333, 49587, 184803, 75928, 31213, 40305, 127176, 214953, 246964, 242688, 154024,
    98474, 100930, 144856, 33688, 232133, 226005, 134849, 9855, 88414, 76124, 98453, 176289,
    100762, 230679, 235665, 190045, 191294, 30073, 700, 89092, 114135, 63562, 249221, 225711,
    88435, 80243, 170027, 127463, 89347, 267316, 10416, 28036, 22906, 83341, 63990, 243098,
    261787, 35281, 127260, 1021, 103988, 120548, 11060, 35686, 63389, 83297, 57635, 104375,
    181382, 104743, 159010, 160509, 64202, 30201, 88680, 35728, 36158, 28895, 275281, 136237,
    11279, 317092, 101213, 185348, 293965, 236244, 222017, 64703, 135069, 215160, 41248, 54591,
    170512, 213718, 177191, 171027, 321804, 37358, 102784, 65140, 257582, 211801, 163124, 65484,
    166239, 121450, 250803, 51892, 58355, 2847, 216201, 183677, 171631, 106690, 132160, 284639,
    93459, 80399, 160917, 1694, 98780, 112258, 131892, 242015, 25139, 313369, 171113, 134168,
    65338, 92111, 90024, 133657, 57868, 136690, 171290, 173832, 262673, 226413, 153333, 94182,
    195449, 243592, 102464, 195481, 13595, 68699, 12705, 278595, 173906, 25776, 13792, 42897,
    24828, 341872, 106604, 94022, 242053, 122655, 143406, 122656, 78661, 67340, 118414, 85511,
    138321, 128598, 41991, 332853, 122840, 166662, 100087, 283042, 78795, 4312, 84038, 76359,
    10079, 102835, 35917, 166024, 121930, 146960, 121324, 221976, 131510, 143306, 121256, 15258,
    206443, 147841, 93054, 253016, 105217, 115128, 105262, 242340, 122188, 89016, 192288, 43319,
    103597, 197009, 207160, 256313, 52582, 134241, 122215, 93770, 101307, 226607, 223694, 54113,
    221794, 48736, 226449, 262697, 33773, 123002, 122355, 41864, 181806, 191975, 4032, 173583,
    219843, 290700, 111326, 67094, 66257, 128590, 237993, 211386, 77622, 186281, 39622, 66294,
    89031, 170891, 84345, 316398, 132539, 115478, 200998, 190183, 305269, 173660, 43746, 136657,
    131877, 332955, 69293, 154525, 115861, 334753, 87696, 214456, 333802, 342831, 204055, 139494,
    342054, 223852, 116134, 328371, 204156, 116353, 209501, 148813, 53583, 16349, 167334, 116601,
    70334, 337826, 16720, 182166, 189322, 291388, 342903, 225279, 193177, 342915, 341165, 329409,
    103093, 208343, 6258, 266489, 17566, 6918, 341943, 303141, 149913, 273645, 140481, 333268,
    265926, 337592, 272693, 225455, 132872, 244984, 283472, 329168, 340165, 26579, 270048, 158067,
    158092, 341340, 168392, 160254, 7532, 212793, 213970, 342930, 328196, 133246, 33299, 126201,
    188054, 246211, 307035, 103887, 20573, 196023, 286552, 97651, 272125, 330248, 142123, 108243,
    208794, 237047, 199515, 20936, 102079, 180779, 133400, 307170, 342949, 133423, 250739, 332311,
    229796, 308559, 40701, 21808, 52479, 319894, 205990, 316351, 341864, 341469, 144109, 342970,
    169867, 335159, 202145, 129275, 126835, 256077, 109410]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [221763, 230811, 30037, 63218, 163212, 89203, 54884, 40898, 249169, 37248, 100698, 63197,
    131333, 50745, 29889, 83312, 242839, 119972, 75641, 131707, 83117, 40882, 340, 158986, 256884,
    279012, 104107, 9418, 276157, 29984, 54983, 642, 82319, 1024, 146793, 83160, 203607, 83589,
    219602, 303367, 316176, 41182, 317400, 80306, 185207, 1210, 28428, 247071, 83386, 243042,
    202464, 43265, 48168, 1005, 31291, 80486, 28063, 221784, 266030, 76262, 175430, 131786,
    207011, 185840, 89654, 89996, 308654, 87206, 121115, 38859, 252996, 267620, 78446, 215589,
    311092, 290988, 234867, 51323, 104419, 104482, 91847, 170367, 54015, 41423, 104785, 238006,
    197290, 92673, 89755, 3351, 28876, 23771, 171140, 128048, 176487, 56537, 197451, 66042,
    247209, 211327, 164071, 263366, 164061, 222557, 93085, 215784, 161686, 112680, 67731, 287318,
    67818, 115315, 313062, 48829, 290945, 3013, 219888, 166445, 144552, 198042, 115396, 114824,
    320267, 86460, 321851, 190455, 257467, 198663, 341731, 337530, 6274, 305376, 318806, 261089,
    254454, 140567, 157842, 332134, 140658, 335739, 288115, 150176, 341854, 274856, 117093,
    326955, 33339, 230971, 218821, 339579, 336610, 108264, 118751, 342984, 328969, 142232, 293189,
    142503, 196943, 199897, 234744, 286657, 299288, 181165]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [221763, 40781, 90910, 230811, 40796, 27930, 102346, 163212, 54799, 232011, 40898, 100698,
    37248, 242839, 83117, 50745, 214898, 54884, 119863, 195, 35502, 236766, 1024, 35351, 158986,
    111868, 219443, 40882, 203531, 230626, 249169, 27522, 2137, 31304, 119734, 30062, 83370,
    119534, 29889, 75641, 83160, 83312, 279721, 219602, 86054, 104107, 55972, 28400, 75898,
    247071, 83386, 303367, 202464, 1005, 31291, 185207, 104970, 221784, 35611, 28428, 145522,
    225905, 34521, 127715, 271110, 13018, 308654, 128044, 166123, 11951, 101234, 211694, 78651,
    64006, 1143, 76332, 55638, 134153, 170367, 76133, 54015, 207011, 41423, 185840, 89755, 28908,
    12215, 171140, 220016, 128048, 104680, 252340, 122869, 11923, 263366, 164061, 293900, 43819,
    67731, 287318, 67799, 307491, 267620, 223619, 105473, 115315, 209354, 88568, 38067, 290945,
    238136, 213816, 198042, 215589, 115396, 25802, 285220, 207646, 161017, 110568, 291304, 198663,
    16742, 275973, 238749, 44536, 341731, 342862, 333995, 337530, 267087, 6274, 135476, 172001,
    318806, 332134, 313770, 239197, 335739, 288115, 150176, 62145, 326955, 246195, 129189, 136009,
    142503, 200712]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [221763, 40781, 90910, 27442, 40796, 249192, 257565, 54799, 232011, 63213, 63218, 100698,
    214898, 35351, 131585, 37248, 30995, 119972, 242839, 55051, 111868, 40882, 234820, 83119, 195,
    22997, 256884, 83370, 86668, 203531, 211009, 2137, 296416, 48168, 76133, 76262, 225905,
    226120, 98804, 86298, 31304, 35605, 145522, 76454, 219602, 86054, 155327, 78003, 1005, 76546,
    28063, 104970, 55738, 28400, 75898, 63830, 250439, 175430, 34521, 23301, 316190, 76901,
    252832, 121504, 201641, 101234, 65608, 295127, 78446, 198042, 78651, 64002, 80486, 185207,
    89316, 236702, 109718, 28428, 134153, 56678, 85890, 261617, 197290, 102596, 89755, 3351,
    271110, 12215, 13018, 220016, 252980, 261294, 38805, 122852, 122869, 197451, 11923, 11951,
    316757, 102673, 177299, 247563, 3647, 163601, 3651, 105473, 54169, 119256, 129656, 153819,
    123020, 88568, 66990, 3013, 66255, 258578, 211694, 285220, 207646, 111230, 257467, 311146,
    267087, 326696, 337577, 316923, 239197, 217633, 293189, 129189, 136009, 74826, 181165, 188468]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [40781, 27442, 63218, 30043, 257565, 163212, 131333, 89203, 80337, 85359, 249192, 127039, 54799,
    100776, 214898, 50745, 29889, 83312, 242839, 9888, 1024, 167, 119696, 111868, 86668, 54884,
    40882, 9418, 234820, 249169, 340, 211009, 276157, 232534, 55738, 247057, 64053, 131707, 35351,
    55206, 279012, 184881, 224049, 155327, 54983, 235955, 34778, 76546, 23824, 28400, 35605,
    56678, 131786, 34521, 226120, 316190, 48168, 195, 256884, 80306, 77184, 1210, 111582, 38602,
    76262, 76454, 40336, 263210, 41182, 185840, 24166, 317400, 89316, 104419, 85890, 82382,
    250439, 296416, 109897, 81099, 92673, 100994, 3351, 128044, 87208, 122869, 121115, 201641,
    38859, 51936, 68101, 78446, 238136, 198042, 100060, 215589, 290988, 201419, 119972, 40970,
    1341, 100808, 160483, 80486, 28063, 51134, 170292, 23045, 221481, 175430, 41423, 238006,
    197290, 238220, 39185, 12215, 2402, 2424, 308654, 122852, 121504, 11923, 223645, 37376,
    247209, 164061, 247563, 3647, 186053, 58812, 112718, 67818, 39515, 48829, 123020, 3013,
    219888, 66255, 166445, 266977, 93987, 115396, 201570, 77776, 213763, 102547, 82467, 321851,
    267785, 190455, 257467, 333853, 275769, 311146, 140567, 316923, 140658, 343007, 288115,
    315647, 18150, 306036, 342159, 124372, 343012, 204762, 343033, 117093, 316301, 107989, 260607,
    74830, 142688, 293026, 181165, 293049, 301997, 278478, 219344]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [80201, 88377, 75454, 214786, 75501, 27907, 30947, 155138, 63164, 235473, 151916, 249192, 9306,
    127039, 224841, 272, 38278, 40324, 28096, 63213, 98428, 131572, 195, 235660, 100776, 28019,
    31117, 35351, 63333, 89240, 53944, 80243, 9398, 22997, 214898, 117784, 33841, 50979, 129430,
    9585, 278686, 111868, 134849, 261787, 35281, 86298, 127260, 9888, 40305, 231709, 63709,
    232534, 246964, 52773, 242688, 127176, 9617, 196772, 55151, 275242, 170175, 170122, 50844,
    41024, 242861, 37571, 257830, 56678, 88917, 114163, 188604, 137199, 77184, 260724, 27844,
    37888, 85890, 1381, 89415, 170367, 63830, 155177, 224974, 76546, 64703, 51134, 219708, 35836,
    83405, 243098, 86668, 127481, 265282, 109718, 35605, 37957, 131786, 170220, 164529, 80486,
    55904, 104931, 222017, 101420, 296416, 34521, 261711, 55539, 104340, 104354, 91058, 117813,
    76478, 30065, 197636, 303380, 279046, 35686, 55587, 89316, 38737, 250439, 55465, 89092,
    184881, 206090, 35701, 41309, 86023, 82250, 35340, 50307, 55920, 23045, 134153, 83552, 249211,
    226120, 23161, 232141, 91864, 83613, 38602, 23301, 40336, 31494, 219588, 24265, 28400, 23248,
    1341, 104399, 120419, 230883, 84061, 112258, 242231, 104631, 78003, 80850, 65733, 51448,
    122869, 207150, 278833, 101209, 213718, 80818, 81099, 98780, 238287, 42076, 215293, 206216,
    100586, 262222, 23780, 322985, 41674, 11717, 230046, 50377, 92802, 30249, 240278, 336796,
    252832, 201461, 316377, 147761, 121209, 111171, 11379, 51892, 102660, 197464, 83638, 37358,
    102784, 102596, 237290, 147446, 236837, 215637, 173735, 288937, 145386, 183269, 145542, 83662,
    83491, 2549, 82441, 220062, 302546, 266066, 258727, 191666, 220071, 161645, 293854, 134979,
    87422, 65484, 275281, 122852, 65494, 43208, 101612, 191643, 185348, 112205, 200862, 278017,
    104710, 258628, 35975, 183633, 132293, 89016, 247563, 32336, 197009, 36305, 145898, 110057,
    51936, 43447, 43463, 202661, 226421, 15398, 93866, 123002, 252938, 165640, 211868, 4649,
    129656, 253258, 216201, 77622, 270306, 253135, 166503, 42980, 222070, 91146, 24166, 164081,
    162398, 56285, 2402, 3382, 2453, 3418, 155548, 2513, 197917, 247384, 13054, 155762, 87197,
    41699, 24467, 11917, 11923, 38680, 185365, 238076, 102960, 258759, 241311, 112595, 13312,
    226867, 15297, 226413, 122188, 103597, 103608, 232704, 237193, 3622, 106088, 13413, 195453,
    243584, 190289, 58812, 248991, 3714, 58355, 154182, 3775, 2874, 122345, 161705, 32405, 253404,
    220184, 262558, 262697, 105473, 223711, 205695, 132457, 306208, 121720, 148104, 2946, 230111,
    48615, 153819, 222490, 154375, 4087, 42746, 129538, 66255, 68144, 232186, 226647, 156351,
    211386, 230006, 145041, 203710, 25784, 207301, 29294, 186079, 175472, 84337, 238243, 122656,
    156453, 41960, 122736, 226956, 215940, 201396, 92451, 81011, 156497, 118414, 235717, 39697,
    161845, 294741, 251173, 136665, 115615, 52153, 186122, 293217, 219904, 209383, 82480, 152738,
    146960, 49923, 33715, 39292, 293965, 37376, 226804, 252879, 279305, 337514, 319151, 222392,
    134004, 147536, 302600, 198203, 105262, 137845, 106051, 112630, 300128, 163526, 105288,
    256313, 138168, 113869, 36058, 48736, 13531, 256337, 66959, 195481, 225143, 13595, 303790,
    322995, 66147, 219843, 88568, 138952, 211993, 3013, 110257, 145724, 144575, 278605, 258578,
    93987, 39093, 226688, 278859, 93366, 13948, 200969, 123283, 200980, 68336, 118957, 128598,
    39720, 185812, 190183, 24969, 237339, 14099, 93459, 324675, 215623, 12215, 224871]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [25427, 306170, 185616, 206443, 76996, 93693, 306192, 207424, 101268, 238122, 3852, 195361,
    4192, 101345, 213763, 343044, 156723, 154506, 237346, 205717, 159778, 258958, 321851, 159836,
    306257, 69274, 318586, 184737, 334753, 311981, 94427, 333750, 139243, 223808, 222727, 107178,
    300700, 341894, 15938, 204083, 325963, 139494, 113117, 178057, 295284, 302091, 343062, 322103,
    204156, 271394, 343084, 5234, 343095, 278771, 225239, 52220, 343106, 52653, 49797, 307737,
    70065, 44243, 294924, 309779, 323461, 295036, 29432, 148876, 256478, 256963, 263722, 183993,
    310556, 325991, 116544, 253874, 297976, 139724, 113185, 227458, 222854, 300828, 149033,
    252480, 291327, 267957, 336870, 244492, 273324, 149207, 294112, 208191, 220551, 275412,
    309828, 268016, 81698, 227789, 287741, 282914, 320828, 309014, 44549, 50487, 167734, 186687,
    37791, 281526, 342396, 208271, 274789, 103093, 94891, 163829, 257994, 208282, 70771, 17140,
    319227, 95194, 208343, 263030, 95253, 249793, 59630, 123503, 123578, 342476, 132726, 274630,
    343127, 95360, 45178, 193379, 284345, 157458, 283296, 71486, 326696, 312310, 45230, 325378,
    341262, 123749, 343147, 95503, 284907, 217272, 276863, 312731, 59912, 343163, 317061, 336685,
    340049, 262183, 343170, 223471, 210439, 319479, 259542, 290629, 315600, 7131, 298329, 301766,
    300329, 343192, 343207, 157788, 259632, 26464, 341956, 270708, 343227, 296806, 343241, 316923,
    285880, 343259, 72088, 265926, 337592, 343277, 225455, 140656, 225458, 132872, 244984, 317159,
    331621, 239197, 343285, 212733, 288099, 342864, 91309, 72244, 285982, 26579, 341854, 284297,
    339935, 288207, 270062, 303254, 168297, 124380, 150285, 140812, 95845, 343012, 85781, 18332,
    334902, 46226, 343033, 158146, 343311, 251001, 18520, 343318, 343335, 309476, 150413, 96190,
    296719, 292206, 271909, 312446, 343358, 153528, 304474, 271946, 231536, 18833, 343374, 249923,
    343387, 124997, 245589, 18882, 198942, 282017, 179590, 296871, 86212, 343406, 201374, 250406,
    311284, 284952, 194123, 306787, 288258, 312468, 284750, 96638, 172196, 206516, 152569, 254865,
    8320, 299986, 199165, 343423, 228958, 343427, 141252, 278293, 46675, 343443, 141304, 8511,
    292303, 322607, 168929, 280897, 53766, 179827, 205057, 81959, 128973, 73338, 187562, 339988,
    252134, 286994, 305678, 343459, 218271, 264635, 141526, 252169, 296024, 290091, 47093, 150997,
    47138, 47153, 49247, 255132, 153672, 284756, 20087, 331768, 61657, 125959, 343483, 279099,
    26991, 331280, 296069, 136434, 237006, 8951, 281152, 260233, 61957, 224739, 73800, 234381,
    343500, 343514, 144089, 97472, 338964, 334164, 343529, 261196, 205314, 218723, 62145, 73949,
    180250, 73967, 73970, 133246, 343549, 205375, 343560, 326207, 316671, 239750, 188054, 255284,
    108027, 206765, 111761, 246258, 270857, 338456, 20573, 188149, 282313, 143845, 304770, 40060,
    324467, 343576, 272125, 334177, 234528, 229516, 327001, 229532, 342984, 208798, 310396,
    237047, 199515, 343589, 288623, 85822, 250163, 308454, 316012, 267209, 74483, 327857, 246435,
    278351, 281335, 324433, 343609, 327054, 108716, 343631, 113503, 21295, 142398, 299168, 343644,
    126580, 47667, 224168, 135981, 277754, 255595, 250731, 343656, 180879, 224805, 130952, 342184,
    169572, 142589, 299289, 102137, 219206, 337434, 343665, 278570, 27284, 246658, 21797, 252526,
    286677, 327369, 308559, 142631, 40701, 169644, 142688, 313334, 321949, 50618, 286796, 333300,
    181165, 75116, 341469, 293049, 234769, 130985, 40222, 126835, 256077, 299369, 248653, 22016,
    75218, 136088, 278478, 136104, 117739, 339759, 109410, 310751, 343692]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [246850, 30927, 343699, 62989, 256220, 343720, 22189, 169938]
private theorem eq43c900 : m43c450 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [88363, 54799, 40781, 22296, 54813, 22337, 22381, 40796, 49488, 63218, 269, 158888, 215, 27786,
    9318, 214691, 75845, 104146, 111526, 235642, 80543, 49516, 33598, 127265, 22535, 100686, 9455,
    31423, 22749, 91518, 196709, 55198, 88414, 22602, 91575, 100930, 22858, 307419, 98474, 9576,
    31239, 9855, 144445, 54363, 83211, 100926, 154024, 256884, 104923, 316190, 50328, 252462,
    9814, 164192, 76454, 219677, 263184, 88435, 55063, 101077, 64301, 191294, 89347, 119972,
    63562, 36119, 55738, 10079, 11060, 190045, 33688, 55518, 86702, 302229, 98453, 9418, 160483,
    257066, 56036, 88680, 214250, 692, 35917, 235955, 100806, 1548, 76359, 144856, 63845, 127698,
    861, 9834, 160917, 63767, 135069, 10198, 91888, 104410, 225711, 65019, 35736, 65140, 11538,
    40400, 28063, 31304, 111953, 249221, 63923, 56001, 84065, 76426, 83341, 30201, 221481, 23145,
    88949, 336153, 175587, 104648, 84104, 87150, 56295, 56720, 252980, 121282, 207234, 31775,
    11356, 243357, 11402, 173832, 252863, 325566, 177574, 78446, 131229, 186289, 183677, 165866,
    67364, 284639, 272952, 10416, 159010, 143109, 89574, 170397, 1694, 321804, 197290, 104819,
    82390, 102807, 117948, 28850, 102835, 100994, 28895, 134168, 220016, 155728, 121930, 90024,
    127747, 163124, 272908, 340990, 131510, 258609, 52815, 24057, 317092, 104690, 250803, 171290,
    314806, 236244, 163601, 154202, 236329, 33773, 121694, 58503, 67991, 177584, 102263, 224980,
    14737, 68669, 13611, 25737, 135311, 191975, 118320, 123020, 156325, 111326, 122474, 144414,
    143251, 243720, 13792, 66294, 156423, 256949, 24828, 242053, 143406, 25824, 195525, 115478,
    121872, 166662, 100087, 159644, 283059, 24210, 84038, 324888, 104383, 91728, 35903, 290928,
    173712, 313369, 231194, 185518, 336660, 66000, 197451, 203338, 92824, 270295, 112396, 39015,
    32309, 43319, 37691, 186226, 58240, 247575, 15408, 156192, 15435, 112718, 88710, 253037,
    54113, 110160, 215832, 226449, 32447, 220206, 36384, 252944, 326540, 122355, 152196, 243813,
    253066, 122375, 57504, 54169, 253080, 112803, 12713, 4032, 170790, 66971, 290696, 131464,
    67094, 263092, 87631, 266977, 100060, 123172, 215933, 42897, 201570, 270172, 78661, 123244,
    257392, 294891, 77776, 106824, 211449, 3134, 92500, 43746, 82467, 113049, 173313, 3212, 77933,
    69018, 313815, 244147, 275176, 343738, 116134, 327639, 253699, 178134, 90609, 271453, 148813,
    227422, 16349, 116485, 343751, 192922, 257467, 273257, 167418, 342363, 291388, 149158, 70404,
    238675, 193177, 263984, 342915, 113260, 49164, 197315, 116988, 268065, 254037, 71287, 343763,
    267126, 59635, 209608, 266489, 45028, 132752, 319469, 341549, 273583, 257511, 162148, 233682,
    341943, 259493, 132799, 7093, 167926, 299910, 95581, 99300, 272693, 283456, 36742, 157887,
    193850, 329168, 30679, 174539, 337679, 72182, 150202, 146249, 328901, 315647, 187168, 343778,
    187197, 18190, 7532, 26630, 341364, 153925, 60182, 46260, 214575, 62512, 88154, 311379,
    199624, 239952, 126394, 118770, 40140, 137111, 320175, 126619, 250270, 315021, 260607, 321904,
    325290, 313324, 255917, 265154, 142809, 343799, 343808, 299400, 144127, 85263, 151889, 102509,
    98364, 210738, 75367]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [54771, 75391, 22362, 75400, 27442, 49468, 34169, 163212, 219431, 131333, 85359, 34778, 30043,
    131707, 263177, 131585, 129903, 144835, 104560, 250463, 41182, 167, 99561, 22578, 23178,
    54983, 64053, 83297, 27887, 23281, 27754, 40953, 55206, 1021, 89396, 120560, 88934, 243042,
    3351, 77636, 170998, 111582, 76437, 41248, 175430, 103966, 50920, 238006, 154108, 65756,
    266349, 105046, 82656, 98997, 290988, 185392, 136334, 201419, 34035, 207352, 271254, 57635,
    103988, 127436, 22906, 1210, 91054, 127463, 28433, 36158, 235036, 1792, 66505, 166024, 131892,
    34396, 299543, 176487, 137692, 87208, 134955, 28270, 192288, 186053, 181770, 342084, 67189,
    190309, 176679, 77696, 106709, 77807, 332853, 173660, 99802, 99054, 103638, 25044, 341064,
    296693, 196298, 182166, 298006, 107604, 341165, 162083, 160091, 17176, 123674, 228453, 239120,
    72072, 140567, 333268, 322459, 168102, 158067, 204756, 229792, 74826, 62777, 129275]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [52896, 27425, 80351, 34169, 99538, 90910, 49468, 37266, 22578, 127076, 30995, 203531, 37248,
    11016, 143029, 29912, 131585, 64308, 176289, 263177, 242839, 219431, 119896, 104560, 41182,
    22813, 49587, 9802, 133619, 170998, 1506, 225905, 109759, 34788, 57635, 136975, 89396, 76437,
    86840, 235665, 76403, 55486, 11279, 232011, 40953, 75748, 55051, 83297, 1021, 265801, 104970,
    120560, 23824, 54045, 81045, 127463, 109677, 86966, 50920, 36158, 219484, 160472, 1658, 22906,
    30175, 10278, 76133, 112112, 86885, 175430, 103966, 127384, 175563, 92060, 51211, 171063,
    220014, 102611, 166711, 57885, 185318, 105046, 211340, 77636, 67189, 123086, 78651, 185392,
    101380, 106690, 34035, 271252, 185209, 127436, 1411, 91054, 100966, 173190, 30062, 88934,
    41248, 181365, 261617, 156063, 234971, 325872, 215394, 309678, 89755, 92111, 266349, 34396,
    247121, 38831, 28270, 43217, 316757, 66717, 39436, 3647, 181770, 13462, 84228, 49717, 53172,
    112772, 15486, 119256, 4022, 175814, 185391, 13822, 98997, 77696, 106709, 181830, 41991,
    84407, 12902, 50036, 173660, 103638, 204010, 111230, 190434, 337702, 116353, 110568, 167297,
    182166, 100474, 186607, 200472, 160091, 59569, 275469, 319499, 157966, 217633, 220904, 140700,
    300511, 279212, 337394, 180779, 180788, 180899, 133423, 74901, 255993, 343839, 322853, 133531]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38266, 35275, 144239, 22362, 90910, 163378, 49468, 127053, 242683, 27766, 251506, 11016, 37248,
    30995, 172725, 37838, 113752, 130262, 34778, 131585, 119896, 214823, 114061, 164295, 314619,
    41182, 232481, 31407, 143029, 203531, 34788, 48274, 40970, 133619, 136975, 120560, 258520,
    99672, 50920, 33556, 388, 109579, 219484, 54045, 242220, 127463, 55383, 241243, 428, 49587,
    1021, 91658, 81045, 1506, 117885, 23281, 127384, 164487, 65756, 166699, 236110, 288956,
    343844, 78219, 42300, 28302, 65608, 42549, 276405, 131204, 297673, 82656, 185392, 101380,
    186085, 155991, 23824, 10167, 76331, 1439, 41189, 173190, 55656, 23893, 30062, 88934, 207011,
    93626, 34396, 144887, 99998, 1907, 247121, 104656, 38831, 185318, 28270, 57134, 121256,
    102673, 223638, 39436, 39443, 88744, 209328, 53172, 112772, 114655, 52101, 240997, 265778,
    89042, 93308, 275371, 132565, 4256, 181860, 287787, 150053, 220904, 286816, 290261, 174582,
    53868, 279212, 180779, 180788, 180948, 29678, 255964, 255993, 322853, 62777, 323224, 274466,
    248669]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [38266, 54771, 75391, 9100, 22362, 22392, 34169, 242683, 214852, 27442, 251506, 11016, 114061,
    131585, 214823, 172725, 41182, 130262, 34778, 188643, 37838, 131707, 34788, 285119, 31471,
    167, 33556, 81024, 40459, 173190, 235665, 65756, 1020, 226149, 10167, 76331, 131772, 136906,
    56030, 41248, 23281, 166025, 236202, 236110, 288956, 343844, 92124, 1907, 137692, 137486,
    121115, 42300, 265778, 177088, 89042, 30526, 93308, 275371, 122780, 115464, 136334, 67510,
    207352, 271254, 133865, 295618, 168102, 150053, 286816, 327349, 341976, 174582, 158067,
    343867, 286657, 181051, 343878, 255964, 75034, 255993, 62777, 213651, 323224, 21990, 248669]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [88363, 35275, 54799, 40781, 27425, 54813, 22337, 37266, 22381, 49468, 40796, 90910, 27786,
    99538, 37838, 214691, 30995, 143029, 163378, 224035, 235642, 225687, 127265, 22858, 80543,
    203531, 251506, 48272, 37248, 130262, 49587, 164295, 55051, 109579, 91518, 9455, 158980,
    91564, 88414, 11016, 176289, 196709, 170187, 114061, 131585, 91575, 38414, 146674, 219484,
    9761, 214977, 234828, 314619, 9576, 184142, 55198, 64308, 1411, 30062, 225905, 119896, 9814,
    160472, 83211, 133619, 100966, 252462, 232011, 34788, 9802, 63562, 104923, 136975, 28144,
    56037, 1506, 117885, 76133, 112112, 64301, 134203, 50328, 104970, 37612, 30205, 33688, 175563,
    41182, 103387, 104141, 83297, 1021, 265801, 57635, 101077, 55738, 30175, 257066, 127463,
    221481, 76403, 86885, 190045, 155502, 99672, 75748, 89347, 127384, 207011, 50920, 35917,
    185209, 31304, 159010, 127436, 63809, 63845, 219529, 225711, 175587, 11538, 36158, 50338,
    87150, 119089, 118047, 295077, 63389, 54045, 76359, 242220, 11060, 315091, 40472, 65019,
    232645, 82512, 92065, 261617, 325872, 51211, 171063, 185883, 121930, 252980, 127747, 131908,
    247121, 317092, 28302, 173832, 325566, 102673, 65608, 175814, 24828, 84024, 41189, 81045,
    173190, 86840, 88934, 100250, 23499, 55518, 137614, 77260, 51754, 89755, 101488, 313369,
    134168, 220016, 155728, 87030, 166711, 144887, 1907, 272908, 25341, 78219, 38831, 185318,
    28247, 127794, 11356, 316757, 101064, 243357, 236244, 121256, 25587, 101645, 257871, 105277,
    186226, 231763, 53172, 112772, 114655, 132489, 14751, 191975, 123048, 32454, 115378, 52101,
    185391, 13822, 123172, 98997, 156651, 185392, 101380, 25824, 186085, 115478, 181830, 3134,
    84407, 12902, 99796, 50931, 56001, 89574, 861, 159397, 156063, 64867, 104819, 215394, 309678,
    93626, 184176, 102611, 34396, 120654, 163124, 121324, 336660, 48677, 195354, 131510, 28270,
    250803, 128197, 127863, 147841, 66717, 274504, 12638, 39436, 52590, 15375, 2778, 235802,
    15408, 156200, 91103, 84228, 88744, 105469, 177533, 106245, 41838, 58503, 215880, 36384,
    68638, 176984, 253080, 119256, 12705, 4032, 170790, 123020, 290700, 131464, 343895, 144414,
    138307, 297660, 143251, 122616, 186289, 243720, 165799, 165814, 30498, 161723, 156423, 24781,
    42897, 284869, 77696, 132539, 123246, 85510, 67364, 106805, 41991, 284635, 49963, 50036,
    14118, 113049, 128656, 320626, 115840, 238505, 204010, 222693, 156957, 111230, 190434, 69666,
    113146, 192713, 280009, 116132, 327639, 337702, 285619, 343908, 331974, 16349, 343926, 110568,
    5492, 167297, 118617, 100474, 266463, 332000, 186607, 193177, 5837, 200472, 5920, 216980,
    99264, 287787, 289066, 71287, 343763, 267126, 204506, 341549, 343936, 233682, 6845, 167846,
    289602, 167999, 179007, 95581, 99300, 329168, 30679, 337679, 217633, 220904, 140700, 146249,
    328901, 145427, 72328, 300511, 290261, 174582, 7532, 213953, 217752, 153925, 107828, 199300,
    249013, 241923, 199391, 74131, 136518, 214575, 279212, 118770, 126405, 180788, 29678, 176201,
    255993, 313204, 343839, 322853, 281636, 133531, 343808, 299400, 40752, 274464, 219343, 151889,
    343953, 102509, 75367]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [52896, 22296, 80351, 111526, 75845, 100698, 127076, 158888, 22578, 104146, 9318, 269, 49516,
    63291, 29912, 22749, 22535, 242839, 31239, 170998, 104560, 83370, 136891, 236702, 109677,
    88435, 119972, 256884, 1143, 120560, 28428, 302229, 144445, 1005, 91054, 10278, 214250, 692,
    336153, 220014, 11279, 52815, 343980, 42928, 100087, 100930, 28063, 63767, 100926, 144856,
    143109, 316190, 164018, 35728, 197290, 231194, 236219, 266349, 98838, 104680, 105046, 197451,
    104690, 43217, 112396, 101234, 177299, 207160, 163601, 247575, 93162, 181770, 177574, 15486,
    276405, 78446, 156325, 122474, 67094, 263092, 77636, 146051, 78661, 257392, 106709, 14066,
    166662, 103638, 271252, 328371, 253699, 149158, 70404, 342862, 49164, 160091, 59569, 132752,
    228152, 306570, 299910, 275469, 193850, 332480, 150202, 21202, 337394, 260607, 286735, 265177,
    188468, 33484, 343986, 22172]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [230809, 261386, 52896, 22294, 75460, 34190, 100698, 113754, 127131, 63291, 9486, 22749, 75928,
    242839, 1005, 129417, 104560, 83370, 64536, 136891, 170998, 64202, 109677, 237278, 55525,
    342884, 35502, 34885, 51705, 56229, 236702, 75898, 23385, 86968, 134085, 302229, 297192,
    200882, 243068, 28428, 10278, 23925, 165993, 220014, 231194, 128044, 98836, 110151, 272865,
    166416, 13708, 89077, 146051, 42928, 114872, 27757, 63308, 1143, 249237, 91054, 137251,
    223571, 76874, 99983, 313000, 92656, 236219, 266349, 120916, 11279, 104690, 231502, 207160,
    134271, 43817, 99791, 90206, 266947, 121694, 184271, 343980, 276405, 156325, 66990, 77636,
    276427, 24809, 38137, 89866, 190168, 257392, 12893, 14059, 14066, 103638, 271252, 267679,
    198396, 342862, 139981, 143491, 59569, 6298, 272427, 306570, 275469, 39831, 193850, 332480,
    72211, 250699, 293189, 286762]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [0, 75460, 118, 80351, 94, 54845, 127131, 40870, 34190, 100698, 29838, 22535, 100686, 9486,
    63291, 63415, 1005, 31239, 127076, 27766, 318460, 83370, 242839, 91658, 120580, 28428, 55063,
    242683, 86263, 10278, 23925, 113754, 232481, 158927, 119972, 390, 129417, 200882, 23718,
    86968, 134085, 164018, 313000, 64892, 128044, 110151, 114872, 52918, 63308, 101432, 236702,
    243068, 249237, 84065, 23681, 1621, 103458, 28433, 83455, 41416, 154108, 92656, 236219,
    120916, 177299, 231502, 163601, 260839, 121694, 184271, 115309, 276405, 66160, 53199, 122474,
    166416, 263092, 43721, 155991, 14066, 323269, 344013, 4982, 297890, 178322, 319469, 230172,
    193513, 281857, 275469, 72211, 298444, 266521, 245153]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [38266, 22296, 22362, 144239, 75460, 127131, 111526, 49516, 113752, 104146, 100686, 27766,
    214823, 232481, 242683, 200882, 692, 22749, 256884, 31407, 22535, 55063, 390, 51705, 23385,
    214250, 164487, 302229, 55383, 428, 48315, 91658, 101432, 63923, 86702, 88435, 57134, 42300,
    223638, 222479, 297673, 252659, 28063, 120560, 89539, 1439, 84065, 23893, 1621, 223571,
    316190, 236110, 98836, 197451, 104690, 11402, 177299, 163601, 121694, 209330, 177574, 2984,
    276405, 78446, 276427, 93308, 257392, 122786, 211449, 155991, 34423, 103638, 319469, 230172,
    330667, 228416, 39831, 283456, 228556, 286816, 150202, 266521, 263049, 46260, 126619, 260607,
    62777, 323224]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9061]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9061]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [75391, 54771, 50205, 27442, 22337, 49488, 131333, 144823, 167, 151918, 33556, 91365, 28019,
    111526, 215, 63218, 89203, 237, 80543, 170266, 54983, 27754, 129924, 30043, 31083, 37652,
    104107, 103775, 34778, 113823, 111868, 232534, 281735, 237856, 185100, 9632, 137237, 196952,
    188637, 256857, 270196, 226017, 91545, 9888, 55206, 175641, 98474, 55151, 143064, 250439,
    11060, 41182, 50328, 64301, 243042, 76478, 54027, 191294, 30073, 10345, 76170, 131605, 38553,
    144138, 111925, 300121, 86917, 104375, 111559, 188643, 303596, 31471, 309617, 50993, 243087,
    101077, 170292, 221481, 55455, 35379, 197346, 127680, 63923, 76359, 48369, 250463, 76454,
    23824, 56036, 63767, 1268, 91728, 159322, 36119, 104939, 28063, 81024, 111953, 23045, 230887,
    55685, 91846, 63830, 188691, 51648, 260724, 27846, 266927, 55769, 89574, 54591, 112110, 88869,
    31304, 84065, 63845, 136968, 34256, 31342, 1296, 226149, 111582, 136906, 89415, 37957, 88949,
    109897, 249295, 137635, 65140, 82388, 28860, 65756, 173712, 238220, 215633, 90003, 225856,
    166239, 87208, 56548, 131187, 11330, 52815, 24057, 109946, 121115, 104690, 11363, 12454,
    121599, 92855, 186156, 78252, 122036, 189041, 57226, 243532, 271176, 115128, 122188, 13345,
    300128, 13367, 176563, 242363, 147596, 232842, 155963, 235099, 243584, 43463, 216188, 112718,
    82656, 84334, 32530, 156453, 67336, 110299, 195525, 102586, 161268, 119086, 272469, 232686,
    235036, 35917, 314651, 231194, 54408, 127747, 165322, 135087, 207234, 137692, 137486, 102630,
    220048, 196785, 76952, 65884, 302546, 317438, 56353, 222508, 154288, 132249, 147306, 2089,
    202486, 24429, 161645, 102910, 163538, 249103, 54097, 41699, 66000, 215525, 122860, 38648,
    207150, 258609, 78233, 33941, 220124, 85953, 172756, 191635, 127504, 241243, 102660, 197456,
    54520, 162753, 102960, 189038, 252879, 186167, 134004, 147841, 222402, 36256, 226867, 106051,
    36287, 122198, 185695, 52582, 58240, 189125, 43447, 145963, 4552, 78350, 58808, 118247,
    243720, 100060, 82681, 14900, 290978, 13887, 170910, 78661, 41960, 201396, 284549, 303660,
    91146, 52131, 211449, 284639, 102547, 14070, 50036, 53020, 39132, 100001, 24997, 207352,
    105880, 324888, 32139, 173313, 164799, 35736, 118925, 43117, 161245, 66505, 28895, 343844,
    171163, 1990, 249082, 53350, 42145, 120832, 203858, 11672, 48536, 121023, 133719, 265365,
    129588, 34969, 183579, 153181, 200834, 155905, 57868, 173500, 28274, 11402, 35989, 104756,
    177240, 39366, 13216, 247563, 231763, 147926, 243571, 13413, 58279, 118211, 93987, 68246,
    156423, 176679, 253135, 173607, 78680, 294891, 200980, 221646, 94060, 84407, 24166, 99802,
    276461, 43037, 211954, 4333, 159394, 251120, 285171, 133636, 176471, 137456, 87401, 170673,
    170702, 51770, 171246, 121371, 230028, 177088, 115519, 90397, 68402, 119294, 183684, 165931,
    106824, 114975, 251173, 93436, 136665, 57630, 159695, 207564, 203895, 68953, 156723, 251188,
    297773, 237346, 344029, 325925, 238447, 307597, 328721, 320624, 344013, 207673, 94402, 344041,
    285435, 5000, 330915, 339139, 190385, 115959, 267010, 191401, 207783, 339834, 282852, 15825,
    328758, 211636, 216377, 275940, 139444, 212048, 211712, 189299, 149083, 16632, 182166, 16742,
    298006, 16777, 263877, 208116, 244492, 291380, 273326, 253982, 344057, 334468, 299637, 287727,
    287741, 70427, 52667, 70471, 36644, 238769, 272393, 167701, 193188, 139885, 336882, 157238,
    279155, 5869, 5872, 103093, 44745, 113317, 254039, 220614, 5981, 319227, 341193, 241103]
private theorem eq56c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [344078, 95039, 344092, 344103, 79235, 315516, 204401, 36709, 95107, 244754, 296537, 223929,
    327743, 336982, 193288, 302660, 337008, 333995, 342445, 303310, 249793, 44930, 123548, 342203,
    44981, 123578, 209608, 45028, 187001, 95433, 132752, 130610, 82927, 316923, 322459, 26512,
    225438, 168102, 343277, 179056, 193815, 301144, 157931, 239215, 344127, 288138, 327349,
    308022, 315647, 270048, 343778, 306036, 341976, 45942, 7335, 7436, 7452, 7532, 268639, 124380,
    204756, 213953, 344136, 212793, 292012, 344147, 60182, 343867, 187358, 289838, 271881, 154858,
    292159, 96057, 145449, 152511, 90806, 248198, 338839, 283663, 268941, 309502, 312417, 205799,
    326821, 248231, 179418, 124918, 325435, 324702, 60876, 282004, 338873, 125061, 72890, 198918,
    213007, 289897, 18921, 260037, 61027, 18988, 194309, 316877, 73419, 308304, 264672, 286337,
    172410, 286416, 47129, 255132, 269421, 62013, 277666, 144089, 184482, 274983, 73816, 195959,
    117093, 320067, 300177, 107884, 188002, 344162, 73949, 205357, 223249, 117184, 274277, 108072,
    341422, 246268, 342270, 341992, 338456, 338981, 20573, 282313, 20610, 231124, 308409, 342169,
    343576, 342211, 344177, 344193, 196689, 142204, 326255, 34104, 282426, 21019, 274723, 219192,
    175202, 325290, 286673, 327369, 219219, 313324, 21837, 255964, 75034, 333300, 142757, 111817,
    339680, 293049, 344221, 30898, 109322, 195136, 143992, 130972, 213651, 49398, 248645, 316172,
    22016, 144127, 129314, 80168, 142980, 85267, 321958, 324818, 342231, 48105, 219375, 133615,
    256220, 172700, 343720, 297281, 209043]
private theorem eq56c450 : m56c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [221768, 102197, 9074, 75400, 102362, 63105, 49468, 71, 214822, 100698, 54884, 119972, 163212,
    131707, 63164, 75711, 80243, 9418, 50209, 34882, 158916, 9255, 35351, 55007, 54916, 9318,
    169977, 80236, 246932, 50718, 22435, 33538, 161536, 31423, 63247, 63354, 154024, 196772,
    214869, 9545, 109629, 242702, 31272, 9606, 64091, 100230, 27824, 127366, 85359, 31155, 104512,
    303380, 120235, 31524, 146646, 31427, 38414, 237734, 31008, 338651, 164455, 23499, 104240,
    82250, 63401, 160511, 257070, 882, 114123, 246985, 37973, 170210, 251600, 53034, 257201,
    10939, 82506, 206192, 34762, 159010, 81044, 76651, 50429, 28353, 101400, 101103, 37902, 10019,
    249221, 109719, 99618, 114161, 28749, 31449, 56079, 82224, 55316, 111076, 66101, 34449, 80306,
    104399, 24279, 170998, 23599, 51134, 219616, 152017, 64737, 137769, 188999, 122936, 115171,
    118207, 275300, 165821, 155262, 31291, 129448, 103988, 23245, 1216, 76426, 56030, 104558,
    76130, 76845, 1313, 82382, 104410, 89471, 251046, 335229, 160620, 232601, 77993, 215418,
    165278, 220014, 3382, 266349, 127633, 166749, 121346, 185910, 28981, 293832, 129578, 130457,
    41675, 340990, 147312, 147761, 81353, 105121, 15174, 58763, 247209, 92988, 101616, 164071,
    196822, 145950, 98933, 4490, 101733, 93095, 128356, 133745, 247575, 103620, 175672, 146045,
    242053, 191786, 225188, 160917, 1381, 160483, 51670, 51693, 91012, 64703, 48459, 1208, 40459,
    35605, 63990, 104542, 232145, 41248, 238006, 89616, 89727, 173711, 93512, 243123, 85584,
    147014, 159165, 84106, 1792, 25147, 130412, 207377, 23973, 90041, 176772, 81241, 28970, 39225,
    57780, 290845, 2616, 161629, 57818, 104667, 317092, 210036, 183890, 128180, 147805, 135160,
    92956, 293624, 106029, 226880, 207424, 186053, 192312, 80733, 147960, 183307, 14616, 38108,
    111357, 28637, 29276, 326548, 156652, 24862, 175444, 247634, 275369, 32552, 287205, 138831,
    318251, 341002, 69041, 101898, 26028, 177773, 227158, 344233, 87742, 85736, 196298, 216321,
    36516, 342831, 139487, 113122, 70334, 149094, 344245, 320779, 167569, 167600, 186618, 301723,
    29458, 305100, 193242, 304201, 59321, 233532, 209589, 187013, 270612, 150379, 334508, 79561,
    141090, 308118, 257319, 96442, 125072, 8099, 133138, 218295, 241913, 189732, 241493, 141924,
    344258, 246154, 326236, 316301, 107989, 341660, 103887, 264824, 108295, 241566, 20827, 27284,
    169603, 50155, 319940, 256008, 202133, 201269]
private theorem eq57 : m56 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [27465, 82044, 30931, 232011, 33581, 63335, 22455, 34169, 169965, 100608, 143020, 75454, 83531,
    30947, 27690, 75913, 100762, 40795, 9283, 50884, 103966, 302229, 143084, 127053, 86818, 1569,
    1024, 10276, 38933, 11100, 181382, 35686, 183829, 159389, 165029, 261, 80486, 120595, 1045,
    64523, 37624, 10083, 114274, 185489, 261865, 185374, 247174, 242115, 284332, 281796, 147608,
    159236, 238309, 55704, 1659, 64484, 86840, 100876, 10058, 250798, 287237, 165142, 243151,
    100580, 256267, 235509, 230715, 247396, 32243, 121054, 154130, 147341, 130338, 11310, 32259,
    156116, 207256, 337514, 203143, 250514, 247622, 148219, 267820, 285807, 100534, 72639, 150450,
    325010, 344282, 234381, 206549, 326968, 36961, 195014, 336068]
private theorem eq58 : m57 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63335, 98453, 54813, 214847, 75454, 34169, 75913, 100608, 49516, 27690, 9283, 35686, 27786,
    100762, 103966, 30947, 11100, 54824, 188604, 278686, 55920, 104419, 38933, 326493, 143084,
    40795, 269, 31186, 10058, 181382, 183829, 226007, 86818, 170047, 80399, 89316, 120595, 10276,
    170512, 302229, 159389, 154130, 282943, 224341, 242115, 112630, 122215, 147608, 271197,
    238309, 118414, 80486, 55704, 10416, 135069, 76789, 99708, 86840, 143109, 23281, 88680,
    165142, 164829, 196262, 256267, 176487, 103841, 51448, 23781, 230715, 247396, 232427, 121054,
    147341, 130338, 65494, 197451, 220149, 207256, 337514, 198201, 276492, 203143, 58302, 92410,
    68279, 177648, 148219, 344301, 148393, 149158, 327683, 309904, 285807, 86178, 136824, 344282,
    126106, 326968]
private theorem eq59 : m57 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 20 30 m59 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9061]
private theorem eq60 : m57 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9061]
private theorem eq61 : m57 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22296, 88377, 75400, 34169, 75454, 54813, 131572, 163212, 27786, 63164, 100776, 37315, 214852,
    214691, 54824, 131707, 50718, 269, 63335, 119972, 9318, 155138, 214898, 214847, 219431, 22858,
    35351, 80236, 22712, 31423, 30947, 22511, 85359, 98453, 100930, 129903, 55063, 49516, 34762,
    275242, 154024, 83257, 9418, 31239, 188604, 100762, 23178, 86668, 164529, 242702, 37902,
    31524, 278686, 55587, 181324, 82250, 23099, 9398, 257070, 197666, 55316, 170210, 88435, 83552,
    40336, 89092, 85387, 37973, 235955, 64703, 88917, 88680, 83459, 302229, 160917, 23250, 100808,
    1548, 104512, 159010, 114161, 23281, 50429, 64053, 303380, 80486, 77940, 55920, 222017,
    135069, 143109, 104399, 89316, 51134, 22906, 249221, 35605, 91888, 76426, 129459, 41248,
    104410, 1694, 89616, 81099, 81118, 77993, 84104, 3351, 3382, 121930, 266349, 322985, 147165,
    188969, 109850, 247575, 77622, 93270, 143406, 118414, 80399, 55738, 103988, 1210, 10198,
    99708, 170397, 177191, 137589, 238006, 89471, 37358, 112258, 53081, 196262, 1792, 284168,
    220014, 185254, 127760, 164914, 185910, 188771, 51448, 161629, 130457, 226379, 232427, 197979,
    11778, 130338, 317092, 270295, 39340, 104710, 51878, 25420, 226413, 66101, 112630, 294988,
    37691, 2763, 122215, 147608, 190289, 243611, 51601, 13792, 156620, 175672, 106604, 230139,
    242053, 175444, 122655, 122656, 115474, 136334, 138321, 190183, 43013, 305269, 3172, 100087,
    127964, 99054, 271254, 80306, 160483, 10416, 170998, 83341, 63990, 28433, 76130, 10079,
    265334, 251046, 3248, 238287, 215263, 102784, 171113, 90024, 176487, 252718, 224871, 28958,
    77362, 39225, 3512, 31753, 56996, 275281, 134955, 147341, 65494, 197451, 38859, 112205,
    278017, 136254, 105121, 222396, 12587, 198201, 164071, 155119, 186053, 93095, 195449, 183307,
    32374, 300646, 58388, 39093, 201570, 175472, 341872, 247634, 238243, 225175, 42957, 189964,
    132588, 77776, 68380, 175864, 176717, 67420, 281491, 3134, 68456, 272944, 121872, 166670,
    210152, 24210, 103013, 25044, 318251, 216225, 285310, 227158, 85736, 196298, 244073, 344317,
    342831, 275769, 227588, 341098, 149158, 263984, 244572, 186644, 162083, 71287, 308728, 146138,
    187013, 95360, 273583, 295618, 270704, 239120, 172125, 140567, 337592, 225455, 343285, 124193,
    72182, 340726, 319515, 341340, 168392, 26630, 26646, 341366, 150379, 343318, 293343, 136824,
    152823, 72677, 150413, 296719, 79561, 230935, 223049, 280696, 96358, 325530, 249923, 308139,
    344324, 294384, 61089, 339989, 290055, 343459, 218271, 282488, 269296, 150997, 342597, 62374,
    74251, 20679, 20703, 194605, 272125, 142153, 229516, 264826, 208794, 229792, 74826, 194966,
    252526, 316097, 40701, 142688, 255917, 341469, 201269, 62777, 126835, 344347, 80140, 22099,
    188575, 213667, 98305]
private theorem eq62 : m56 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [88363, 102197, 9074, 246881, 37838, 54884, 206192, 29889, 49468, 71, 246964, 214822, 80243,
    63401, 64091, 143084, 296416, 89347, 276157, 109629, 11100, 181382, 103966, 10390, 50745,
    31008, 55007, 99679, 104558, 147761, 27824, 55702, 101400, 101103, 81044, 88934, 76841, 82224,
    335229, 35872, 12048, 224341, 109808, 115171, 29276, 145730, 40305, 155262, 28353, 1381,
    51693, 27887, 104419, 91054, 56005, 104542, 232145, 10276, 82382, 170512, 185840, 160620,
    137984, 159165, 25147, 207377, 211801, 2424, 34396, 104667, 220149, 263359, 81353, 15235,
    240377, 196822, 153333, 66294, 28637, 190309, 326548, 215933, 191786, 238309, 225188, 148219,
    306233, 290179, 248749, 3137, 297526, 336369, 344301, 154525, 159846, 70334, 149094, 341109,
    186618, 301723, 84625, 331514, 45057, 158067, 332900, 150285, 241566, 206169, 176206, 129275,
    314476]
private theorem eq63 : m62 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [88363, 40781, 22362, 80203, 22381, 63401, 49468, 235473, 27907, 249169, 224845, 99561, 235642,
    50745, 80243, 263177, 246964, 54884, 144835, 22578, 33841, 22997, 104354, 296416, 89347,
    276157, 76546, 181382, 103966, 184881, 78003, 98428, 89396, 27887, 28400, 88934, 53936, 27824,
    24265, 51693, 77184, 211801, 105046, 252745, 147761, 36305, 66294, 98997, 106709, 145730,
    283059, 40305, 160585, 104923, 1381, 51323, 91054, 134153, 120419, 56678, 82382, 170512,
    185840, 152738, 25139, 1841, 12215, 2424, 34396, 288937, 299543, 215670, 122869, 92824,
    243357, 197009, 93085, 51936, 92410, 111357, 190309, 215933, 42897, 256949, 77691, 67282,
    128598, 139487, 204055, 70334, 160091, 228453, 72072, 99300, 132836, 272693, 158067, 332900,
    150285, 212846, 169603, 109337, 129275, 40222, 256077, 62896, 117719, 117739]
private theorem eq64 : m62 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 20 30 m64 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9061]
private theorem eq65 : m62 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9061]
private theorem eq66 : m62 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9061]
private theorem eq67 : m56 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9061]
private theorem eq68 : m56 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,4,-1) (1,0,1) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,4,-3) (1,0,1) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,4,-3) (1,0,1) R03.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,4,-1) (1,0,1) R03.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,4,3) (1,0,1) R03.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,4,1) (1,0,1) R03.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,4,1) (1,0,1) R03.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,4,3) (1,0,1) R03.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo6.R03.PosY
