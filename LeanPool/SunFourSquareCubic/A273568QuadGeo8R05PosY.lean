/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R05Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R05.PosY
/-- Packed bitset 0 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask0 : Nat := sunMask% [
  "4fc4fcffffff66e6g14/c4ccfcffffffd5f7fdeeeefef6c4fcg18/4fe4feccdcfc66effe54c4fc44c5fd64",
  "ffff6ee6fe55d5fd5fc4fcffeefef5f7fd6fc4f4ffffff46c4f4f4c4f6f4cff4c4c4f5ffffffcfe6ff44e4",
  "f46fc4fcg18/dff5f544d4f4ffffffc5c6fc45c4f5c4f4ff6fe6f644c4f44fc6f4f6e6f6g18/46f554f4c4",
  "546feff6e4d454fffffff4e65644c454cfccdc64c456ffffff44e456cfecdcddddddffffffc4c4fc56c475",
  "64f45f6ee6f6f4c4544fc454f6e6774ec655ffd555ffffff57d555ffc44c44cf44c5c454ffffffe6e66744",
  "c44e4fc4ce64c4f6ffffff4fe4554fe44444df4666fe66cfc4fc44f4f5ffffff7ef66644c4446fe454f6e6",
  "e6ffffff4ff444ffffff66f676f6ff664cffc4ccfcdcffffffd5f64464f44446f4cfeefcffffffff44f444",
  "4ff464ccffcce7f66644fcff44f46544ff4f6ff66644f4445ff454ffff6e6ef6677ff755ffffff77d755f5",
  "d75575ff55f5d755fffffff5f755f5f7d57fd75f77f777ffffff75f7d57ff75d75f7f577f77775d7fdf5d7",
  "757fffdf7fff7775d755ffff75f7ff777fd755ffc45fffffffc7c45cffffffe5cf6cc5c65cffffffe7f6fe",
  "c5e5fec7c44ff5ef4effffffc5f45ccfe44cc5fc4cffffffc5c4fcc5c46fc5f44ffff77fc5c44ecfc45fff",
  "e66ecff45d7fef66g13/4cf44fffffff4cf54g13/4cf4476cf4c76ef66ffffff74ff547fef44ffffff76ef",
  "6ef4cfffffffff76ffcf7eef667fcf467fcf54f6ef6674ff45cfccfcffffff46c4f4ffc47444cf7cc5c475",
  "ffffffe4ef74ffffff47c47cg12/ccecfc4ff47445f474ffffff44c4fc56f47554f5ff6ef67644d4745fcf",
  "fcffffff44c4756fc644ffffff4fc454ffc4f645cf44c7c454ffffffc5f64445c4f5cfccecfdddceffffff",
  "45e455cfffcc45dc4467e66665c6fc65cc67ffffff6ff6ff45c4fc4fcf54f7e6ff45ccf5fffcc4fffffff7",
  "fcf4f4fcc5f4ffc6f4fcd6fffffff4fec4f4fcd4f6fcccfcfdeefffffff4fcccfffcc4fcfcc6f6fee6f6fe",
  "fef4fce5f4fccg10/cc4fffef6fefee6f6fcc7g12/7fff77f5dd557fff55d7fd55ffffffd5ff5577dd5557",
  "fd7d75dd57ffffff75fd557fff7755dd5577ff7fdfddffd5dd7555fd5g13/5fdd55f7ff7755fd55cfecccf",
  "ffffffeccdcfccccccccfccccccdcffffffffeeccccfcccceccccffcfceffffffccecccffecfcffffffeee",
  "eeeccccfcecccfdcefccfefeeeeccfcccdfddfdfeeeeedddfdd5ff55dffffff57d557fdddff55df55d5d55",
  "5ffffffd5f75557d55557d55df5fd57ffffff55f5555ff55d55d55577ff7f75d5fdd5d57555f55f7ff7777",
  "7f777fffdd5f7fff755d5f54fd5ccffffff47d4dcf5d4ec45dfcfe5d4deffffffc5f6dc4fd4cc67f6ee65f",
  "4cfffffff45f4ccfff4cccddcfc67f6ee65dffc45d4ed65f4cf7fffee75d5dd4fd4fcfff7ee45d4cdcffcc",
  "cffffffcff454fefe66ccff45ddf555ffffffccf744ccf4c4ceff4fecf446ffffffddf5f5cff4c4ffffffe",
  "efeeedcf4fceef767ccf4cfeefeeeccf444efff54fefe6fccff554fe444ffffff66e676fce44444ff4fc4e",
  "454g12/57f5f5ceeccc64f556ffffff44e4444fef4455f555f7fe6f66eefe44ec7544f44f6fe666cceccd4",
  "fe55ef6e6664fe445cfcefcffffffdffdfffcccfccccffccdccfcffffffcceefcccccfcdfddfdeffcfefff",
  "fffccecfcfffffffefefeefeffeccccfcccecfdcefcffeeeefeccfcfccfccfcfeeeffccccfdcfecdffffff",
  "f47e455ffe44cffffffc4ef54ffffffc4ef4444f44446ec6c75f55fffffff44ecf44fef44ffffff6fe6666",
  "4f4fe44e46544f44f6ef66644e4f46fe676f6e666c4e4454ff444ffffff4ef454fcf45c7cff45ccfc74fff",
  "fffcef644ccf4445ff55d6ef45ffffffffcfccc4ff4444cf444ffffffccfffc4cf4654df44f6fff664cf65",
  "44ff4f4fef6665cf4455fd446ffffff6ff6f6ffffff5cdf44c4d454ffffffc4f65444d644cffccc64d446f",
  "fffff44f4444ff44f55d575eefeee66f6fe44df6544f44f6ef6e644d444fffffff7f66644d4455fccf6fff",
  "fff7ffe76f4fc5674cf56g12/d4ee565ccc5efffffffccc56ffffff54ec765fef5654de5676eefff6eefed",
  "cccff57fffffeee765ccc575fcc5ef7ff7754cf774fc5c4ffffff47c554f5e54f55cf44c5c754ffffffc5e",
  "744f5c5f44fc54cf5cf46ffffff65e5644fe54445df4467e7f645c5fc45c565ffffff6fe76645c5444fd55",
  "4ffe766c5c5454fe4f4ffffff57d5f5f5d5f54ccff6c4c4f4fffffffdf7f5cfcefc46c4fef5ddf7ffffff4",
  "ce4f54feff446d4f4e7e6f644cffcc4ccf5c4f4ff6fe7f6ccccfdg12/46e4f5ffd5ddffffff5fdf55f5d5f",
  "5ffffffd5d555g12/55d5f577f77f75d557ffffff55f5f7fff5f555d555ffffff55d5fd55f57555f55f7ff",
  "f7755d5555fdf75f7f777ffffff6fcf64ffffff6ecf74ffef66fcef64fccf74ffffffecff746ccff4eecf6",
  "cfccf66ffffff6cef646fefe6ecdfeceeefee6ccffc7cff656eff6f7fff776fef666fcfffffef666fef67c",
  "fccccffffffefeefefccecceeefeeccccddffffffcfeecceeeeeecefccg13/cceccccffcccccfcfceeeeee",
  "ccccfcfcccfdecfcffeeeeeefccccccfdcfcfeeefefccccf4fe444fffffff6f454f4f45444ef44c4f454ff",
  "fffff4e65c6fe667c6e44cf4ef4fffffffc4e4444fe44444f444fffffffceffc66f6e744f54f6ee66645f4",
  "c44fef54f6e66666e6f75fd75g19/44cfcg13/c4f65f46cfcf46c64fe4d75fffffff44e64f6fe66ff6d65f",
  "eeeeefffffff64e66f4ffe4f6ee66fffffff4ff65fffffff64c64f5fc45fffffff57c4fff4c45f54cfffd4",
  "c45fffffffd4ff5f54df5fffffff74c45fffffff74ec5f5fe45f54d45f76e67f54c4ff55c57f57f57f7eee",
  "7fd4e4ff5ff55ff7e67fffffff"]

/-- Packed bitset 1 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask1 : Nat := sunMask% [
  "4fc4fcffffff66e6g14/c4c4fcffffffd5f7fdeeeefef6c4fcg18/4fe4fcccdcfc66effe44c4fc44c4fd44",
  "ffff6ee6fe55d5fd4fc4fcfeeefef5d5fd4fc4f4ffffff46c4f4f4c4f4f4cff4c4c4f4ffffffcfe6ff44c4",
  "f44fc4fcg18/5ff5f544d4f4ffffff44c4fc44c4f544f4ff6ee6f644c4f44fc4f4f6e6f6g18/46c454f4c4",
  "546feff6c4c454fffffff4e65444c454ceccdc64c456ffffff44e454cfecdcddddddffffff44c4fc44c475",
  "44f45f6ee676f4c4544fc454f6e67644c455ffd555ffffff57d555ffc44444cf44c4c454ffffffe6e66644",
  "c4444fc44c64c4f6ffffff4fe4444fe44444df4466e6664fc4fc44f4f5ffffff6ee66644c4444fc454f6e6",
  "66ffffff4ff444ffffff66f676f6ff6644ff44ccfcdcffffffc4f64444f44446f44fecfcfeffffff44f444",
  "4ff444ccffcc66f66644f4ff44f46544ff4f6ef66644f4444ff454ffff6666f6677fd755ffffff77d755f5",
  "d75575df55f5d755fffffff5f75575d75577d75f77f777ffffff75f7557ff75575d7f577f77775d7fd75d7",
  "757fff5f7fff7775d7557fdf55f7f7777fd755ffc44fffffffc7c45cffffffc5cf4cc5c45cffffffe7e6fe",
  "c5c4fcc7c44fe5cf4effffffc5e44ccfe44cc5d44cffffffc5c4fcc5c46fc5f44ffff77fc5c44ccfc45ff7",
  "e66ecff44d7fef66g13/4cf44fffffff4cf54g12/74cf4476cf4c76ef66ffffff74ef447fef44ffffff76e",
  "f6674cffcffffff74ff4f7eef667fcf447fcf54f6ef6674ff45cfccfcffffff46c4f4ffc47444cf74c4c47",
  "4ffffffc4ef74ffffff46c47cg12/ccecfc4fe47444d474ffffff44c4fc44f47544f47f6ef67644c4744fc",
  "ff4ffffff44c4754fc444ffffff47c454ffc4f445cf44c5c454ffffffc5e64445c4f4cfccccedcccefffff",
  "f45e444cfefcc45d44467e66645c4fc45c465ffffff6fe6ff45c4f44fcf54f7e6ff45c4f5fffcc4fffffff",
  "6fcf4f4fcc4f4ffc4f4fcd4fffffff4fec4f4fcc4f6fcccfcfccefffffff4fcc4fffcc4f4fcc4f6fee6f6f",
  "efef4fce5f4fccg10/cc4fffef6f6fee6f4fcc5g12/77ff77f5dd555fdf55d5dd55ffffffd5ff5555dd555",
  "7dd5d75dd57ffffff55fd557fff7755dd5577ff7fddddfd55dd7555fd5g13/5fdd55f7ff7755fd55cfcccc",
  "fffffffeccdcfccccccccfccccccdcffffffffeeccccfcccceccccefcfceffffffccecccffecfcffffffee",
  "eeeeccccfcccccfdccfccfeeeeeeccfcccdfddfdfeeeeedddfdd5fd555ffffff57d555fddddf55df55d5d5",
  "55ffffffd5f75555d55557d55d75d557ffffff55f5555ff55555d55577ff7f55d5fd55d57555f55f7ff777",
  "77f777fff555f7fff755d5f54fd4ccffffff47d4dcf5d4cc45dfcfc5d4dcffffffc5f6cc4fd4cc67f6ee65",
  "d4cfffffff45f4ccfff4cccddcfc67f6ee45dffc45d4ed45f4cf6fffee55d5dd4fd4fcf7f6ee45d4cdcffc",
  "ccffffffcef454fef666ccff44ddf555ffffffccf644ccf444ceff4fecf446ffffffddf5f5cff444ffffff",
  "eefeeeccf4fceef667ccf44feefeeeccf444cfff54fef66fccff454fe444ffffff66e676f4e44444ef4fc4",
  "e454g12/55f5f5ceeccc64e446ffffff44e4444fef4455f555f6e66f66e6fe44e46544f44f6ee666cceccc",
  "4fe454f6e6664fe445cfccfcffffffdfddfdfcccfccccffcccccfcffffffcceefcccccfcdfddfdeffcfeff",
  "ffffccecfcffffffeefefeeeeffeccccfcccccfdccfcffeeeefeccfcfccfccfcfeeefeccccfdcfeccfffff",
  "ff46e454ffe444ffffffc4ef54ffffffc4ef4444e44446e44c75f55fffffff44e4f44fef44ffffff6fe666",
  "44e4fc44e46544f44f6ef66644e4f46fe676f6e66644e4454ff444ffffff4ef454fcf4444cff44ccf454ff",
  "ffffccf6444cf4445ff55d6cf44ffffffffcfccc4ff4444cf444ffffffccfffc4cf4654cf44f6eff664cf4",
  "444ff4f4fef6664cf4454fd444ffffff6ff6f6ffffff44df44c4d454ffffffc4f64444d444cedccc64d446",
  "ffffff44f4444ff44f55d555eefeee66f6fe44df6544f44f6ef66644d444fffffff6f66644d4455fccf6ff",
  "ffff7fee76f4fc5654cf56g12/d4ee5654cc56ffffff74cc56ffffff54ec565fef5654dc5676ee7f76eefe",
  "dcccff55ffff7eee7654cc565fcc56f7ff7754cf574fc544ffffff47c554f5c54f45cf44c5c554ffffffc5",
  "e744f5c5f447c54cf5cf46ffffff45e5444fe54445df4467e7f645c5fc45c565ffffff6fe76645c5444fc5",
  "54f7e76645c5454fc4f4ffffff57d5f5f5d5f544cff4c4c4f4ffffffd5f7f5cfccfc46c4fc75d5f7ffffff",
  "44e4f44feff444d4f466e6f644cffc44c4f544f4ff6ee6f6ccccfcg12/44c4f5ffd555ffffff57df55f5d5",
  "f5ffffffd5d555g12/55d5f577f77f75d557ffffff55f5f5fff5f555d555ffffff55d5fd55d57555f55f7f",
  "ff7755d5555fdf55f7f777ffffff6fcf64ffffff6ecf74feef66fccf64eccf74ffffffecef646ccff46ecf",
  "6cfccf66ffffff6cef646fef64ecdfeceeefee6ccffc6cff656cff6f7fff776eef666fcf7ffeef666eef67",
  "cfccccffffffeeeefefccccceeefeeccccdcffffffcfeecceeeeeecefccg13/cceccccfecccccdcfceeeee",
  "eccccfcfcccedccfcffeeeeeefccccccfccdcfeeeeefccccd4fe444fffffff6e454f4e44444ef44c4e454f",
  "ffffff4e6446fe66646e44cf4ef4fffffff44e4444fe44444f444fffffff4effc66f66744f44f6ee66644e",
  "4444fef54f6e66666e6f75fd75g19/44cf4g13/c4e64f44cf4f46c64f64c64fffffff44e64f6fe66ff4d64",
  "feeeeefffffff44c66f4ff64f6ee66fffffff4ff65fffffff44c64f5fc45fffffff56c4fff4c45f54cfffd",
  "4c45fffffffd4ef5f54cf5fffffff74c45fffffff54e45f5fe45f54d45f76e67f54c4ff54c47f55f55f7ee",
  "67f54c4ff5ff55ff6e67fffffff"]

/-- Packed bitset 2 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask2 : Nat := sunMask% [
  "dffdfdg25/5fcfefffffff5f7fdfffefefffffeg18/5fffffddfffdfffffffdf4fcdffdfdffffff7ffffe5",
  "5fffd7ff6fdfffffff5f7fffffdf5fffffffedffcf6d4f6f4fff5f6dff7fffffffff6fffffcf4g27/df7f5",
  "dff5fffffff5f7fefddcfdfefefffff6f6f4dff4ffdffcg24/cefffefeecf6efeff6e4fcf7fffffff4ee56",
  "ffffffeffffe7ffdf7g15/ddfdg11/c4fcfedefcffffffff7eeff6f4ff566fee76ffffff7eee77g144/7ff",
  "ffcfffffffefffef6ff66fffffffcfcfefffffff5f7d57ff4f47ffffffffdg19/7fffffff7f66f54fdffdc",
  "fcfdfcffff7ff666dcffccg12/7ef7677ffff5g11/dfffffff5ff75f5f7f7fffffff5f757g30/7fff5f7ff",
  "ff577fff7f5f7fdfdfffdffffff7fff7775ff55ffff7fffffff7ff755fffdffffffffcfcffcffffffedcfe",
  "cedcffeg12/cffdfeg11/eg12/dffddfddfffdffffffcddffcfdcdffffffefffffffcdcfdeefcdffffffff",
  "dfffdd7ffff6g25/ddg17/df757ffffe7ffff7g24/7eff6ffcdg15/7fef667fcf567fff77ffffff7cff57c",
  "ffdffffffffcfcffcfff574cccffcefc5f7fffffff4ef74ffffff6ffffeg24/55f775ffffff44d5fcfefff",
  "fdcfdfffef7f666ff767fcfffffffff64e575fffffcg14/ccfefddfddffccfefffffffdfeffdfddfdeg23/",
  "dfffdfddfffdffffffeddefcefeeffffffffeffeffcdcffcefffdcffffffcdccfdfffdf5g11/df7fdf5fdf",
  "fdff5g11/5ffdffffdf5fffffffffdg17/dfffdfff7g19/dfdg12/d5fffff7g10/dg20/7ddfdfffff5f7fd",
  "f7fffffff5fff57fddf77fffffffddg14/7ffff755dff577g10/dddfffdffdg16/dff5ffffff55fdf5fffd",
  "fcffffffffdffdfecccccccfcceefcfeg12/cffefcffffffffdffeg30/ccddfcfcccfdcefcffeffeeeddff",
  "ddffddfdffffffdddfff5ffdfdffffffdfdg16/5ddf7fffffff7ff55ffffff7g23/5ffd5f55df7577ff7ff",
  "5ddfdddddfdddfdff7fff7777fff7fffdd5fffffff5ddf5fffdfdffffffffdffdfffffff5dfdff7f7fffff",
  "ffff5f7dd5fd5ff7fffff7ff5g17/ddfddfffd77f7ff7fdfffddddfdfdfdff7fffff75dfddg12/55f5dg25",
  "/dcff4ffdg16/dg29/dfffdg13/ddg10/dcfffffeffefdcffcfffff5fffffffddff5ffffff6fffffffeeg1",
  "0/dffdff4fff6g17/5fffffeg22/57f7ff77fffffff6fffefdfffdfeffffffffeefceffdffef7effffffff",
  "ef65cffffcffffffdffffffefdfccffffceffcfefffffffefefecffcfcffffffeffcg31/eccfcfeccfcfff",
  "efcffeefefeccfffceffcfeffffffccfcfdfffdg13/dfffd5ffffffff5fff7fffffff5ff75fff5777fffff",
  "7ff5g14/dfffdfffffff7fff7775f5ffdffdfdddffff7ff777dffffd7ff7f7fffffffdfdff6ffff6ffffff",
  "eefffefffffeffff77eefefefffffffef6e6eff6667fffff6ff6g14/7ffff77ff777ffffffeefffeffffff",
  "efffef6fff676fff76fff6feffffff7ffff7fffdg27/7g11/6f67ffffeeg10/4g23/77ffefefff6f7fffcf",
  "ffffdfdfffef6efffff4g14/6f44f7ffff6g13/7fef6f7fff7g13/7fff7fffffeg11/6g12/7fffff77fff7",
  "feeefff6fefeg14/eeff7ffff7ffeefefffffff6efff6ffffeffffffeffffcf7f54ff7ff4ce5f7feffffff",
  "f5f74cfff5fc6g10/eg15/d5f7dff7d67f7ffedfdfcg12/eff76f7fff4c6ff77eg12/cffdfcffffffdfdff",
  "dffd5f5fccff6e4d5f6fffffffff7f5efdefc6ffffeffddg14/5ffff757d7f5e7e6fef4fffccddcffccfcf",
  "ffffffffecg15/cff4f5fffdfdffffffdfdffdf7f7f7fffffff7f7f7g14/d5f57fffff7ffdg19/755df75f",
  "fffff55d5fdffffffddfdffffffff55fff57fdf75g12/6ffffcg14/efeefcff64g16/746fdff4ffffffffd",
  "ffeg12/7ffff7fddfffeeeffeecfffcfcfffdefffef7fff77ffff776fcfffffffff6fff67cffdfcg14/cec",
  "effefeefdddg12/ddeffeeeeg26/ddfdfffffeeefeefcdcfefcccfdeefeffeeeeeefdcffcefdcfcfffffff",
  "cccdfcffdf4fffffffefffef6f454c4ef44e4fff6g11/dffffffeffffeg18/dffddfd5f7f5fffffffcfffc",
  "eefeffeeffefffffff55ffd5g12/66eef77g23/d5dfdg14/6f7df4fdfefffffffefdg15/7ffffff7dfffee",
  "ffefffffffeeefffcfffef7g11/6g12/5d7dffffdg10/dffff7d5fffffffff7d5fffffffff5g19/7g21/7f",
  "7fff7g11/dddfffffdg17/5g14/"]

/-- Packed bitset 3 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask3 : Nat := sunMask% [
  "dffdfdg25/5fcfefffffff5f7fdfffefefffffeg18/5fffffddfffdfffffff5f4fcdffdfdffffff7ffffe5",
  "5fffd7ff6fdfffffff5f7fffffdf5fffffffedffcf6d4f6f4fff5f6dff7fffffffff6fffff4f4g27/df7f5",
  "d7f5fffffff5f7fefddcfdfefefffff6f6f4dff4ffdff4g24/cefffef6ecf6efeff6e4fcf7fffffff4ee56",
  "ffffffeffffe7ffdf7g15/ddfdg11/c4fcfedefcffffffff7eeff6f4ff566fee76ffffff7eee77g144/5ff",
  "ff4fffffffefffef6ff66fffffffcfcfefffffff5f7557ff4f47ffffffffdg19/7fffffff7f66f54fdffdc",
  "fcfddcffff7ff666dcffccg12/7ef7677ffff5g11/dfffffff5ff75f5f7f7fffffff5f757g30/7fff5f7ff",
  "ff577f777f5f7fdfdfffdffffff7fff7775ff55ffff7fffffff7ff755fffdffffffffcfcffcffffffedcfe",
  "cedcffeg12/cffdfeg11/eg12/dffddfddfffdffffffcddffcfdcdffffffefffffffcdcfdeefcdffffffff",
  "dfffdd7ffff6g25/ddff7g14/df757ffffe7ffff7g24/7eff6ffcdg15/7fef667fcf567fff77ffffff7cff",
  "57cffdffffffffcfcffcfff574cccffcefc5f7fffffff4ef74ffffff6ffffeg24/55f775ffffff44d5fcfe",
  "ffffdcfdfffef7f666ff767fcfffffffff44e575fffffcg14/ccfefddfddffccfefffffffdfeffdfddfdeg",
  "23/dfffdfddfffdffffffeddefcefeeffffffffeffeffcdcffcefffdcffffffcdccfdfffdf5g11/df7fdf5",
  "fdffdff5fff7fffffff5ffd7fffdf5fffffffffdg17/dfffdfff7g19/dfdg12/d5fffff7fffffff7ffdg20",
  "/7ddf5fffff5f7fdf7fffffff5fff57fddf77fffffffddg14/7ffff755dff577g10/dddfffdffdg16/dff5",
  "ffffff55fdf5dffdfcffffffffdffdfecccccccfcceefcfeg12/cffefcffffffffdffeg30/ccddfcfcccfd",
  "cefcffeffeeeddffddffddfdffffffdddfff5ffdfdffffffdfdg16/5ddf7fffffff7ff55ffffff7g23/5ff",
  "d5f55df7577ff7ff5ddfdddddfdddfdff7fff7777fff7fffdd5fffffff5ddf5fffdfdffffffffdffdfffff",
  "ff5dfdff7f7fffffffff5f7dd5fd5ff7fffff7ff5g17/ddfddfffd77f7ff7fdfffddddfdfdfdff7fffff75",
  "dfddg12/55f5dg25/dcff4ffdg16/dg29/dfffdg13/ddg10/dcfffffeffefdcffcfffff5fffffffddff5ff",
  "ffff6fffffffeeg10/dffdff4fff6g17/5fffffeg22/57f7ff77fffffff6fffefdfffdfeffffffffeefcef",
  "fdffef7effffffffef65cffffcffffffdffffffefdfccffffceffcfefffffffefefecffcfcffffffeffcg3",
  "1/eccfcfeccfcfffefcffeefefeccfffceffcfeffffffccfcfdfffdffffffffdffffdfff55ffffffff5fff",
  "7fffffff5ff75fff5777fffff7ff5g14/dfffdfffffff7fff7775f5ffdffdfdddffff7ff777dffffd7ff7f",
  "7fffffffdfdff6ffff6ffffffeefffefffffeffff77eefef6fffffffef666eff6667fffff6ff6g14/7ffff",
  "77ff777ffffffeefffeffffffefffef6fff676fff76fff6f6ffffff7ffff7fffdg27/7g11/6f67ffffeeg1",
  "0/4g23/77ffefefff6f7fffcfffffdfdfffef6efffff4g14/6f44f7ffff6g13/7fef6f7fff7g13/7fff7ff",
  "fffeg11/6g12/7fffff77fff7feeefff6fefeg14/eeff7ffff77feefeffffff76efff6ffffeffffffeffff",
  "cf7f54ff7ff4ce5f7fefffffff5f74cfff5fc6g10/eg12/7ffd5f75ff7d67f7ffedfdfcg12/6ff76f7fff4",
  "c6ff77eg12/cffdfcffffffdfdffdf7d5f5fccff6e4d5f6fffffffff7f5cfdefc6ffffeffddg14/5ffff75",
  "7d7f5e7e6f6f4fffccddcffccfcfffffffffecg15/4ff4f5fffdfdffffffdfdffdf7f7f7fffffff7f7f7g1",
  "4/d5f57fffff7ff5g19/755df75ffffff55d5fdffffffddfdffffffff55fff57fdf75g12/6ffff4g14/efe",
  "efcff64g16/746fdff4ffffffffdffeg12/7ffff7fddfffeeeffe6cfffcfcfffdefffef7fff777fff776fc",
  "fffffffff6fff67cffdfcg14/ceceffefeefdddg12/ddeffeeeeg26/ddfdfffffeeefeefcdcfefcccfdeef",
  "effeeeeeefdcffcefdcfcfffffffcccdf4ffdf4fffffffefffef6f454c4ef44e4fff6g11/dffffffeffffe",
  "g18/dffddf55f7f5fffffffcfffceefeffeeffefffffff55ffd5g12/66e6f77g23/d5dfdg14/6f7df4fdfe",
  "fffffffefdg15/7ffffff7d7ffeeffefffffffeeefffcfffef7g11/6ff7fffffffff5d7dffffdg10/dffff",
  "7d5fffffffff7d5fffffffff5g19/7g21/7f7fff7f7fffffffffdddfffffdg17/5g14/"]

/-- Packed bitset 4 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask4 : Nat := sunMask% [
  "dffffdg27/eg17/efefffffeg18/7g20/5ffdg16/e7fffff7ff6fdg31/7d5fff6fffff6g54/dg12/7g17/e",
  "fff4dg44/7effff7edg11/5eff7ffffffeg29/dg11/cdg18/eff7ffffffeg11/7feff7g144/7g18/7ff7g2",
  "0/dfffffffdg11/dg29/67f54fdffddfdfffcfffffff76ffcg16/7ff77f7g16/dg13/5g11/5g34/7fff7g1",
  "2/7f5f7fffdfffdg10/7f75ffddg12/7ff777g14/dffcg13/dg16/cffdfeg11/eg12/dffddfdg11/cddfff",
  "fdfdffffffefffffffeddfdefffdffffffffdfffddfffff7g25/dg18/df75g11/7g28/6fffdg19/77ffcfd",
  "7g16/57dg20/57ddddffdfff5fffffffff5fffdg36/57f77fffffff5df5ffffffffddfffffff7fff7ffff7",
  "g11/7ff575fffffeg22/ddffecg11/effdffdfdg24/dfffdfdg11/effeg17/effeffffceffffcg175/7fff",
  "ffffff5f7g11/dfff57g29/7ffff777g16/ddffffdg22/5ffffff7g321/dffff7g14/7ff7ff7fffff7g21/",
  "dg10/7ff7g41/7ff7dg25/dcffeffdg16/dg59/dcfffffeffeffcffcg13/dfffdg15/eg10/dffdff4g21/5",
  "g28/57f7ff7g20/effffffffeg21/efe5fffffcg23/cfffcfffffffffefefefffcfdg41/efcfcfffdfdfff",
  "ffefffefeg11/cfefffffffffcg19/dg13/dg15/dfffdg11/dg14/dg23/dffdfdg17/dg18/7g27/7g25/7f",
  "ffff7g26/77g49/7g48/6feg17/eg24/7ffffefff6f7g15/ef6efffffeg16/67f7ffff7g13/7fff7g23/7g",
  "30/7fffff77g11/7g27/7g18/7g16/df7f5dff7ffddf5g19/5ff7g26/ddf7ffffffff7fffdfdg24/dd7ff7",
  "g19/effffffffdffffffff5fccff6fcg18/defc7g28/7d7d7ffffe6fefffffffdg17/ecg15/cff6f5g17/d",
  "f7f7f7fffffffff7g16/d7f5ffffff7g24/7dg21/dg12/dfff57fff7g61/6fdff5g24/7ffff7ffdfffffef",
  "ffeffffffdfffdefffeffffff7fffff76g11/6fff77dffffdg14/dfffffefeefdg15/deffeeeeg26/ddfdf",
  "ffffffefeeffffffffddfffefefffeeeeffdeffffffdfdffffffffeddffffff7g11/efff575ffefedg17/d",
  "ffffffeffffeg80/eef77g23/d5ffdg14/6ffff4fdfefffffffffdg15/7ffffff7dg21/cfffeg13/6g13/d",
  "fdg20/7d7fffffffff7f5fffffffff5g43/7g15/dddg23/5g14/"]

/-- Packed bitset 5 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask5 : Nat := sunMask% [
  "dg30/7g11/5g34/7g35/7g11/7g30/edffff7dg10/6g89/4dfffffdg27/dg11/effffff5g11/6g40/dg29/",
  "7efffff4ffffeg11/7g149/7g47/7g45/eg19/7fffeffcg16/7fffeg29/7ffdg11/dffdg31/7fff7g41/5g",
  "13/7fff7g13/efcg16/deg15/cg35/dg36/dcfdg13/dfffdg32/dg18/df7f7fffff7g33/6g19/7fef6fffc",
  "f5g13/7fff5g23/7feeefffefeg10/6g71/efffff6ff7f7fdfffffffff6fef7g29/dfffeg15/dg35/dg29/",
  "efffffffefffeg11/cfeg22/7g11/7g11/dffdg95/dg20/7g11/7g11/5ffff7g29/7fffff7g53/5g19/dff",
  "fffdfdfdfdfdg19/dg13/dg58/dffdg13/dfdg175/dg19/5fffff7fffff7g63/dg13/5fffdg26/effcffdg",
  "16/dg66/effeffcffcg13/dfffdg14/eeg13/dff4g56/7g39/eg11/ef6g122/dg53/dg11/dg100/7g27/7g",
  "25/7fffff7g17/7fffffffff7g25/7g23/7g48/6g44/7g26/effeg23/ef7g18/7g23/7g34/7fffff7g215/",
  "dfdg10/ecffff6g18/dfff7fffffffdg21/5g36/ecg15/dg197/6g29/7g13/eg21/7fff7fffff7f7g11/6f",
  "ff7fdg21/dfffffeffdg14/dfefffeg31/dfffffffffeg19/eeffeffdg44/dfffefcg95/dg15/efff7g23/",
  "d7dfdg17/dfffdg11/dg15/7g35/7g11/6g13/dg34/7g11/5g100/"]

/-- Packed bitset 6 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask6 : Nat := sunMask% [
  "dg77/7g47/7g36/6g11/6g131/effffefffffe6g11/7g16/7g23/dg53/7g171/7ffffffffeg16/7g45/6g1",
  "9/7fff6fffffeg13/7fff6g159/cfffffffffefcfefefeg15/cg73/cfdg13/dfffdg53/7f7fffff7g29/7e",
  "ff6g19/7fef6fffcf5g17/5g15/cfffffff7feeefffefeg10/6ef7fffffff7g60/eg10/7fdfffffffff6fe",
  "f7g21/cfffffdfffffeg15/dfdfffeg67/cg15/cfcg167/dg10/7g11/7ffff7fffff7g23/7fffff7g43/dg",
  "329/dg21/5fdfff7fffff7g29/7g47/5g30/eg22/dg66/effefffffcfffffdfffffffdfff5g14/eeg16/6g",
  "56/7g33/efffffeg11/ef6fcg18/effffefffffeg12/effffcg11/eg53/eeg10/eg11/cg59/7fffff7g53/",
  "7g29/7g30/eg11/effefffff6f7fffff7g53/7fffefffff7g62/6g44/7g26/effeg23/eg44/7g47/eg24/e",
  "g27/7g21/7g23/7fffffff7g27/7f7g33/7fffff7g19/eg24/ecfffeeg16/efdg11/dg21/dfffffffeg29/",
  "cg15/dg149/6g19/efeffeffeg19/6g29/7g12/eeg21/7fff7fffff7f7fdfffffffff6fff6g145/eg12/ef",
  "ffff6ffdffeefeg25/eg69/dg13/efefff7g23/dfdg23/dfffffffffeg17/7g11/eg23/7g11/6g13/dg147",
  "/"]

/-- Packed bitset 7 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask7 : Nat := sunMask% [
  "g51/eg32/dg17/dg17/5fffff7ffeg33/edcg64/dg18/eg11/efffedg40/effffeg34/e7ffff7g18/dg17/",
  "dg12/eg10/7ffff7ffffff7efff7g166/eg70/67fffffffddfeg11/77g19/7ff77g85/7ffff7fffff7g22/",
  "7f7g17/7ff77g15/cffcffffffefcfecg18/cffdfeg11/eg37/dcg17/cffefffdffffffffdfffddg52/7df",
  "ffffeg31/eff6g21/efefffcffeffff7ffffffffcff5g15/cffcfffdfdefcffcg24/6ffffeg24/5ff777g2",
  "7/7ffefffff7fdfffffffff6de57ffffffcg14/eeg26/dffdfdg30/dg17/efeeg14/cffffcffffdcffffff",
  "efeeg167/dg26/7fffff7g29/5g17/ddg27/dg170/dg67/7f5fdff7ffff7g23/7f7ffff7g13/dddf5g14/d",
  "g11/dg21/5fd7ff7fffff7g23/dffffffff7ffffffffdfdg33/5df7g26/deg89/effefdeffefffffdfffff",
  "ffddff5g15/eg38/7g28/77ffff77g28/effeefffffff7fffffffffef65fffffcg18/cffffcg21/cfdg41/",
  "effffffccfefffffffffefeffffffffeffcfefffffffcfcg19/dfffdg29/dg11/dg56/dg36/eg37/66f7ff",
  "fff7ffeg23/7g30/efffff7ffff6ffffffff7g56/eg11/cg24/7ffefefffffffffcg11/ef6eg20/ef4ffff",
  "fff6g15/eg31/eg11/eg18/7ffffffefeg22/efff7ffff7fffeg10/eg20/eg11/eg24/6g10/eg16/7f7fff",
  "fffff7g23/77fffff7eg38/dffdfecg21/efdefd7g28/75ff7f7ffe6ffffffffddg17/ecg15/dffef5g149",
  "/eg16/eg25/7fdff4g11/eg20/dffffeeffefffffffcfffdg16/776fdfffffffff6fff67g149/5fffffffe",
  "fffefffffdeeefedg24/effffeg29/7g12/eefeg19/dg12/eeeef7g24/dg23/4fdfeg33/dfffffffeg31/6",
  "g12/dd7g146/"]

/-- Packed bitset 8 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask8 : Nat := sunMask% [
  "fffffdffffffefeeg16/eeg14/effefefffcfeg20/effeffdefffffffe5fc4ff5fd5fdg12/55d5ff7ffffd",
  "g31/5d5fffffffff6dfffffffffdfffff5ffffffffcg38/dff7ffffffffddfeffffffff54d5ff7fdffffff",
  "eg20/dffffff7dff7efffffeddg10/5eff75fdff7ffdg23/efffffdfffffffffcfcfff57fff7g18/6ffff6",
  "ffffff4fcff7g148/6ffffffffefefff7ff7ffffffffefeg23/4effffdg17/dfffffffff7f67f5ffcff55f",
  "57fdg11/dcfdg14/7ff77g32/5g11/5fffdg12/7ffff7g16/5g12/7fffffff5fff5ffffdfffffff75ff55g",
  "12/7fff5dg12/cfcfdcffffffefefeefdceg14/cffdfeffdccffffffeg15/dcffffecfffffffcfcffffddd",
  "ffedfecffffffffdccdeffdffffffeffcffcddffff66g25/6cg19/75ffff4cffeff6g25/6ef6fffdg13/cf",
  "ffffffffcff6ffff54fefffff7ff55fffffcffffffcfcffcffd57defcffcefc5fffffffff5fffcffffffff",
  "d5fcg21/dfff7f77fffffff4fe5ff77f777ddg10/e7f77e7fdfffffffff45e575ffff44ffffffdffdddfff",
  "7f7ffefcfefe4ffffffffcffeff4ff4f5fffcg24/eefffe4ffff7776ff6ff7fff77g12/4ff4fcefff54g17",
  "5/5fdf7fffffdf7fdfffffffff5fff57g10/dfffdg19/7f7fffff7ffffdffdffd5fdffdg17/7ffff5fffff",
  "f77fff7g148/ddffffffffdddfffffffdfdffff5fdffffffffd5fff5g10/5dg21/d5ff7df5ff7ff7fffdg2",
  "1/77fff7fffff7ffffff55ddf5ffffdfffffffffdffff7f7ffffdfdff5d7ffffffffd7ffff5fd7ffffffff",
  "7g20/7dfffdffff7f7ff7fdfff57dffffdffdg25/55f7dg13/dfffdfffffffdffffffdg50/cffffffffeg1",
  "6/dcffcfffffffdcffcfffffdffeffefddffdfffff7dg18/dffffff7fdg14/5ff5f5ffffff7ffdf7g16/77",
  "f7ff7fffffff7g23/ddfdff7fff7fffffff7ff5f5fffffcffffffdffdffffffffcffffcffdcffffffffeef",
  "efeffdcfdffddfdg25/efefffffffedfddffdffdfdeeg16/efdffcfefefffcdcg14/cfedfffffdffffffff",
  "ecg10/dffffffffdfffffffefffdg16/effeffffffffeffeeffdffffffffccg10/ccedfeeffffeg17/6fff",
  "ffffefedeg10/cffcfeffffffffdefef6dff667fff75f7g22/6fef64fffffffdfffff5df7f7ddffdffffff",
  "ffcfef67ffff6fffeef7cfe4fffff6g26/6g11/4fefffffeeffffccfffddg17/55fffdf7ffefefffff7fff",
  "5df7ffffecffffffff4d54g14/cd45ffffff7g13/7ff77g18/ddfff7dffdg10/ddg21/7dffff7g10/ddddg",
  "14/5fdd777fdg10/5df77g12/cfeffcf5f77fffcffcedg10/d5fff5fffffffff77cffcff6g15/7f7ffffff",
  "f7f7f64fc7g22/d7756fff7effffffc5cf7dfffffeffffffdfdffff5dff5ffcffeeccg15/efdefcffd6g25",
  "/6fff7fff7e6g13/7g12/cccefdg12/47e6f5g12/dfffddf7f7f7fffffffff7g14/5fd7f5fff7ff7g24/7d",
  "fdfffffff5fdfff55ff7fdfffdffffffff5d5f57fdf7g25/eeeg27/edffff7fdfffffff6g21/efffffdfef",
  "feefffefffff7dff7fefffefffffffefff6f6fdfffffffef7fff7fffffddg13/ddffdffefeeeffcfffffff",
  "fdffffdfffffffffccg22/dcefefefffeeeeeffffffffdfffeffeg10/efccffdffdfffefffdedcfffffd5g",
  "10/defff5f5cfefcdg14/eefcfffffffff76effeg17/efe6f7f7g10/efff77f7ffddffdfffffffcff4cfff",
  "fffffefeeff6e6f7g24/dfeg15/d7ffff4fdg11/dg22/6d6fffefeg14/cffeg14/6g12/cc6ffffff7fffff",
  "ffffecfff5d7fffffffff5c4fffffffff4g16/7fedg22/d77ff6e6ff7fd5ff75d57g15/eeff7fff7ffffef",
  "fffffff"]

/-- Packed bitset 9 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask9 : Nat := sunMask% [
  "fffffdffffffefeeg15/7eefffffffff7ffffeffefefffcfeg20/effeffdefffffffe5fc4ff5fd5fdg12/5",
  "5d5ff7fdffdg31/5d5fffffffff4dfffffffffdfffff5ffffffff4g38/dff7ffffffffddfeffffffff54d5",
  "ff7fdffffffeg20/dffffff5dff7efffffeddg10/5eff75fdff7ffdg23/efffffdfffffffffcfcfff57fff",
  "7g18/6ffff6ffffff4fcff7g148/6ffffffffefefff7ff7ffffffffcfcg23/4effffdg17/dfffffffff7f6",
  "7f5ffcff55f57fdg11/dcfdg14/7ff77g32/5g11/5fff5g12/7ffff7g16/5g12/7fffffff5ff75ffffdfff",
  "ffff75ff55g12/7fff55g12/cfcfdcffffffefefeefdceg14/cffdfeffdccffffffeg15/dcffffecffffff",
  "fcfcffffdddffcdfecffffffffdccdeffdffffffeffcffcddffff66g25/6cg17/df75ffff4cffeff6g25/6",
  "ef6fffdg13/cfffffffffcff6ffdf54fefffff7ff55fffffcffffffcfcffcffd575cfcffcefc5fffffffff",
  "5fff4ffffffffd57cg21/dfff7f77fffffff4fc5ff77f777ddg10/67f7767fdfffffffff45c575ffff44ff",
  "ffffdffdddfff5f7ffefcfefe4ffffffffcffeff4ff4f5fffcg24/eefffe4ffff7776ff6ff7fff77g12/4f",
  "f4fc6fff54g175/5fdf7fffffdf7fdfffffffff5fff57ffff7fffdfdfffdg19/7f7fffff7ffffdffdffd5f",
  "dffddg16/7ffff5ffffff77fff7g148/5dffffffffdddfffffffdfdffff5fdffffffffd5fff5fffffffffd",
  "5dg21/d5ff7df5ff7ff7fffdg21/77fff7fffff7ffffff55ddf5ffffdfffffffffdffff7f7ffffdfdff5d7",
  "ffffffffd5ffff5fd7fffff7ff7g20/7dfffdffff7f7ff7fdfff55dffffdffdg25/55f7dg13/dfffdfffff",
  "ffdffffffdg50/cffffffffeg16/dcffcfffffffdcffcfffffdffeffefddffdfffff75g18/dffffff5f5g1",
  "4/5ff5f5ffffff7ffdf7g16/77f7f77fffffff7g23/ddfdff7fff7fffffff5ff575fffffcffffffdffdfff",
  "fffffcffffcffdcffffffffeefefeffdcfdffddfdg25/efefffffffedfddffddfdfdeeg16/efdffcfefeff",
  "fcdcg14/cfedfffffdffffffffecg10/dffffffffdfffffffefffdg16/effeffffffffeffeeffdffffffff",
  "ccg10/ccedfeeffffeg17/6ffffffdefedeg10/cffcfeffffffffdefef6dff667fff75f7g22/6fef64ffff",
  "fffdfffff5df7f7ddffdffffffffcf6f67ffff6fffeef5cf647ffff6g26/6g11/4fefffffeeffffccfffdd",
  "g17/55fffd77ffefefffff7fff5df7ffdfecffffffff4d54g14/4d45ffffff7g13/7ff77g18/d5fff7dfdd",
  "g10/ddf7g19/7dffff7g10/ddddg14/5fdd777fdg10/5df77g12/cfcffcf5f77fffcffcedg10/d5fff5fff",
  "ffffff77cffcff6g15/777f7fffff7f7f64fc7g22/d7756fff76ffffffc5cf75fffff6ffffffdfdffff5df",
  "f5ffcffee4cg15/cfdefcffd6g25/6ffd7fff7e6ff5fffffdfdff7g12/cccefdg12/47e6f5g12/dfffddf7",
  "f7f7fffffffff7g14/5fd5f5fff7ff7g24/7df5fffffff5fdfff55ff7fddffdffffffff5d5f57fdf7g25/e",
  "eeg27/edffff7fdfffffff6g21/efffffdfeffeefff6fffff7dff7fefffefffffff6fff6f6fdfffffffef7",
  "fff7fffffddg13/ddffdffefeeeffcffffffffdffffdfffffffffccg22/dcefefefffeeeeefffffffddfff",
  "effeg10/cfccffdffdfffefffdcdcfffff55g10/defff5f5cfefcdg14/eefcfffffffff76effeg17/ef66f",
  "7f7g10/efff77f7ffddffdfffffff4ff4cffffffffefeeff6e6f7g24/dfcg15/d5ffff4fdg11/dg22/6d6f",
  "ffefeg14/cffeg14/6g12/4c6ffffff7fffffffffccfff5d5fffffffff5c4fffffffff4g16/7fcdg21/7d7",
  "7ff6e6ff7fd5ff75d57g15/e6ff7fff7ffffeffffffff"]

/-- Packed bitset 10 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask10 : Nat := sunMask% [
  "g32/eg15/eg31/eg15/7fffff7g60/7g11/7g25/eg105/7fff7eg23/7ffff7g26/eg15/efeffffffff7g23",
  "/7ffffff7feff7g148/7g10/effffff7g34/eg36/7fffffff7fff7g31/7fff7g32/7g28/7ffff7g41/7g60",
  "/efeffeffeeg14/effffeg11/eg32/eg12/eg36/66g25/6eg19/77fffffeffeff6g25/eef7g35/77g34/7g",
  "62/7ff7fffffff7fffff7fff77g30/77ffffffff76g42/6ffef7fffeg24/efffff6fffff776ffeff7fff77",
  "g22/76g175/7g11/7g16/7g36/7g45/7ffffff7g237/7fffff7g43/77fff7g31/7g16/7g11/7g35/7fffff",
  "7g36/7g196/7ffff7g11/7g72/7ffff7fffffeg23/eg55/efffffffffeg35/eg24/efeg65/eg11/effeg12",
  "/eg22/eg25/efeg17/eg17/eefffffff7g26/e6g13/7g35/7effffffffeg46/eeffffeg33/eg19/eeg26/e",
  "fefffffff7g13/7ff77g61/7g53/7ff7g13/effffef7ffffffeffeg32/eff6g29/effeg32/effffffefeff",
  "ffffffeg17/7fffffefeg16/effefefffeg35/eg13/7g30/e7fef7g60/7g41/7fff7g23/7g26/eeg33/7g3",
  "1/efffffffeffeefffffffff7fff7g31/7fff7g27/effefffeg23/eg24/effffefffeeffeg15/eg30/eg18",
  "/effffffefeg32/effeg35/eg40/eeg29/eg21/6g36/7feg20/eg31/eeg16/eefff7g11/7eeg26/7feg28/",
  "efeff7g47/"]

/-- Packed bitset 11 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask11 : Nat := sunMask% [
  "fffffdg26/eeg17/efefffefeg20/effeg12/7ff5ff7ff5fdg12/5fffff7ffffdg31/7dg10/7dg24/eg41/",
  "7g21/5dg44/7efffffedg11/5eff75ffff7g26/eg15/cfeffff7fff7g18/6ffff7ffffff7feff7g148/7g1",
  "7/7g34/6fffffdg17/dg11/67f5ffcff55f57fdg11/ddg16/7ff77g32/5g11/5g38/5g20/5fff5g12/75ff",
  "ddg32/cffcffffffefefeefdcg15/cffdfeg11/eg15/ddg13/cfcffffdfdffffffeffffffffddfdg13/cff",
  "dddffff66g26/dg19/77fffffefffff7g26/ef6fffdg31/54g10/57fffffdg15/77dffdffdffd5ffffffff",
  "f5fffdfffffffff7g23/dfff7f77fffffff5ff5ff77f777ddg11/7ffff7g11/7ff57fffff76g22/dfffe4g",
  "11/eff4ff4f5fffeg25/effff7ffff7776ff6ff7fff77g12/5ffffdffff74g175/7g11/7g11/dfff57g34/",
  "7f7g16/d5ffffdg17/7ffff5ffffff7g307/dffff7f7ffffdffff7f7g14/7ff7ffffffff7g32/7ff7fdfff",
  "77dffffdg31/7g26/dffffffdg76/dcg10/ddffdfffffdfffffffdfffdfffff7g26/7g19/5f5g28/77g37/",
  "dffffffff7g10/5f5fffffcg23/cfffdfffffffffefffefffcfdg41/efffdfffffdg25/efffffffffcg33/",
  "dg88/dg80/7ff7g26/77g13/7ff7g32/7fffffffffeg38/cfeg11/efffffdg29/efffffffffdfffffffeeg",
  "11/dg16/cdffffff7g13/7ff77g23/7g37/7g40/7g15/7g18/ef7f7fffffffefdg25/7fffffffeg27/7ff6",
  "ff7g26/6ffffeg17/effffffffdfffffdff5ffdffefcdg17/defcfff6g25/6fff7fffff6g13/7g30/6ff6f",
  "7g17/df7f7f7fffffffff7g16/d7fdffffff7g25/dg15/77ff7fdg12/7fffd7fff7g56/dffff7fdg29/eff",
  "fffdfffffefffefffff7dff7g19/6g11/7fff7ffffffdg14/dfffffefeeg17/dfffffffffeg23/ddefffff",
  "fffefeeffffffffdffffffeg19/dffffffffeddffffff7g11/efff7f5efefedg17/dfffffffff7feg25/7g",
  "12/eg41/eff7g24/dfeg16/7ffff4fdg11/dg22/7dg21/cg17/6g13/d7g16/effff7d7fffffffff5c4ffff",
  "fffff4g19/dg22/d7ffffe6fffffffff5d5g38/"]

/-- Packed bitset 12 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask12 : Nat := sunMask% [
  "g14/eg17/eg53/dg11/ddffdfdg21/7g37/ddfffffffffedg15/5g71/5edfff7g41/eg71/cg29/7ffff7ff",
  "ffff7feff7g148/6ffffffffeg17/efeg59/e7fffffffddg17/eg16/7fff7g61/7ffff7g29/7g24/7fff7g",
  "13/7fff7g15/cffcffffffefefeefddg15/cffdfeg11/eg15/ddg13/cfdffffdg18/cffeg12/cffdddffff",
  "66g26/dg19/75fffffeffeff6g25/eff6g27/cff6ffff55g10/57g14/cffcfffdfdefcffcffcdg25/eg28/",
  "7fffffffcffdg20/efffff7g11/4dedffffff54g26/ecg14/4ffcfdg34/5fffff77effeg20/6ffffcffff5",
  "4g177/dg11/dg14/7g14/dg19/7g18/ddg27/7g170/dg18/dg47/d5fffdf5fffff7fffdg21/7ffff7g12/5",
  "dddf5g48/5fdfffffffff7g37/dfffdfdg63/dffffffdg50/dg37/deffefffffdfffffffddffdg34/dg17/",
  "df5g28/77g46/7g10/df5fffffcg18/cffffcfffdg17/cfdg41/effffffdg23/effffcfffffffcfcg23/dg",
  "29/dg43/eeffdg20/defffeeg30/eg14/effefeg17/e6fffffff7g60/eg16/7ffe6fffff6g46/eg10/ddg2",
  "2/dffffefefffffffffddg16/edf6g14/edcfffffff7g114/7ffff7g35/effffffffcffeg32/dffeg30/ef",
  "dg23/df7dg12/efcffdg14/dfffffdffdffcffffcdg15/efdefdg29/7ffffffffeeg27/ecg15/4ffef5g17",
  "/dg32/dff5ffffff7g25/dfdfffffffffdfffddg21/57fff7g26/eeg33/7fdg35/dffffeeg10/dg20/7f6g",
  "11/7fff7g149/d5g11/efffdfdffefedg29/eg23/7g36/dg18/eeef7g24/dfeg21/4fdg35/dg39/6g13/df",
  "ffffff7fffffffffefffffdg10/ddcg64/ddfffddg17/eg21/"]

/-- Packed bitset 13 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask13 : Nat := sunMask% [
  "g32/eg66/dg286/eg32/7ffffffffeff7g148/6ffffffffefeg15/efeg108/7g66/7g104/effeg23/eg11/",
  "eg21/eg10/eg36/efffffeffffff66g25/eeg19/75fffffeffeffeg25/eef7g35/54g10/77g17/dfffffdf",
  "ffffffffdg25/dg28/7g10/dg48/44g20/efffffecg17/cf5g33/ecfffff77fffeg30/54g189/dg29/dg23",
  "9/dg17/dg25/dg28/5fffff7g48/7g160/dg116/effeg40/dg17/df5g95/cfffffffffdg13/cfffdg17/cf",
  "dfffffdg25/efeg19/dg25/efffffffeg16/edg35/dg40/effefffdg31/eg17/7fffffffefeg15/efeg17/",
  "e7g30/7ffffeg46/efffffe6fffff6g46/eg11/dg27/eg49/efffffff7g45/dg11/dg79/7g14/effefffff",
  "fffeg38/eg29/6ffeg41/ef7g24/dg27/efdg29/7ffffffffeg48/ef7g17/dg35/dg34/dg41/7g26/eeg73",
  "/effeg50/7g149/ddg10/defffffdffeffdg29/effeg35/eg34/efeefffeeg28/eg60/eg70/ecg16/ecg28",
  "/edg27/efffffffdg35/effffffff"]

/-- Packed bitset 14 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask14 : Nat := sunMask% [
  "d8afff552fffd8ff8f5fff0ffffffff02f0fdfff0ff8ff0f582fffd02ffff43f0f506f0f532f4f586f1f5f",
  "ff0fffffffd8afag19/5f2f0f702f0fdb3fff5f2f4f6a2fff440fffc88f8ff00f0f531f1fe26f2fcfff8ff",
  "fffff440f0f480fff55ff1ff0ff2fffffff519f1f4fff2f6f2fff550f2g13/6f2f2f440f0ff00f0f7f7fff",
  "4f4f2f484fff555fffc8df9f404f3f62ff0ff57f1fefff8fea6f0f404f0f404fff465f0f504f0ffffffff9",
  "5f1g13/444f6g13/626f2f624f0f406f2f535fff6f6f2ff91ffff59ffff99f9ffffffff71f1ff13f5fffff",
  "9ff9ff5ff11f1fff5ffff5ff1ff1fffff3ff1ff11f1g14/91f3g14/3ff3ff11f1ff1ff1ff75fffff1f1f48",
  "0fff4c4fffc9ff8f480f8ffffffffcffcf6fffafe92f8f480fff48ffff4c1f8fff8fcfffffff591fff4fff",
  "8ffa0f8f480fag13/6a2faf480f8f482f8fff3fff4f0f8f581fff571fffdf9f8f723fff5fff0ff4ff3f5ff",
  "f4ff93f0ff01f0ff11fffdd9f8f745f4fdfdfcf763f3f5fff0f501fff723f2g19/5f9f0fd11f0fffffff5f",
  "5f4fcccfffffffffcccfcfeccfdfcfcfcffcefcfcfffcfefefcfcccfcfcfcffffcffcfcccfcfcfcfcfdddf",
  "dfffffcfccffdfcccfeg13/eeefefcccfcfffffffdfdfffdfffcf4a2fff4cfffff8af8fffffff5b3f1ff83",
  "f0f5g11/482f0f482fff4c7f8f6a3f2fffffff493f1f4fff0f483f0f582f2g13/6a2f2f482f0fffffff5b3",
  "fff4f6f0f680fff540fffffffff400f2f622f2fef2f2fffffffea2f6fe00f3f5f0fff441f2f5d5f7fc30f2",
  "f404f3f4fff6ff00fff400f2g13/e26fff400f2f401fffffffff6f0f2fcfcfffdfdfffcfcfcfefffcfcfcf",
  "cfefefcfcfffffefefdfffcfcfcg11/cfcfcfffcfcfcfcfdfcfffdfcfcfcfefefeg13/efefefcfcfcfcfff",
  "ffdfdfffcfcfcff80ffff60ffff8affff00f0ffffffff02f0fffff0ff8af8ff15f1ffc8ffffc1f8ff00fff",
  "f74f4ff00f1fffff2ff08f0ff00f6g14/32f2ff54ffff88f8ff3ffffff4f0f480fff4f0fffc88f8fc00f0f",
  "6faf8ff02f8f4fff4ff93f5f400f0f400fff441f0fc40f8f531f1f400fff4fff0f401f0f408f6g13/e23f3",
  "fffffff410f0fd71fff4f3f0fc88ffffc8fffc88f8fc88f8fca8f8fe9ff8fcfff9fffffffc8af8fd88fffc",
  "f9f8fc9ffcfcb8f8ff88f9fffff8ff8afafc88feg14/affafd99fdfc9af8fdb9fffffffff481fff66afffc",
  "9ff9f400f1f535f1fe22f1f4fff1fff3f1f440f3f600fffffffff410f1f430f1fc44f5f4fff9f640f1f400",
  "g15/eaafbf622f3f580f1f5f5fff4f0fffff9fffdf9fffdf9f9fffffffff9f9fffbfbfffff9fffbf9fdf9f",
  "9fdf9fffdf9f9fffffbfdf9f9fdf9fffdfff9fdfdfbfdf9fbg17/bfdf9f9fffffffffbfffdf9f9fffffff5",
  "dg17/aff8ff9ff9fffffffeaff9f48ff8fffffff4cff8f4fffcf4bffff48ffffffff8f49ff8f48ffag13/6",
  "affafc8ff8f48ff8f5bffff4fff8fff2ffff40ffff88fcffffffff31f5ff02f4fffffdffa2f4ff00f4ff44",
  "g11/4f4ff30f6ff88fdfffff7ff11f4ff08f6g20/00f4ff02f4ff39fffff2f6f5f4fff762fffd88f8f500f",
  "8ffffffff03f0f5fff2ff8af0f500f2f510fffdc9f8f501f0f53ff0fd88f9f7fff3f500f2f54cf6g13/722",
  "faf58ff0f500f0f539fff5f2f0ff91fff7f3fffd99fff591fff5b1ffff93fffdffffff93ffffb1fff5f1ff",
  "f5d9fffffffff5b1fffd99fff5fffff591fff7b3g15/7b3fff591fff5d5fff5b1fffff1fff4d5fffcc5fff",
  "d99fffe89fdf7b3f7ffa3f6f4fff4fe8ffcf6f7f6f599fff5d1f5ff81f4f4b1f4f581f5f4fff4f485f4fc8",
  "9feg13/6b3f6f5f1f5fd89fcf5b1fff4f1f4ffaafffff3ffffbafaff22f2fff3f2fff2f2fffff2ffe6ffff",
  "33f3ffaaffff63ffff22f2ff3af3g11/2ffffffff22f2g14/23f2g14/33fffff2f2f482fff446fffffffff",
  "402f0f622f0fffffff6fff2fe92f0f402f0fc8efff663f2f402f2f433f0f402f1f7fff2fc8ef8f766f6g13",
  "/632f2f416f0f442f0f533fff4f2f0f593fff553fffddffdfdf3f1f533f1ff33f3fdfff1ffd7f5f513f3f5",
  "f3fff553f9f533f1f53bfffd57f5f5fff1fd17f1fd9bfbg13/733f3f513f1f51ff1fffffffff3f3f486fff",
  "464fffd8cfcf58ff0f424f0fe6ff4f4fff0fe87fff404f0f504fff4f5f2f404f0f434f0f616f1f4fff0fff",
  "4f0f604f6g13/626f2f4a4f8fcfffcfffffff5f4f0fdc8ffff40fffc89f8f401f0f426fffe42f3f4fff4fe",
  "aff0f400f0f622fff551f1f6f2f2f77af2f600f1f4fff2fc00f0f444f6g13/eaafaf480f4f511f9f53ffff",
  "6f0f0f480fff440fffffffff440f0f420f4fe02f4ffffffffb3f1f4c7f5f41ffff441f0f400fff474f0f40",
  "0f9f4fff1f480f0fc0ff2g13/622f6f633f2f444f0f531fff4f2f0fffffffccg10/4fff0f4aff0ff9ff0fc",
  "fff0fe8ff0f68ff0ffffffffdff1f6affff6bff2ff8ff1f4fff0f68ff0f78ff2g13/6aff2f48ffff49ff2f",
  "5fffff4fff1f4f0fff448fffe88f8f400f8ff22f8fe02fffffffaff8af9ffa2fef410fffffffffc8af8f47",
  "0f8fc88f9fcfffcfffffff401fag13/733fbf400f8f444fcfd31fff6f3faf6f2fff44ffffd88f8fffffff5",
  "39f1fe46f4f4fff4fe82f0ff35f5f484fff441f0f404f8f430f2f682f1fffff0f400f1f62ff2g13/622f2f",
  "ffffff400f2f531fffef8ffff8fffff40ffff9fffff00ffff20ffff02g10/9fffff00g10/5fffff00g10/1",
  "1g10/44ffff44g16/22ffff00ffff0fffff31fffff8fff"]

/-- Packed bitset 15 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask15 : Nat := sunMask% [
  "d8afff542fffd8ff8f5fff0ffffffff02f0f5fff0ff8ff0f502fff502ffff43f0f502f0f532f0f502f1f5f",
  "ff0fffffffd8afag19/5f2f0f502f0f533fff5f2f0f6a2fff440fffc88f8ff00f0f531f1fe22f2fcfff8ff",
  "fffff400f0f400fff55ff1ff0ff0fffffff511f1f4fff0f6f2fff400f2g13/6f2f2f400f0ff00f0f7f3fff",
  "4f0f0f484fff555fffc8cf8f404f0f42ff0ff17f1fcfff8fe86f0f404f0f404fff445f0f404f0ffffffff1",
  "5f1g13/444f6g13/626f2f404f0f404f0f535fff6f6f2ff91ffff51ffff99f9ffffffff31f1ff13f1fffff",
  "9ff9ff1ff11f1fff1ffff5ff1ff1fffff3ff1ff11f1g14/11f3g14/3ff3ff11f1ff1ff1ff31fffff1f1f48",
  "0fff4c0fffc8ff8f480f8fffffffecffcf6fffafe82f8f480fff48ffff4c1f8fff8f8fffffff591fff4fff",
  "8ff80f8f480fag13/6a2faf480f8f480f8f7f3fff4f0f8f581fff551fffdf9f8f723fff5fff0ff0ff0f5ff",
  "f4ff83f0ff01f0ff11fffdc9f8f501f0fdfdfcf723f3f5fff0f501fff723f2g19/5f1f0f501f0fffffff5f",
  "5f4fcccfffffffffcccfcfcccfcfcfcfcfecefcfcfffcfefefcfcccfcfcfcffffcdfcfcccfcfcfcfcfdddf",
  "dfffffcfccffcfcccfeg13/eeefefcccfcfffffffdfdfffcfffcf482fff4cfffff8af8fffffff5b3f1ff82",
  "f0f5g11/482f0f482fff4c3f0f6a2f2fffffff482f1f4fff0f482f0f482f2g13/6a2f2f482f0fffffff5b3",
  "fff4f2f0f480fff440fffffffff400f2f622f2fef2f2fffffffea2f2f400f2f4f0fff441f2f555f7f430f2",
  "f400f3f4fff2ff00fff400f2g13/622fff400f2f400fffffffff4f0f2fcfcfffdfdfffcfcfcfcfffcfcfcf",
  "cfefefcfcfffffefefcfffcfcfcg11/cfcfcfffcfcfcfcfdfcfffcfcfcfcfefefeg13/efefefcfcfcfcfff",
  "ffdfdfffcfcfcff80ffff40ffff88ffff00f0ffffffff02f0fffff0ff8af8ff11f1ff88ffff41f0ff00fff",
  "f74f4ff00f1fffff0ff00f0ff00f2g14/22f2ff44ffff88f8ff3ffffff0f0f480fff4f0fffc88f8f400f0f",
  "4f0f0fe02f0f4fff4ff93f1f400f0f400fff441f0f400f0f531f1f400fff4fff0f400f0f400f2g13/622f2",
  "fffffff400f0f531fff4f0f0fc88ffffc8fffc88f8fc88f8fca8f8fe8ff8fcfff8fffffffc88f8fc88fffc",
  "f9f8fc8ff8fcb8f8ff88f9fffff8ff88f8fc88fag13/eaffafd99f9fc88f8fdb9fffffffff480fff662fff",
  "c8ff9f400f1f531f1fe02f1f4fff1fff3f1f400f1f400fffffffff400f1f430f1f444f5f4fff1f400f1f40",
  "0g15/eaafbf622f3f400f1f5f1fff4f0fffdf9fffdf9fffdf9f9fffffffdf9f9fffbf9fffff9fffbf9fdf9",
  "f9fdf9fffdf9f9fffffbfdf9f9fdf9fffdfff9fdf9f9fdf9fbg17/bfdf9f9fffffffffbfffdf9f9fffffff",
  "5dg17/aff8ff9ff9fffffffe8ff8f48ff8fffffff4cff8f4fff8f4bffff48ffffffff8f48ff8f48ffag13/",
  "6affafc8ff8f48ff8f5bffff4fff8fff2ffff40ffff88fcffffffff31f5ff02f4fffffcff82f4ff00f4ff4",
  "4g11/4f4ff30f4ff88fdfffff7ff00f4ff00f6g20/00f4ff00f4ff31fffff2f6f5f0fff762fffd88f8f500",
  "f0ffffffff02f0f5fff0ff82f0f500f0f500fffdc9f8f500f0f53ff0fd88f9f7fff3f500f0f544f6g13/72",
  "2f2f50ff0f500f0f531fff5f0f0ff91fff7f3fffd99fff591fff5b1ffff93fffdffffff93ffff91fff5f1f",
  "ff5d1fffffffff5b1fffd99fff5fffff591fff7b3g15/7b3fff591fff5d5fff5b1fffff1fff4c5fff4c1ff",
  "fd99fffc89fcf7b3f7ffa3f6f4fff4fe8ff4f6f7f6f591fff5d1f5ff81f4f4b1f4f481f5f4fff4f481f4fc",
  "89feg13/6a3f6f5f1f5fc89fcf5b1fff4f1f4ffa2ffff73ffffaafaff22f2fff2f2fff2f2fffff2ffe6fff",
  "f33f3ffaaffff63ffff22f2ff32f2g11/2ffffffff22f2g14/22f2g14/33fffff2f2f482fff446ffffffff",
  "f402f0f422f0fffffff6fff2fe82f0f402f0fc8afff663f2f402f0f432f0f402f1f6fff2fc8af8f666f6g1",
  "3/622f2f402f0f402f0f533fff4f2f0f593fff553fffddffdf5f3f1f533f1ff33f3f5fff1ffd7f5f513f1f",
  "5f3fff553f1f513f1f533fff557f5f5fff1f513f1fd9bfbg13/733f3f513f1f51ff1fffffffff3f3f484ff",
  "f444fffc8cf8f40ff0f424f0fe4ff4f4fff0fe86fff404f0f404fff4f5f0f404f0f434f0f404f1f4fff0ff",
  "f4f0f404f2g13/626f2f404f0fcfffcfffffff4f4f0fc88ffff40fffc88f8f400f0f420fffe02f0f4fff0f",
  "e8ff0f400f0f622fff551f1f6f2f2f632f2f400f1f4fff0f400f0f444f6g13/eaafaf400f0f511f1f53fff",
  "f4f0f0f480fff440fffffffff400f0f420f0fe02f0ffffffff93f1f444f4f40ffff441f0f400fff430f0f4",
  "00f1f4fff0f400f0f40ff2g13/622f2f622f2f400f0f531fff4f0f0fffffff4cg10/4fff0f4aff0ff8ff0f",
  "4fff0fe8ff0f48ff0ffffffffdff1f6affff6bff2ff8ff1f4fff0f48ff0f48ff2g13/6aff2f48ffff48ff0",
  "f5bffff4fff0f4f0fff440fffc88f8f400f8ff20f8fe02fffffffaff8af8ff22faf400fffffffffc88f8f4",
  "30f8fc88f9f4fff8fffffff400fag13/733fbf400f8f444fcf531fff6f2faf6f2fff44ffffc88f8fffffff",
  "531f1fe46f4f4fff0fe82f0ff11f1f400fff441f0f400f0f430f0f400f1fffff0f400f0f62ff2g13/622f2",
  "fffffff400f0f531fffcf8ffff8fffff40ffff8fffff00ffff20ffff02g10/8fffff00g10/4fffff00g10/",
  "11g10/44ffff00g16/22ffff00ffff0fffff31fffff8fff"]

/-- Packed bitset 16 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask16 : Nat := sunMask% [
  "dg11/ddffffdfffcffffffffeffffdfffdffeffeg17/cfffffffdfffffddg40/dfffcffeffeg25/efeffff",
  "77ffff77fffeeffffeg17/ef6g10/6g46/efffffff7ffffeeg15/dg11/ddffffddfffff7g14/dg14/5ffff",
  "ffffdg14/dg35/7ffffffffdg165/cg10/dffeffecfeg32/cffffffdfdg27/dfdg29/cffcefcg157/dfeff",
  "fffffffecefefeeeg10/eefffcfffcg13/cfdfffffffcffccfffdfdfffdddfffffffffdfffdg19/eefffff",
  "fcfcg17/cfffeg10/deg41/eg34/dg54/eg16/effeff66fefffeg11/6fefffffffffeg11/7ffff77ffff7g",
  "12/7fffff7g16/effffff6feg17/eg15/dfffefffcfcfcfefffefffcfffffefefffffffffdg23/dfdfffff",
  "ffffdfdfdg25/dfcg17/dg304/ddffffddfffdfdg13/dg13/dfdfffdfdfdffdg52/dfffdfffffdg25/ddg1",
  "8/eg11/7g10/45g15/d75fffd55g10/5ffdfff7g15/eeffffef6ffffeeg11/dfffffdg23/dg13/dg15/dff",
  "fdfdg11/dfffdfdfffffffffdfdg29/dfdg15/dg45/eeg16/dfffcfffffffdg41/eeg11/cffcg11/cfff6g",
  "10/dcg17/efffffffdfff6g10/54g11/cffff77ffffddg11/5fdg27/cg23/7g53/7g10/77ffff7g17/7g23",
  "/7g30/dg11/dffffd5fffffdg17/7g29/5ffffdg18/7g23/5g17/dfffdg12/dfffffcg11/effffdfffdffe",
  "ffefffffffdg23/ddg10/dfffdg25/dfffdfffffcg15/eg16/66fefff7feg11/effe6g10/eeg10/eeg29/7",
  "g16/6g26/efdfeg15/cdefcfeg11/efffefefffefffffffceefffef7fffffffffdfffffd5g10/dfffdfff7",
  "g15/e7ffffdf7ffffceg13/cg145/dfeg15/dcffffdfcfefefffffffffeg13/decfffdfdffffcdfffdfdg4",
  "0/eg24/dfcg145/df5g17/4fcfe66fefeeeg21/c5ffffcf5fcffffffff7ffffd55g33/e7ffffef7feffddg",
  "161/4g10/cdffff64fffff7feffeeg22/7g11/ceg10/ddg17/7g16/7g11/ccfcg11/efff6g10/effefffff",
  "fff7g10/efffefffefefffffffee6fffefffeff66g11/7g10/77g21/e6g11/eeg159/"]

/-- Packed bitset 17 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask17 : Nat := sunMask% [
  "g156/efefffff7fffff7fffeg23/ef7g10/eg46/efffffff7ffffeeg33/ddfffff7g14/dg14/5g68/dg165",
  "/eg13/effeffeg32/eg71/eefeg157/dfeg28/eefffcfffcg13/cfdfffffffeffcffffdg17/dfffdg19/ef",
  "ffffffcfcg17/cfffeg88/dg71/effefff7g17/7feg21/7fffff7g47/7g19/eg15/dfffffffcfefdfffffe",
  "fffefffffefeg47/dg29/cg17/dg304/dg46/dffffffdg88/ddg18/eg11/7g27/df5g19/dg19/efffffef6",
  "fffffeg41/dg13/dg19/dfdg29/dg29/dfdg15/dg45/eeg28/dg41/eg12/eg14/cfff6g29/efffffffdg14",
  "/d7g11/eg53/eg23/7g53/7g10/77g77/dg17/7fffffdg47/7g47/5g17/dg16/dfffffcg11/effffffffdf",
  "feffefffffffdg35/dfffdg25/dfffdg21/eg16/67fffff7g16/e6g22/eg76/dfeg19/efeg17/eg17/ef7f",
  "ffffffffdg17/dg29/df7ffffdg14/eg145/dg17/dcffffffdfeg25/dedfffdfdfffffdfffdfdg65/dfcg1",
  "47/5g17/5g34/5ffffdf5g65/dg161/5g11/dffff65fffff7feffeeg22/7g11/eeg59/dg13/efff6g13/ef",
  "fffffff7g14/efffefeffffffffeffffffffeff67g58/eeg159/"]

/-- Packed bitset 18 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask18 : Nat := sunMask% [
  "g22/eg20/effeg17/eg91/efefffff7ffff77fffeeg22/ef7g10/6g46/efffffff7fffffeg33/dffffff7g",
  "14/dg14/5ffffffffdg59/dg165/eg13/effeffeg32/eg72/efeg157/dfeg16/eg11/eefffdg17/cg12/cc",
  "fffdfdg15/dg23/eeffffffcfcg17/cg92/dg71/effeff67g17/7feg21/7ffff77g17/7g22/effffff7g19",
  "/eg15/dfffffffdfdfdfffffefffdfffffffeg45/dfdfdg27/cg17/dg304/ddfffffdfffffdg33/dfdffff",
  "dg88/ddg18/eg11/7g10/dg16/d75g16/7ffdg19/efffffff6g17/dfffffdg23/dg13/dg19/dfdg11/dg15",
  "/dfdg29/dfdg62/eg16/dfffcfffffffdg42/eg14/cg11/cfff6g11/eg17/efffffffdfffeg10/57g11/eg",
  "53/eg23/7g53/7g11/7g219/dg18/eg11/effffffffdffeffefffffffdg35/dg33/dg21/eg16/67g22/e6g",
  "22/eeg46/eg30/eg19/eg23/effffffffeffffef7g51/efffffff7fffffeg13/eg145/dfeg15/deffffdfc",
  "feg25/deffffdfdfffffdfffdfdg40/eg26/cg145/df5g17/5ffff77g28/7ffffdf5g10/7g54/dg161/5g1",
  "0/edffff65fffff7feffeg35/eeg59/dfeg11/efff6g13/effffffff7g18/efefffffffefffffefffeff76",
  "g22/7g22/eg13/eg159/"]

/-- Packed bitset 19 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask19 : Nat := sunMask% [
  "dfffff7g15/4ffffffff5g11/dff4fffffffd5ffffffffdff5ffff57ff5f7fffffdfff5g35/df7fffdg14/",
  "eeg11/effff6effff7fffff6eg16/4fffffcg11/4g54/efffffeg27/ccfffffeff7fe6ff7ff5g11/eff4ff",
  "ffffff4ffff4fff4ff4g56/4g17/6g146/ccfff6fffffcdfffffecfcffffffffcg11/dffdf7ddffffcffff",
  "cfdfcg13/7g13/efcg19/6fefefffffcfcfefdfffffffffcfcg145/ccefffffffffeceffffeefffcfdfeff",
  "ceg15/ccdfeg11/cffccfffdfdfdg45/cfcg17/cffeefff7ffffffceg13/5ffdg16/7dff7f7fffff7fffff",
  "feg16/7fff7f7cff4g19/7eef6fffef5g17/7f6ccfff7g12/eff6fe6ef7fefeg10/eef6fffffff5g12/ddf",
  "fff7df6fffff7ffffffff4eg21/eeefffffcf6f5fdg11/cf6fcfcg19/dfffdfdfefeg11/efffffdfffcg19",
  "/dfcg11/dfcfefcg27/cfffeg13/cg16/dfffff7ff7ffffffff5g11/dffdff5ff7ffdg11/5fffff7ff5fff",
  "ff7fffff7ff5ff5g47/5ffccfff6fffffcfcffff6cf6fffefeff7g11/dff5f66ff6ff4g11/4efff77ff5f7",
  "fffff7fff7f56ffcg19/eeff7fffffffdfdfdg11/5fdccg10/ddffffecfcfcecfdfedg16/ccffefddffffc",
  "fdfcffdffffcfdfeg41/efffffdfcfefdg13/6fffff6fffffcdg16/efeg13/7f4ddf7f6dg11/dcfff4fdf5",
  "fffff7f5fffdf6dff5g19/efefffffefffffffdfffffffffcfffffdfffffffffdg13/dg19/dfdfdfffdfff",
  "ffdfdfdfffffffdfdfdfffffffdfffffdg31/dfdg17/dg26/effcffdg14/dfdg11/dfffcfffffffdg15/dg",
  "26/effefffffcfffffdg11/dfffeg10/ceg13/dff4eg13/5ff5fffffcg12/effff7ff6g11/7ff5ffcg27/e",
  "fefffeg11/ef6f7g18/7g26/7fffffff77g11/7ffff77g10/7fff7f77ff7g19/7fffffffff7g25/7ffffff",
  "dg17/dg11/dg10/5fffff5g29/7g23/7g29/4fdfffefffffdffffffedfdfffff7ffeg11/effefefff6f5ff",
  "fff5fdf5fffffffffdf4fffff7f5fff5f4eff6g19/6fffefffdf5fffffdfffffffffdf4ffeeg11/effff6e",
  "f6fffff7fffeg10/eeg10/eg11/eefffffff7g11/7g26/effeg21/efefeeeg19/eff7ff7g17/6feeffefee",
  "ffffefff6fffffffefffeg11/7ffeffeg19/efef6fffff6fefeg13/6g145/cdeg19/cfdecfcfeeg11/dfff",
  "fccdfefdeffffdfdffffccfffcfdfcfffffffdfffdfffefeg19/eeefefffcfcg17/cg145/4ccfff7g12/ee",
  "feff6ef6ff4eg13/5f4cffffd5ffffffdf4ffffffff7df6f7fffff5fff5f6eg22/7fff7fffff7f5fdg13/4",
  "g145/efefff6fffffecdffff6ffcff6efcfecg11/dffdfffffffeg12/cefffcfdfcg37/7fffffffdfdg19/",
  "6fefffffffffddcfffffffffd7df5g17/4ff7dfff4dffff4fdffff5cfff4fffef7fff7fffffdf45ef5g19/",
  "6fef6fffffff4fcg11/cg147/"]

/-- Packed bitset 20 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask20 : Nat := sunMask% [
  "g22/eg140/7g11/eg23/eg100/ddg50/dg59/dg164/cdg10/dfffffecfcg32/cffffffdfcg29/dg29/cfff",
  "efdg157/dcg10/eceffffeefffcfffeffeeg31/cffccfffdfdg47/cfcg17/cg92/dg53/edg16/effefe6ef",
  "ffefeg10/eefefffffffdg12/ddffff7dg16/dg22/eeffffffcfefffdg11/efeg23/dfffdfffffeg11/eg2",
  "9/dg15/dfffdg27/cg17/cg148/eg10/cfeffffeffffffeg28/eg11/eg22/dg23/eg42/ddfffffdfffdfdg",
  "27/dfffffffdffffdg56/dfffffdg25/ddg16/efeg22/dg16/dfdg16/dffdg19/efffffffeg17/cfffffdg",
  "23/dg47/dg15/dg31/dfdg83/cfffffffdg42/eg14/dg11/dg15/eg17/eg22/dg12/eg25/dg27/eg17/eg5",
  "8/7g11/7fffff7g17/7g106/dg108/eg11/eg11/effeg116/6efefffffffffeg10/eeg10/eg11/eeg46/eg",
  "24/efeg26/7g28/eeffffeg53/eg13/eg159/ddg22/dfcfeg25/deffffffdffffcdfffdfdg40/eg26/cg14",
  "5/dddg22/7g29/5ffffffdfdffffffff7g54/dg172/cdffff6ffcfffefeg38/eeg100/7g20/efffffffeff",
  "fffeffffff7g23/7g22/eg13/eg159/"]

/-- Packed bitset 21 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask21 : Nat := sunMask% [
  "g72/77ffff7g84/6g11/6g17/efffffeg100/dffffffeffffeffffff7g32/dff6g56/dg164/cg17/effeff",
  "ffffffeg23/eg38/eg23/efffffcfffffdg11/eg146/cg10/efeffffeefffcfdfeffeeg15/ceg14/cffeff",
  "ffdfffdg45/cfdg17/dg55/7fffff7ffffffeg23/eg22/7fefffffeg21/7dg22/e6efffefeg10/eeffffff",
  "fff7g12/dg23/6eg21/eeffffffefffffdg11/eg25/dfffdfffefeg11/eg31/dg11/dfefefeg27/cg17/cg",
  "148/dg10/dfdfffffdg10/7g23/7g11/5ffff77g10/7fffff77g36/dg29/dfffffdfdfdfdg35/dfdffdfff",
  "fdg51/dg189/dg21/dg23/dfffdg45/dfdg67/dg15/cfffffffdg15/dg26/effefffffcfffffdg11/dg14/",
  "eeg16/6eg22/eg66/efffffeg11/efeg199/7fffff7g29/7g23/7g29/7g18/eg11/eg11/effefffffff7ff",
  "fff7g29/7g23/7fffeg44/eefefffffffffeg10/eeg10/eg11/eg47/effeg21/efeg50/efffffeg35/eg24",
  "/eg11/eg159/cdg22/decfffeeg16/cefffffeffffffdffffcffffdg11/dfffffffeg29/cg165/4cg18/ef",
  "effeffeffeg16/ceg14/eg13/7fffffdfffdfeeg22/7g13/dg13/eg145/efffffefffffeefffff6ffcfffe",
  "fefeg23/eg21/dg37/7fffffffffdg19/7g23/d7g20/efffffff6fffff6ffffff7g10/7fffffffffdfe7g2",
  "2/6fffefffffffeg161/"]

/-- Packed bitset 22 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask22 : Nat := sunMask% [
  "g150/20f2012f2605fcee8920722f22a6f3g12/667e45203a4f2f2203666f777476f72f2205f133112f222",
  "1g12/6476ff62f327af2201afaabbf46755ff2a2733f33f31fb9511f715f1ffff11f3f577f7f713f31533f",
  "337fbf31f33f75dfff31775ffd555f3959fff9d11fb5511f315g24/9ff315fffbfff5f755fff3155557ff4",
  "4f64544464fffc6454ff66566e6f7cececd76f667dfdecd46d6454f46c7ffffff5456d56ff645777ff744f",
  "64g13/44467f66f667cfc645cfceddf44655fff6c5f0020ff4ff4ff11605f04601f15f31f2a6f3fe0209f3",
  "73b3f31311f09261ff0f03fffffff83281ff02fdf51315f0020g15/466fffff67ff0f01ff8a99f11611fff",
  "22100320f0ff3010f0605f0460111d33122a6fb02020122f2270212210092c50f0303644f55ffffff4ff64",
  "5111b1f010f01g12/4f466fffffff8f02498f8f99f1fff1ff46cd00860f22f623fffffff0660100562122a",
  "6f3022701236633021601889ecfff07f7644f551317df1f1715f11ff30f0611g12/6666ff66ff67ff8f01f",
  "ffffff11711ff8e892802ff24f6f1g12/3152f1f3b7f32203f12fe2f32232f12f92f72f42f3644ff5fffff",
  "f2f02ff3333f320f2f1g12/e66fffeff2f3af02f1afaffff406f3ff0af120f20f32f237000607f8f605227",
  "22723a7f703020f226227ffffff001ff51f1317e54f55f21ac56f464fffffff440205g12/6c466f62f62f8",
  "f8a8daf8a9df0071fff2f274f46ff44f6c5f44e45f546454456656ee6f74646456fe6f757575d4456454f5",
  "64f64ef55dcdecd4f464f755755444645g12/44566fffffffcf4645fffffff46f57ff46g146/aa8aff22ff",
  "ff6f06fdfafff9fad2ff22a6ff2242f93373fb3353f92212f9fffffff65ffd33f2f9af42fd3313f9220af9",
  "g12/6646ff63f2fbaf22f9bf8af9f606f9ff02f94446cf64f6c76456c7f446c74456f766f6f74e46c7666e",
  "ef6676e74456c7cfcecf64ffd754d6f7ffffff5557f7f4eec7g12/4446ff6ff6e7dff7c7cfcedff546d7g1",
  "2/42fa0500fe25fffffff4fe6f2faef7020a85226a27065a05a89fcdffffff64cf5d101f85cf4e45111b15",
  "000a95g12/445e6f62fa2faf2af7fffffff01f15ff0e15f0030ff2f22f400605ffffff44526162b6f3fa8a",
  "89ffffff4212014092414f0233644f555113915f1315555755400201g12/e6666f62f2a3ef0201efaabbf1",
  "179fff020bfffa8f18f601fc56f5ffffff2a72233bb7f30a02092a62334e5655ffffff9f02036c4f551912",
  "810f024519fb110f02g14/6e66ff6af2238f02098ffa99f80e55ff4645fa622f48f2010866f5f86601087a",
  "2f2ae6f3aaef892a62232b720f487a410f62036fef551f76816f6645197b1f197311g12/6e66ffffffff8f",
  "eaf9afeabff8f651ffea89f0120f90faf1041607f27623ffffff2fb6f322362333f3338a9b890012410f1a",
  "03ecdfdd10f2c98fdb8d311315001f01g12/6556ff62f2678f1205cfdeddf01611ff32218cea9f22f2050f",
  "fe05f5664f00f2252aa6f79afa8d22622702324704fa450f2207f46f5f1533952f2205113315202205g12/",
  "4566ff62f6a79f3b158fabfdf466d5ff2205414afff2ff41404645f0460111537132e7f3ffca892262a387",
  "5601115351ff42f3f66f7710528f8f4207d5575500424g13/44466f62f2a39f53118fdf99f0461fff4201f",
  "1220ff0f209f02e0df06e0ff07229f6a6fbf22f09f6666ff23619f03269ffa20bfcefddf83299fff20dfb3",
  "319g19/4666ff6f2afffffffffaffbf13719ff22090f0a2f22fa23fffffff9feab11fb3322aef3024a2f26",
  "6a23821a23001a632f2b23ffffff101aab1f0b6f575f77104a23g12/664eef66fe6fdf1b338f8afbf99fbb",
  "ff1a2320020f20f201200645f0f6032ff22126a6f32202012262f32252012292412f4203ecefddf89a892f",
  "0f0f311351300209g12/65ff6fe2f223ef02f9afca99f026f1ff02018caf8fcefecdfe8efdfccef98cdfad",
  "bfbffbaeaaabffffff8e9a898cdac99f9a8beccfdf9c9afbefaaaf9dfb999e8aa9g12/ccceffeefaabg13/",
  "d9f99ff9aa9g144/14420f10f201fffffff0460310522532a6f31a4209326a23121601111f511f1283ffff",
  "fff67ff71f030557575d500a01g12/5446ff72f2339f02019f9a99f00f11ff02010f0e4f44fe450f1ef5f8",
  "4e41505a6122aef3020af1aaebeb821a49101a55ffffff664fff141ac30f0a45551b51204f41g12/e64eff",
  "62fa638ffbf1bf9bd9f44e55ff8aed44465f44f645444f47f44645ff56656ee7f746466d6666674f5f4546",
  "7e45ff5757646f5fdcfecd4f4645f75755fccecdg18/e7f667dff6c5cfceddf44655ff46456666ff46f645",
  "6666e7ff6f4544f6656fe6f7c666456f6667f67645ccfecd6f6667757f55fcf6c56f6667f57755c46655g1",
  "2/44766f66f767dff64dcfeeddf46657ffffddg144/"]

/-- Packed bitset 23 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask23 : Nat := sunMask% [
  "g150/20f2012f2605f8ee8920722f22a6f3g12/66764520324f2f2203666f777476f52f22053133112f220",
  "1g12/6466ff62f223af2201afaabbf46655ff222333f33f11f31511f715f1f7ff11f3f577f7f713f31533f",
  "337f3f31f11f355fff31775ff5511f3959ffb9d11f31511f315g24/9ff315bffbbff5f755fff3155557ff4",
  "4f64544464fff46454f566566e6f7cececd666667cedecd4456454f4647ffffff5456c54ff64577777744f",
  "64g13/44466f66f667cf4645cfceddf44655fff645f0020ff4f64ff00605f04601f15331f2a6f3f20201f3",
  "7333f31311f01241ff0f03fffffff01281ff02f5f11311f0020g15/466ff6ff67ff0f01ff8a99f00611fff",
  "20100020f0ff2010f0605f0460111533122a6f30202012262230212010012410f0203644f55ffffff4ff64",
  "511131f000f01g12/4f466fffffff8f02018f8f99f1f7f1ff464500060f22f623fffffff0460100562122a",
  "6f3020601226623021601889ecfff06f3644f5511179f1f1715f117f10f0601g12/6666ff66ff67ff0f01f",
  "ffffff11711ff8e892002ff20f2f1g12/2052f133b7f32202f12f62f32212f12f12f12f02f3644ff5fffff",
  "f2f02ff3333f320f2f1g12/666fff6ff2f3af02f1afaffbf006f1ff02f100f20f22f227000605f0f605227",
  "22722a6f702020f226227ffffff001ff51f1317644f55f012854f464fffffff000205g12/44466f62f2278",
  "f8a8d8f8a9df0061fff2f274f46ff44f645f44645f4464544566566e6f74646456666f75757554456454f4",
  "647644f55dcdecd4f464f555755444645g12/44466fffffffcf4645fffffff44f55ff46g146/aa8aff22ff",
  "ff2f06fdfacef9f252ff22a6fb2202f93373fb3313f92212f9ffffff664ffd32f2f92f02fd3313f92202f9",
  "g12/6646ff62f2fbaf02f9af8af9f206f9ff02f94446cf44f6c74446c7f446c74456e766e6f74646c76666",
  "e76676e74456c7cfcecf64ffd75456f7ffffff5557d7f446c7g12/4446ef66f6e7cff6c7cfcedff446d7g1",
  "2/00fa0500fe05fffffff45e6f2faef7020a05226a27021a05889acdffffff644f55101a854f4e45111b15",
  "000a05g12/444e6f62fa27af2af7fffffff00e15ff0a05f0020f62f22f400605ffffff40522162a6f3ca8a",
  "89ffffff4212014012414f0203644f555113915f1315555755400201g12/66666f62f223cf0201efaabbf1",
  "171fff0201fffa8f08f201fc46f5ffffff2a72233bb7f30a02012a62234e5645ffffff0f02036c4f551812",
  "810f020519f3110f02g14/6e66ff6af2238f02018ffa99f80611ff4645fa622f08f2010866f5f866010872",
  "2f2ae6f38aea892a62230a720f0872410f62036c6f551f72814f664519731f197311g12/6e66ffffffff8f",
  "eaf9afeabbf86611ffea89f0120f00f2f1001605f27623ffffff2fb6f32232233373338a9a890012410f12",
  "03ecdfdd10f2818f9a8d111311001f01g12/4456ff62f2238f1201cfdeddf01611ff120188aa8f00f2050f",
  "f605f4664f00722522a6f78aaa8d2262270232050032450f2207646f5f1133950f2205113315002205g12/",
  "4466ff62f2279f33158faafdf46655ff22050042fff0ff01004605f0460111533122e6f3faca8922622302",
  "5201115351ff42f3666f7710528f0f420555575500420g13/44466f62f2239f53118fcf99f0461fff4201f",
  "0220ff0f209f0260df0660ff07229f2a6fbf22f09f6666ff23209f03249ff220bfcefddf03289fff20df13",
  "319g19/4666ff2f22bffffffffafbbf13719ff22090f0a2f22fa23fffffff8ceab115b3322aef3020a2f22",
  "6a23021a23001a632f2a23ffffff101aa30f0a27555f77000a23g12/444e6f66fe679f1b338f8abbf99fbb",
  "ff0a2320020f20f201200605f0f6012f522122a6f32202012262f32212012012412f0203eccfddb89a892f",
  "0f0f311311200201g12/64ff6f62f223af02f1af8a99f006f1ff02018c8a8fccfecdfc8efdfccef98cdaa9",
  "bfbffbaeaaabffffff8e9a898c9ac98f8a8beccfdd9c9af9afaaaf9d9b998c8a89g12/ccceefeefaabg13/",
  "d9f99ff8a89g144/10020f10f201fffffff0460110522132a6f31202013262231212011113511f0203ffff",
  "ff7676e71f0205555755100201g12/5446ff72f2239f02019f8a99f00f11ff02010f0a4f44fe450f0ef5f0",
  "4e41005a6122aef3020af1aaeaeb021a41001a41ffffff644fff101ac10f0a45111b51000f41g12/444eff",
  "62fa638ffaf19f9bd9f44e55ff8ac944464f44f645444645f44645ff566566e6f746464566666746564544",
  "56455f5757644f5fdcdecd4f4645555755cccecdg18/66f667cff645cfceddf44655ff46456666ff44f645",
  "666667ff664544766566e6f7466645666667f67645ccfecd6f6667757f555476c56f6667557755446645g1",
  "2/44666f66f667cf6645cfeeddf46655ffffddg144/"]

/-- Packed bitset 24 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask24 : Nat := sunMask% [
  "g150/20f2012f2605fcee8920722f22a6f3g12/667e45203a4f2f2203666f777476f72f2205f133112f222",
  "1g12/6476ff62f327af2201afaabbf46755ff2a2733f33f31fb9511f715f1ffff11f3f577f7f713f31533f",
  "337f3f31f33f75dfff31775ffd555f3959fff9d11fb5511f315g24/9ff315fffbfff5f755fff3155557ff4",
  "4f64544464fff46454ff66566e6f7cececd76f667dfdecd46d6454f46c7ffffff5456d56ff645777ff744f",
  "64g13/44467f66f667cfc645cfceddf44655fff6c5f0020ff4ff4ff11605f04601f15f31f2a6f3f60209f3",
  "73b3f31311f09261ff0f03fffffff03281ff02fdf51315f0020g15/466fffff67ff0f01ff8a99f11611fff",
  "22100320f0ff3010f0605f0460111533122a6fb02020122f2270212210092c50f0303644f55ffffff4ff64",
  "5111b1f010f01g12/4f466fffffff8f02498f8f99f1fff1ff46cd00060f22f623fffffff0660100562122a",
  "6f3022701236633021601889ecfff07f7644f551317df1f1715f11ff30f0611g12/6666ff66ff67ff8f01f",
  "ffffff11711ff8e892002ff24f6f1g12/3152f1f3b7f32203f12f62f32232f12f92f72f42f3644ff5fffff",
  "f2f02ff3333f320f2f1g12/666fff6ff2f3af02f1afaffff406f3ff0af120f20f32f237000607f0f605227",
  "22723a7f703020f226227ffffff001ff51f1317654f55f21ac56f464fffffff440205g12/64466f62f62f8",
  "f8a8daf8a9df0071fff2f274f46ff44f6c5f44e45f5464544566566e6f74646456f66f757575d4456454f5",
  "64f64ef55dcdecd4f464f755755444645g12/44566fffffffcf4645fffffff46f57ff46g146/aa8aff22ff",
  "ff6f06fdfafff9f252ff22a6ff2242f93373fb3353f92212f9fffffff65ffd33f2f92f42fd3313f9220af9",
  "g12/6646ff63f2fbaf22f9bf8af9f606f9ff02f94446cf64f6c76456c7f446c74456f766f6f74646c7666e",
  "ef6676e74456c7cfcecf64ffd754d6f7ffffff5557f7f4eec7g12/4446ff6ff6e7dff7c7cfcedff546d7g1",
  "2/42fa0500fe25fffffff4fe6f2faef7020a85226a27065a05a89fcdffffff64cf5d101f854f4e45111b15",
  "000a95g12/445e6f62fa2faf2af7fffffff01f15ff0e15f0030ff2f22f400605ffffff44526162b6f3fa8a",
  "89ffffff4212014092414f0233644f555113915f1315555755400201g12/66666f62f2a3ef0201efaabbf1",
  "179fff020bfffa8f18f601fc56f5ffffff2a72233bb7f30a02092a62334e5655ffffff1f02036c4f551912",
  "810f024519fb110f02g14/6e66ff6af2238f02098ffa99f80e55ff4645fa622f48f2010866f5f86601087a",
  "2f2ae6f3aaef892a62232b720f487a410f62036fef551f76816f6645197b1f197311g12/6e66ffffffff8f",
  "eaf9afeabff8f651ffea89f0120f10faf1041607f27623ffffff2fb6f322362333f3338a9b890012410f1a",
  "03ecdfdd10f2c98fdb8d311315001f01g12/6556ff62f2678f1205cfdeddf01611ff32218cea9f22f2050f",
  "fe05f5664f00722522a6f79afa8d22622702324704fa450f2207f46f5f1533952f2205113315202205g12/",
  "4566ff62f6a79f3b158fabfdf466d5ff2205414afff2ff41404645f0460111537132e7f3ffca892262a307",
  "5601115351ff42f3f66f7710528f0f420755575500424g13/44466f62f2a39f53118fdf99f0461fff4201f",
  "1220ff0f209f02e0df06e0ff07229f6a6fbf22f09f6666ff23619f03269ffa20bfcefddf03299fff20df33",
  "319g19/4666ff6f2afffffffffaffbf13719ff22090f0a2f22fa23fffffff9feab11fb3322aef3024a2f26",
  "6a23021a23001a632f2b23ffffff101aab1f0b6f575f77104a23g12/664eef66fe6fdf1b338f8afbf99fbb",
  "ff1a2320020f20f201200645f0f6032f722126a6f32202012262f32252012292412f4203ecefddf89a892f",
  "0f0f311351300209g12/65ff6f62f223ef02f9afca99f026f1ff02018caf8fcefecdfe8efdfccef98cdfad",
  "bfbffbaeaaabffffff8e9a898cdac99f9a8beccfdf9c9afbefaaaf9dfb999e8aa9g12/ccceffeefaabg13/",
  "d9f99ff9aa9g144/14420f10f201fffffff0460310522532a6f3124209326a23121601111f511f1283ffff",
  "fff67ff71f030557575d500a01g12/5446ff72f2339f02019f9a99f00f11ff02010f0e4f44fe450f1ef5f0",
  "4e41505a6122aef3020af1aaebeb021a49101a55ffffff664fff141ac30f0a45551b51204f41g12/664eff",
  "62fa638ffbf1bf9bd9f44e55ff8aed44465f44f645444f47f44645ff566566e7f746466d6666674f5f4546",
  "7e45ff5757646f5fdcfecd4f4645f75755fccecdg18/67f667dff6c5cfceddf44655ff46456666ff46f645",
  "6666e7ff6f454476656fe6f74666456f6667f67645ccfecd6f6667757f55f4f6c56f6667f57755446655g1",
  "2/44766f66f767dff64dcfeeddf46657ffffddg144/"]

/-- Packed bitset 25 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask25 : Nat := sunMask% [
  "g156/efeefffeeeffffffff66eg15/667eff647fff7f7g15/7ff7fff57fff6f6g21/66f7ffef6fffefeeff",
  "ffefffffeeg14/ddg13/7ff77f7ffffffdff7f7g17/7dfffffdf55ffdfffffff77g38/dg11/dffff7g147/",
  "d5fcffffffffddeefff4ecg10/6ffff46ffff77ffff5ffffddfffff5fcg15/77fffd57dfff46cg23/efffc",
  "fcfffcedfffdedffff6eg145/ccg17/eefffccdfefeeefffcfefffffefffcedfefccdfffffdfffeccfdfdf",
  "dfdg13/cfcfdg27/dfdfffffffffdfdfffffcg27/7fffffffff6f4fffffffff7f7fff6fdfff6f5fff6e7g1",
  "5/7f7ffffcg22/efffffef4g10/ecfffffffff75f7dfffffffcfceeffff7dfe67fff6fe7ff7f57dff666ef",
  "ffffff445fffffffffed4fdff65ecf7f77ffffffff5446eg19/e6f6efcfcfcfffcedffeffdfffffefffdef",
  "ffffffffddfffffcedffdffffeeeeffcffeffffeeffffdffffcg10/edefdfdcdecffffffffdffdfcccecg2",
  "5/efcfcffffffffeffdfffceg148/dg11/dffffefffffedfff66e7fffffffff77fff7757fff6g11/65fff7",
  "7f7ffff77ff7757ff7e5g21/e7f7ffff7fffffcg12/7ff5456cffffffffcdeeffececfc4d7ffeefeffffc6",
  "dff66eff6676ef455fffcfdfcf64ffdf54dg11/57g26/6ff6efdfffdfefffdfffcfdg19/cdfeg14/6feeff",
  "ffdefff76eff475effeddfffffffff65ffdf555fdfff7fff555fdf4d4fdg19/67feffef6g11/dfdfffcedf",
  "ffdfdfffffffdfdg11/dg11/dfdfffffffdfdfffdfdfffdfffffffffdfdfdfdfffffffdfffdfdfdfdg27/d",
  "fdg15/dfdg31/7fffff5fffcfff7fff5f5fffffffffdf7fcf7f4fff5d5fcf7f7ffffdg29/effefdf5fcfff",
  "ffdffecfdfffdfdfff7fefffffffefeg10/dffff6fefffefefdfff6fef6f7fefcdg10/6fefdf5fffcf7f7f",
  "ff5d7fdg31/cfefffefefffffffdfffefefff7ecfffffffccfeeff67eefffffff6ffeff6f7eeff7ffffcff",
  "fef557fffcffecfeeffffd4fecfffffff777fdf547g21/e6feefcf7fcfeffedffefeg12/dg16/7dfdff7ff",
  "fff7g11/7ff5fffff5fffff5ff7dfffffff5ff7dg10/7df7fffdg19/7ff7ffdfffdg11/dffff7df777eg15",
  "/efeeff777fff6f7fffffeeffe76efff7fef777fffff76fffffffffefeefff77fff7ffff7676eg19/76f6e",
  "g14/efefffff6eff576cffffffffceeeff66fcffffffff6e6ffff6fcff666fffffefff47ffffff6fffcefd",
  "ffefeg11/7dg26/6f6eg25/ef7eg17/eg14/ef6efff7feffeeffffee7fffef7g10/efeffff7ffff77ffffe",
  "feg20/e7feffff7fffefeeg11/eff6676efffffffeeefeff6f6efefffef66e6ff6f6feff666ffffffff6ff",
  "fff6f76effeeg15/7777fff6f6eg19/e6f6efff6g10/eeeffffeeefcdffcg16/effdcdfefffffffffeeeff",
  "fffffcedeefdedfffdfdecfeccfdfdcdeffffffffddffdfdeceeg19/eefeeg22/eeg145/545g17/4feff67",
  "feff6ffff7fffcff66fff5edfeff55fff7f7feffffffff67fff7f7fff5f5fdf544fdg19/76ffffdf5fdfff",
  "dfffffefdfffffcg145/c556ffffffffccdffff65fffff77ff6fefffff66g14/667fffffffffeeeffffcfe",
  "ff7ff7fff757fffcg23/7f6g11/efffedeffffc6ff6777ffffffffefffefffefcfd5f7ff7fefffcf67cfff",
  "67eff777g14/75ffdffff7cf7f77fffdffdfc5e7dg19/67ffefffffffffefffffefdg151/"]

/-- Packed bitset 26 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask26 : Nat := sunMask% [
  "g163/eg10/e6g16/66feff64ffff7g17/7g11/6g23/6ff7ffefffffeg48/7g11/7g20/dfffffff57ffdfff",
  "ffff7g204/dg53/dg31/7dfffe6cg23/efffefefffeedg10/eeg145/cdg18/efffcfdfefffeg11/efffcff",
  "fefcdffffffdffffdcfffdfdfdg13/cfefdg27/dg19/cg49/7fffff6fffff7ffffffeg16/7ffffffcg22/e",
  "fffffefcg22/7g12/dfffffffffeeffffeg12/6g10/dg12/ddfffffdg16/4feg20/eefeffcfffffffdeg17",
  "/eg16/cfdfffffffefeeg10/eeffffdg23/dfdg11/dfcfeecg25/efcg17/ceg160/dg11/dffff7g11/7fff",
  "f77d7fff7g11/7ffff77f7ffffffff7ff7ff7g26/7g10/dg16/cfeg10/dffffecfcfeefffffefeg14/eefe",
  "efffffffefdfcffcffffdfdg42/eefffffffefffdg43/effeg14/47deffeg12/5g16/5fffdf6dffdg19/6f",
  "feffeg19/deg28/dg21/dfdfffdg17/dfdfffffffffdfffffdg31/dg69/dg15/efffffffdg42/effefdfff",
  "eg17/dg15/eg17/eg22/dg12/efff7fffdf7fffff7g37/eg17/efeffffefffffffffefffff6ffefffffffe",
  "ffefffffffff7ffffcfffef55ffffeffecfffffffd7ffdfffffff7fffff54g22/eefeffcfffefeffeg35/7",
  "g23/7ff7fffff7g17/7ff7g38/7ff7g26/7ffeg15/eg11/eg11/ef6efffffff7ffffffff6g26/7ff7g20/7",
  "ff6eg22/6effffeg10/effffeefcfffffffffeg10/6eefffffefff4fffffffefffceg46/efeeg25/eg42/7",
  "feffeeffffeeffffeg30/efeg20/effeffffffffefeeg11/eff7ff7g17/7g11/7g11/7ffffffff7g29/7ff",
  "7fffff7g23/7g26/cdg22/dedg21/eedeffdeffffffdfffffcfffdfdfffffffffdfffffffeeg20/effeg17",
  "0/7cg18/efeffeffeffeg16/7efffffdffffffffeg13/7fffffffffdf7cefdg19/7g13/dg13/cg145/cff6",
  "fffffffffefffff6g10/efeg21/eg12/eeg18/7fffeg25/7g22/eeff7ff7g20/dfffffffeg13/eff7g17/7",
  "fffffff7ff7fffffffffdfc5f7dg19/6fffeg169/"]

/-- Packed bitset 27 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask27 : Nat := sunMask% [
  "g156/efeg15/e6eg15/eeffffe67g57/efffffef6fffffeg11/eg34/7ffffffffdg23/dg59/dg164/d5g10",
  "/dffffff7g23/7g10/dffffff5g29/6g35/eg159/dcg17/effffcfffeffeefffcg11/ceffffcedg10/ccff",
  "fdg17/cfffdg27/dfdg17/cg61/eg30/dg22/efffffeg24/7g22/e67fffeg12/e6fefffffffdf5g10/d5ff",
  "ff75g16/46g21/eeffffdfcfeg17/eg33/efffefffffffeg45/efeg29/eg17/eg149/dg11/dffffeg11/7g",
  "12/7g10/6g11/65ffff7g17/e7g21/eg13/dg16/cdg10/ddffffedfefcedfffefffffffffdfffffffeeg10",
  "/efdffffcg52/dfffdfffffdg25/eg17/efeg11/7fffdfffffeddg10/5ffffd75g16/d6fdg19/efffffef6",
  "g17/cfffffdfffffffffdfdg11/dg21/dfffffdg17/dfdg15/dg31/dg61/cfffffffdg23/dg42/eg14/dg1",
  "1/dfff7fffffffffefeg17/efffefffdfff6fefefffffedg12/eg53/eg17/efefff7g53/7g35/7g197/7g1",
  "6/effffff7ffffeffffffffeffeffeg44/e7feg68/67g11/eg10/eeg22/eeg46/eg30/7g45/efffffeffff",
  "fef7g51/eg13/eg159/ddg22/dfdfeg11/efffffffceffffdedfffffdfffffdfffdfdg17/efeg20/eg26/e",
  "g145/dd5g17/5feffe7feffeg12/7fffdeg12/7feg26/eg36/dg13/eg145/df5fffffffffcfdffff65ffff",
  "f7fffefeg22/6g11/eeg71/dfffff7g22/7g10/efffcfffffeg20/5g22/e5efdg19/eg13/eg159/"]

/-- Packed bitset 28 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask28 : Nat := sunMask% [
  "g159/eg14/efeg15/effeffef7g24/7g32/eff7ffef6ffffffeg11/eg35/7g30/dfffffdfdg68/7g148/7g",
  "35/dffffff7g16/dg18/7g10/e6g34/deffffdffffffeg146/cg23/cfffefffefffcg11/cfffffdg11/efd",
  "fdfdg17/cfefdg39/dfffffffdg169/efffffefffffff7fffff76ffffffffdg13/7fdfffffffff77g10/76",
  "g20/eff6g11/eg44/efeeffefffffffeeg20/eg23/efeeg28/eg18/eg172/dfffffe7g10/7g23/5ffffff7",
  "fffff7g10/7g24/7ffff7fffffdg12/7g18/eg22/effffffffeffeffffffffcg56/6g12/dg43/effeffffd",
  "effff7fffdffeffefdg13/dfffffffff7g11/7fdg19/eg25/deg28/dg11/dg15/dfffffdfffffffffdfdfd",
  "g15/dg49/dfdg37/dg11/dg93/dfff7g29/eg11/6feg21/eg11/7g41/eg23/7g12/eeg21/7eg24/eg27/7g",
  "24/effff7feffffeg191/7fffffefffffeeg16/eg29/6eg46/6g34/eeg10/eeg17/effffeg48/eg26/ef7g",
  "35/7fffffffffefffffff7fffeg53/eg31/7g13/effff7g10/e6g10/e6g17/eefffeg24/6eg27/6g18/eff",
  "cg23/dfdfeg10/effffffffeffeffdfdfffdfdfffffcfdfdg19/eeeg195/5g17/5fffffffeg15/7g19/eff",
  "fffffff7fffff7g47/dg159/cf5g17/5fffffffffefefffff7g17/7fffffffffefeg60/eg10/deg18/eg27",
  "/6feg23/dfffffffff77g12/dg193/"]

/-- Packed bitset 29 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask29 : Nat := sunMask% [
  "g159/effffeeffffffffefeg21/7f7g21/7g11/6f6g21/eff7ffef6fffeg13/eeg74/5g248/6g10/77ffff",
  "5g11/dg29/e6g28/efffffdeg11/6g146/cg19/efffcfffeg19/cfffffdfffffffdfffffdfffdg17/cfefd",
  "g47/dg49/7f7fffefffffefffffff7g45/efffffff6g43/dfefffffeff7g20/5g35/5ff6g20/eff6ffefff",
  "fffffedg327/dffffff7g10/7fff7f57g16/7fff7ff7ffff7g36/7ffff7fffffdg19/cg15/dfcg21/6effe",
  "f76efffffffefdfffffffff5fdg39/6ff6eg11/dg43/effeg10/7eff4f5effefdg23/7g11/7fdg19/6g25/",
  "deg28/dg21/dfdfffdg17/dfdg15/dg101/5f5g17/dfff5f5fff7f7g37/efff7feg15/dfdfffffeg27/eg1",
  "1/6fefffffffdg17/5fffff7f7g41/eg17/effffffecg10/eefffffefffffffeg17/cfffef5fffffeg29/5",
  "f7g21/effeffef7fefeffedg61/7fffff7g17/7g41/7g32/eg29/7g20/7ffffffffeg26/7ff6eg19/7ff6e",
  "g22/6fffff7g11/eg16/e6g10/eefffffeg11/eg53/6g26/eg20/eg23/effefffffef7fffeg19/7g12/eg2",
  "0/effeffffffffeffeg11/effeff6eg11/effffeefffffefefe6g10/e7ffffffff6g38/6g20/eff6eg21/e",
  "fffdg20/effdfdg21/efdeffdfdfffffdfffffdfffdfdg15/dfeeg47/eg166/efefffffeg15/6fff7fdfeg",
  "21/7fff7f7fffffffff7f6g21/7g13/dg159/cff6g26/efeg21/6f7g60/6g22/eeg22/efcg22/7efff7g27",
  "/7f7fffffffffdfffdg19/7g173/"]

/-- Packed bitset 30 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask30 : Nat := sunMask% [
  "g156/effefffffffff77fffe6e6g14/eefeffe67fffffffffe6fff7g42/e6f7ffef66f7ffeeffff77ffff7",
  "ef7g19/dfffff5fffff7f7ffdfffdffff7fffffffff7fffffff7dfffffdg53/dffffffff7f7fffff7g147/",
  "c4g10/dfefffefff7g14/dfffff77f7fffffffcffffff4g28/c46g34/ceffff57f7fffef7g144/dceg16/e",
  "ffffddfffffeeeffcfffcfffffffcefeffcedfffffefffecdfdfdg17/cfdedg19/eeffffffcfcfffffffff",
  "dffffffecfffeg24/eg32/efeg28/dfeg20/effeffeffeg21/6g17/dffd7e67effefffffff5fdfee7ee7ff",
  "ffffdfdfffdf5fd7fd5ff7f75ff7g12/c45ef7g18/eefeffdfdfdffffeg10/7fe7g24/cffeffffeeffcfdf",
  "ffefeeg14/cfdeffefffffdfdeg14/cfcg29/cg17/deg147/eefffffffffeffefffefffffef6fff7f7ffef",
  "7effff7g10/67g10/efffff7f7g15/67g21/e7f6g10/eeg10/77ffd4ffcg10/eeff4f7fff5f7ffeffeffff",
  "fedfeefeefeefefff7ffffcffefff4ffdff7g43/6ffdfffdfffffdg38/5feffffeeffff7effff7fffdg18/",
  "ddfdfdf5g16/74fdg19/effeffef6eg10/5ffffffeffffcfffffffffdg13/deeffffeffffdecfffffffeff",
  "effdfffffdfceffffcfffdfdg15/cfceeg25/efcfcg15/decg37/efffcfeeffffeg11/dfffffffffdfdfff",
  "f7g36/eeg26/cfff6g16/dfffffdffffffefffffffdfff6ff7fffffffd7fffffefffffefd7g50/eg14/7ff",
  "ffffff7g35/7ff7fffff7ffffffff7ffffffff7g26/7ff7g23/7g17/7ff7ff7feeg17/7ffffeffffffeg10",
  "/eeffffeg15/7fe6fffff7ff7g13/eeff7g19/effffff7g11/7ff7ff7ff7fdg11/dfffffeffffddfff7fef",
  "7fffffecffef6e7fffeffdg35/dff6cg25/dff7d7fffffffff7ffffffdg20/67fffff7efff6eefffffffff",
  "e6efffffffff77fffffeefffeeffffffeg39/6feg15/77fffff7effdf6feg14/dffefffffffefefffdf7ff",
  "fefffffdffffffd7fffef6fefffffffdg21/eg20/7ffffdf7fffffeg13/eg145/dfffcg14/cffffdfdfeg1",
  "1/efffffffceffffcedfffdfdfffefdfdfdfdg17/cfeg20/eg24/dfeg145/dd5g17/5feffe7fe7fee6ffdf",
  "feeffe6ee7defeffff7fffdf56e7g25/efef7g19/eg12/dfffff7ffffffeg146/df5fdfffffffcffffff75",
  "7ffff56effee7ffff7fefffffffdffffff6g10/eeefdfdg42/7g12/defff7ffffff5ecff76g12/eeffffff",
  "ff7f7f7g14/6fe7fffffffdffffff66e7f57fd7g19/566d7g19/7f7f7fff6ffffeefff7f7f7g150/"]

/-- Packed bitset 31 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask31 : Nat := sunMask% [
  "g174/e6g22/e67fffffffffe6g46/efffffef6fffffeg40/7fffff7ffffffffdg14/7ffffffffdfffffdg5",
  "3/dg164/c6g10/dfffffeg24/7g10/cffffff5g29/5g35/eg159/dcg17/effffdffffffeefffcg17/cedff",
  "fffffffecdfdfdg17/dfffdg27/cfcfffffffffdfffffffcg61/eg30/dg22/efffffeg24/eg20/dfe67fff",
  "efffffffffdfee7fefffffffdfdg10/d5ffff75g16/d5g21/eeffffdfdfdg17/eg25/dfffffffefffcffff",
  "fefeg21/eg23/dfdg29/cg17/dg291/dcg17/eg10/efffffffffdg19/cffffffdffdg49/dfffdfffffdg45",
  "/eg11/7g22/dffdfdf5g16/75fdg19/efffffef6g11/dg11/dg23/dg27/dfffffdfdfffffffffdfdg15/df",
  "dg29/dfdg15/dg39/efffcfeeg16/dg11/dg41/eeg26/cfff6g29/efffffffdfffeg10/dg12/eg53/eg23/",
  "7g53/7g232/dg11/dfffffeg11/effffffffcffeffefffffffdg35/dfffdg47/dg20/67g22/eeg22/eeg46",
  "/eg28/df6g39/eg12/dffffef7fffffffffdg47/dfffffffeg159/dg18/effffdfdfeg11/eg13/dedfffdf",
  "dfffffdfdfdfdg40/eg26/eg145/dd5g17/5feffe7feffeffffdg23/df5feg50/eg12/dg159/df5fffffff",
  "ffcffffff75fffff7feffeefffffffeg14/6g10/eeefdfdg55/dg17/eg13/effffffff7g20/eg15/7feff5",
  "7g22/5ffdg33/eg159/"]

/-- Packed bitset 32 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask32 : Nat := sunMask% [
  "g170/7fffeg23/ef7g57/eeffffef7fffffefffff7fffff7g22/dfffff7fffff7ffffffffdg14/7fffffff",
  "fdfffffdg53/dffffffff7g588/eg57/eg30/dg22/efffffeg42/dffffefffffeg11/efffefffffffdfdff",
  "fdfdfdfffdfffffdg16/dg22/efffffdfdfdg17/eg25/efffffffefffefffffeg23/eg55/cg17/dg307/ef",
  "f4fffff7ffffeg24/7ffffcg108/7ffffffeg11/7g23/dfdfdf5g17/5fdg19/eg19/5g11/cg23/dfeg11/e",
  "g19/dfdfffffeg53/cfcg15/dg45/eeg16/dfffffffffdfdg41/eeg26/cfff6g29/efffffffdg14/d7g11/",
  "efdg51/eg23/7g53/7g83/7g23/7g47/7fffff7g47/7g11/7fffff7g16/dfffffeg11/effffffffdffeffe",
  "fffffffdg35/dfffdg25/dfffdg17/dg27/7g16/e7g70/6g24/7fffffeg16/dg22/eg13/7fffef7fffffff",
  "ffdg42/7ffffdf7g19/eg145/dg18/cffffffdfeg11/eg13/cedfffdfdfffefdfffdfdg65/dfeg145/df5g",
  "17/5fffff7fefffefffdfffeg15/7fffdf5feg63/dfffff7g155/5g17/5fffff5feffeefffffffeg14/6g1",
  "2/efdg44/7g12/dffff7ffffff7fefffeg13/effffffff7g20/eg17/efff7g23/7g195/"]

/-- Packed bitset 33 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask33 : Nat := sunMask% [
  "g170/7fffeg23/ef7g57/efffffef7g17/7g22/dg16/dfffdg23/dg967/efffffffefffefffffeg23/eg55",
  "/eg325/effcg10/eg11/eeffeg13/cg59/dfffdfffffdg45/eg35/dfdfdfdg17/5fdg19/eg19/dg11/cg23",
  "/dfeg11/eg19/dfdfffffcfffdfdg47/dfdg15/dg43/cg19/dfffffffffdfdg42/eg26/dfff6g29/efffff",
  "ffdg14/dg12/eg53/eg23/7g53/7g83/7ffffeeg17/7g11/eg10/eg24/7g71/7g27/dg21/eg43/dfffdg47",
  "/dg44/eg24/eg46/eg30/eg16/dg10/efefffdfffffeg12/d7fffeg11/dg47/dg171/cg14/cffffffffeg1",
  "1/eg13/cedfffdfdfffffdfdfdg217/5g17/5fffff7feg11/efffffeg15/dfeg225/5fffffffffcfffffff",
  "5fffff5ffffeeg22/eg10/efefffdg67/5fffffeg43/eg21/7g22/d7fdg193/"]

/-- Packed bitset 34 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask34 : Nat := sunMask% [
  "g159/eg14/efe6g14/effeffef7g57/eff7ffef66fffffeg11/eg21/dg11/7f7ffdfffdg23/dfffffdg70/",
  "7g147/d6g35/dg23/dg29/c6g34/deffffdffffffeg435/6g17/dffffe67effefffffffffdfeeffeffffff",
  "fdfffffdfffdfff7ffff77g15/c4feg20/effeffdfffdffffeg46/eeffeg29/eg23/efeg29/eg18/eg148/",
  "efffffffffeffffffefffffefffff7f7g21/6g17/7f7g15/e7g22/7f7g23/7fff4g13/eeff4f7fff5f7ffe",
  "ffefffffedfffffffeefefff7ffffcffeg53/6ffdfffdfffffdg46/efffffeffffffffdg19/dfdfdfdg17/",
  "5fdg19/effeg23/effffdg23/dg11/dg15/dfffffdfdfffffffffdfdg47/dfdg15/dfdg37/efffcfffffff",
  "eg11/dg54/eg26/dfff6g16/dfffffdffffffefffffffdg14/dg12/eg53/eg23/7g35/7g17/7g35/7g196/",
  "dg17/effffddfffffff7fffffecffeffeffffeffdg35/dff6cg47/dg33/eg10/eg11/77g11/eg46/6g30/6",
  "g16/dg16/df7fffefffffdffffffd7fffeg11/dg42/7ffffdg167/dg18/cffffffdfeg11/efffffffeefff",
  "fdedfffdfdfffffdfdfdg19/cfeg194/d5g17/5ffffe7feg11/effffffffeg12/dfeg26/eg23/eg12/dg15",
  "9/df5fffffffffcffffff75fffff56fffee7ffff7g16/6g10/efefffdg42/7g13/eg10/deffffeg13/eg29",
  "/effffffffdg12/7fdg20/5ffdg20/7fffffff7g164/"]

/-- Packed bitset 35 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask35 : Nat := sunMask% [
  "g159/6efffffffff7fefefe6g14/effeffef7effefffeg16/7eg25/eff6ffeff7efef66effffeffffeffff",
  "f7eg26/dffffdfff7ffffffddg16/dfffffdfffffdddffffdfffffdfffffffff7ddg41/dfff7dg733/dff7",
  "ffffffffef76ffeg11/efffefffffffdg13/7fffff7ffffff7efffffffcff6g14/eff6efeff6ffdfffffff",
  "feg302/efefffffffffeg14/7ffefe6g22/76g10/7ffffff7g16/6eg14/eff6fffff6ffef66fffffeg10/7",
  "6g14/eff7effff7fffff7ffeff6fffffecfefffefeffeffeff6efcffeg44/dffffffff6ffdff7cg46/eefe",
  "ffeffff5efdffffffdffefdg14/dfdddfdg17/5fddg12/cfffefeffeeg18/dfffefdffcg21/cfdeefeffef",
  "fffcfedffffffeffefffffecfdfdeffffcfdddfdffdffdfffffffffefeeeg13/effeefefffffefceddffff",
  "ffffdfffffdedg39/7ffdffffffeg19/7ffdg36/eg11/cg13/effffffffdff6feg10/6fdfff7fdff7fefff",
  "e7ffffefcdfffffffffeffffffcfffffffffeg11/e7eg28/6g10/eefdfffeg11/effff5fdg33/7eeg12/df",
  "f7ecfffdfcfffdfddffffffffdfedg27/efffffeffffdfcfffdedffffefdff7efdefeg17/7fffefffffefe",
  "fffffffffeg11/eg13/6g11/eg33/eg25/7g15/dffffffff7g11/7fffffeedffffeffffeg11/eg26/dff6c",
  "g13/dg32/6ddg17/dffffffff7fffffe7g22/77g10/effdfffffdfff7g35/7g56/efefffdf5fffefffffcf",
  "ffffff7fffeg11/dfffffffcg27/eg11/dfffffffdfffffdg11/5g12/6effff7fffff7fdffe6ffffcfedg1",
  "5/6effffeefffefffffdffdg14/6feg27/cefdfffffffffefffff6fdffffcg21/dfefffffffefefeffffff",
  "fefffffcfdfefdfdfffffcfdfdfffffffefefffffffdfcfeg13/cg25/dg155/5feg15/57ffff5fefffffff",
  "ffceefffffeffffeg10/deefffffffff7g18/eg17/eg16/dfffffdffffffeg146/ef5fffffffffcfffffff",
  "57ffff56ffefe7ffef6eg16/7effffdfffefefffdfffffffcg48/eg10/5eg17/eefff7g11/eeg12/eg10/e",
  "cfffffffff7fdfffffffffefefffffffff7fdg17/eg10/effffffdffffeffffffdg145/"]

/-- Packed bitset 36 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask36 : Nat := sunMask% [
  "g159/eg14/efeg15/effeffef7g57/eff7ffef66fffffeffffeffffffeg35/7g24/dfffffdfffffdfdg821",
  "/eg11/efffefffffffdg13/7fffff7g15/cff6g20/eff6g11/eg304/eg30/7g22/7g18/7g16/6g24/7ffff",
  "67g16/77g18/effff7ffffffffeffeffffffffefffffeffeffffffefdg56/6g56/effeg14/dg19/dfdg21/",
  "7fdg19/efffeg22/effffdg23/dg11/dg19/dfdfffffffdfffdfdg65/dfdg49/eg97/6feg23/efffeg25/c",
  "fffffffffeg53/eg23/7g35/7g25/eg52/effffffeffffefffffeffff7g180/7g12/eg43/dff6cg46/6dg3",
  "3/eg23/7g11/eg105/efefffdf7fffefffffdfffffff7fffeg11/dg73/7g13/effff7g10/e6g24/effffee",
  "fffeg23/efeg27/eg12/efffffeffffffcg23/eg19/efffffcfdfefdfdfffffcfdfdg17/dfefeg39/dg155",
  "/5g17/5fffffffefffffffffdg25/efffffffff7g215/5fffffffffcfffffff5fffffdeffefe7ffff7g17/",
  "7fffffffffefeg60/eg10/5eg18/eg29/eg21/7fdg23/dg193/"]

/-- Packed bitset 37 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask37 : Nat := sunMask% [
  "g159/eg10/7fffefe6g14/effeffef7g57/eff7ffef76fffffeffffefffff7eg35/7ffffffdg17/dfffffd",
  "g76/7g1166/eg14/7g47/7g41/6ffeff6fffffeg11/7g18/effff7fffff7ffeffeffffffdfefffffeffeff",
  "ffffefcffeg53/6ffdfffcg46/eeffffeffff7fffffffffdg21/dfdg21/dg19/effeg28/cg23/deeffffeg",
  "14/effeffffffcfdfdeffffdfffdfdfffffdg41/dfdg15/dedg49/eg97/6g29/efffffffdg10/effffffdf",
  "ffffffffeg53/eefffffeg11/effff7g35/7g17/7fefffffeg52/effffffeffffefffffeffff7fffffeg17",
  "/7g11/eg107/7g36/7g17/eg38/dff7dg47/dg33/eg23/7g11/eg105/efffffdf7fffefffffdfffffff7ff",
  "feg59/dg171/cg23/eg25/cfdfefdfdfffffdfffdg61/dg155/5g17/57ffff7feg33/deefffffffff7g66/",
  "eg148/5fffffffffcfffffff57ffff56ffffe7ffff7g27/efefffdg56/eg10/5eg17/eeg41/cfffffffff7",
  "g54/effffffdffffeg152/"]

/-- Packed bitset 38 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask38 : Nat := sunMask% [
  "g159/6g16/eg15/effeg56/eff6ffeff7ffeff6fffffeffffefffff7g27/dg33/dfffffdfffffdddffffdf",
  "ffffdfffffffff7fdg41/dg1158/eg56/6g17/7g32/eff6fffff6ffff77fffffeg10/77g17/7effff7g26/",
  "effefffffeeg49/dffffffff6g64/7g14/dg16/ddg23/dg12/cfffefefffeg18/dfffffdffcg21/cfdg21/",
  "effefffffecfdfdeffffdffddfdffdffdg27/effeeg79/eg19/7ffdg36/eg25/eg11/6g12/efdg33/effff",
  "ffdfffffffffeg11/eg41/eefffffeg16/5fdg33/7g19/efffdfcfffdfdfffffffffdfeg28/efffffeffff",
  "ffeg10/effff7g23/7g11/eg47/eg59/7g24/7g29/eg38/dff6g14/dg33/dg18/dg14/eg35/effdfffffdg",
  "102/df7fffffffffdg11/eg19/cg65/7g12/6eg15/eg24/6effffeefffefffffdffdg44/eg18/7fdg28/eg",
  "19/efffffcfffefffffffffcfffdfffffffefefffffffdg17/cg25/dg155/5feg15/57ffffdfeg22/eg10/",
  "deefffffffff7g18/eg17/eg176/ef5fffffffffdfffffff5ffffffeffffefffff7g18/eg10/eg11/dg48/",
  "eg10/5g18/eeg40/ecfffffffff7fdfffffffffefeg29/eg10/effffffdffffeffffffdg145/"]

/-- Packed bitset 39 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask39 : Nat := sunMask% [
  "g176/eg15/effeffff7fffefffeg16/7eg31/efffefefe6g78/dfffffdfffffffdffffdg15/7g43/dg1160",
  "/eg29/eg23/7g11/7ffffff7g16/eg29/67g16/77g23/7g20/efffffeffeg65/eg77/efdg41/dg18/efffe",
  "g18/dfffffdg26/dg11/dg19/dfdg11/dfdffdg114/eg19/7g51/eg13/eg11/eg18/7g36/cfffffffffeg1",
  "1/e7eg39/eeg58/7g14/dffffffffdfcg17/eg34/effffffefffdfdffffefdff7ffdg20/7fffeg29/eg59/",
  "eg25/7g24/7g24/eg16/eg26/dff6g47/7dg33/eg35/effffffffdg98/efffdf5fffefffffdfffffff7fff",
  "eg67/dfffffdg30/7g10/eg25/effffeefffeg23/eg29/eeg11/eg56/efffffcfdfefffffffffefffdffff",
  "fffefefffffffdfeg41/dg181/efffffffffdg25/efffffffff7g53/dfffffdg329/eg13/eg21/7g11/efe",
  "g205/"]

/-- Packed bitset 40 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask40 : Nat := sunMask% [
  "g159/77fffeebbffffff2faffbg12/6f7e6f3f3fffefbbag13/3fb33fffffff2f266bg18/efff6faf66g10",
  "/efffffbabg30/d7ff7ff5ffffdg16/5ffffbdfffffdd5ffffdbfffbg10/31g41/ddffffffdf5g20/dffff",
  "ff7fffffdfdffd7fff7fdfdfffffffffdfdfffffffff5f5ffd7fff7fffffff5fff7g19/7fff7g24/dff1g2",
  "3/dfffffa7ffffcfffff77ffff5g11/9g18/7g10/a2g34/dfffff9ffffff2g146/cg19/eeabcffeedefe6f",
  "fcf67ffefeebbcffe9fdfbfcfff9fffef5f5fdff7ffffbfbfffffffcf2f19g28/3bffffffffdfddff9e9dg",
  "159/75fffff9feffeef6ff7ff7ff7ff2ff62fffffff5ffffffffb9fffff5fffffff7ff77fffffff5ff21g1",
  "9/6ffe6feffeefffffdfffff9g295/bfeg20/9ffdfff7fe7ffffffffbf7bfb3f53ff7f5ff9ffffffff5ffd",
  "7ff7fdbffbffffffff3f6bf9g18/7ffbfbbf67ffffdg17/6fcg10/7dfffffcg13/4f66ff6feeffef76efff",
  "ffffcfffcf7g25/efeg19/effeg56/efbeffcfdefd6f7affefda8fef9fedffffffefdfddg10/7fffffffff",
  "3f9dg18/6fff6g17/9dff9efdffbfdg21/dffd7fbffbffdffdffffff5fdb1f5fff59dffbbfffffdd5fdffd",
  "7fbb3fffffff5fbb1bg21/bfbffffbbffffffffdf9fff9b1g18/dffffffeffeffffffff4fcefd7ffb3b4f5",
  "e7g13/6f4ffdffffff7fbf7fffffffffeag23/aebef7f2bffffffffaedfffffffff6feg18/9efffeffff6f",
  "befeffd6f666fff7b1fcfffd9ffffff6fef7fffffff7ff7g40/eefbfffffffffedffffebfff7fcg17/eg10",
  "/7ff6f76ff7fff7fcfffcf5fff7dcffecfefffddg18/4f7f5dg18/7ffeffef766fffffdffffeddfff7fdg2",
  "2/efefffef6g11/bfffff3fff6f2fff6g11/7f7g17/ag23/6fffefbfffbg17/3g17/5dfffeabffffff3ff7",
  "fbfffefd3ffaab9fff3f1fff59fffag14/bff3ffffffff1ff2cg19/7ffeeg16/edffff619g27/effffa6fb",
  "g15/eg11/effffeffdfffffdg39/eg16/bffbffffffag20/effffffff6faefb6f6eff2ffaffaffeff2f3ff",
  "befbfffffffff7f7fffbfbbffffffff3ffafbg21/eg16/bffbffbafbef6g13/7ffffeefefffef6fe6fffff",
  "fff6fe6ffeffeefefff6feffeefefeg21/7fe66g25/efeeg11/efffffeffffffcg15/cefddfdfedffffffe",
  "feeffffffffefda8fdfdfcddf9b9fffcfdfdffffffffbbfffffffdfaafdg38/9f9dfffefdg146/6feg15/d",
  "fefffffefffffffffcfff7f6fff7fdf6g11/efffffffff7fff7fff7fffffffff7fedg18/7fff7fffffffff",
  "dfffffdffdffdffdg144/cf4g17/cffffffeff6fefff4f46ff6f6fffffffff6f7fffffdfffefeg71/deg22",
  "/efcfffffff7fefffffefff7f6fefffffdg13/7f7fdfffffff7g11/dfffdg19/7g19/efdg151/"]

/-- Packed bitset 41 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask41 : Nat := sunMask% [
  "g329/dg16/dg11/ddfffffdg16/dg41/ddg188/dfffff77ffff5g11/dg18/7g10/e7g34/dfffffdffffff6",
  "g166/eeffffffefffffffffeg12/effffffcfffdfffffdfdg21/efddg38/dfddffdeddg166/dg70/7g23/e",
  "g12/dfffffdg318/dg20/7fffff57fffffffdffffffff5ffdfff7fdg14/effdg26/6fffffdg19/cg17/cg1",
  "5/e6ffffeeg136/dffdffffffffdfffffdffdg10/ddg20/7fddg40/ddffdffdg26/dg11/dffdffffffffdf",
  "fffffffdg11/dffdg59/dg59/5g17/5g49/efff7fefffffffffeg32/dg14/effdff6fefff7fffffffddg62",
  "/eg13/dg11/cg17/eg15/7eg12/effffffdg10/ddg20/7ffdg26/7fefffffdffffefdfffffdg22/efffffe",
  "g23/efffffeg59/eg88/eg29/7eg22/eeg22/6g53/eg11/efffffffdfffffdg39/eg47/eg16/6efffffeff",
  "fffeffff7g84/eg23/eefffffeg15/effffffeefffffeffffeg29/7g41/efffffeg23/efdg15/eg97/dfff",
  "efdg166/efffffefffffffffcfffff6fffffdfeg21/7g17/7ffdg32/dffffffffdfffffdg308/efcg15/ef",
  "ffffefeg23/dg23/dg39/efdg151/"]

/-- Packed bitset 42 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask42 : Nat := sunMask% [
  "g174/efeg15/effeffff7g24/7ffffffffef6g21/efffffef66g10/effffffeg35/7g24/dfffffdfffffdf",
  "dg21/dg195/7g35/cffffff7g16/dg18/7g10/e6g34/dfffffdffffff6g464/eg11/eff6efffffffdg35/d",
  "ff6g20/effeeffffeeg309/eg29/e7g10/7g11/5g11/5ffffff7g16/6g29/67ffffdg19/dg34/effeffeff",
  "eff6ffffffffcg56/eg56/effeffffdeffff7ffffffeffefdfefffffffffdfdg21/7fdg19/efffeg21/def",
  "fffffdg21/dg11/dg19/dfdfffffffffdfdfdg65/dfdg37/dg11/cg19/6g48/eefef7fefffffffffeeg10/",
  "6feg23/efffffffffefffff6g13/dfffffffffeg53/eg23/7fdg33/7eg24/cg27/7g24/effff7fefffffdf",
  "fffeg32/eg29/eg59/eg50/eg11/7fffffefffffeeg16/eg29/6eg22/eeg22/6g34/e7g34/eg75/eg29/ef",
  "efffff7fffefffffefffffff7fffeg85/6g29/e6g10/e6g12/effffeefffeg53/eeg11/efffffeffffffcg",
  "16/effffdfefffffffefeeffffffffeffeffdfdfefdfdfffffcfdfdg17/dfeeg40/dffffffeg148/7g17/d",
  "fffffffefffffffffcfffff6g19/efffffffff7g17/7g35/dg159/cf5g17/dffffffeffefefffff6eg14/e",
  "f7fffffffffefeg71/deg34/eg11/6feg21/7fdg23/dg39/eg153/"]

/-- Packed bitset 43 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask43 : Nat := sunMask% [
  "g346/dfffffdfffffffdffffdg15/7dg42/dg466/efffefffff7g13/dfffffcfffdg12/7g16/efddg44/df",
  "dg187/efffeg67/efffefffffeg339/eg17/77ffff7g11/7ffffff7g16/eg29/6g63/eg51/eg22/eg62/df",
  "dfffefffffffdedfefdfefffffffeg25/7fddg18/efffeg18/dffdffdg26/dg11/dg19/dfdg11/dfdffdg5",
  "6/dg45/dg11/cf7g17/6g51/eg13/eg32/dffffeg21/7fffffffdfffffffffeg12/7g40/eg12/eg46/7g13",
  "/dg11/cg57/7fefffffdffffefdfff7fdg24/eg29/eg59/eg75/efdg14/eg26/dff6cg22/eeg22/7dg33/e",
  "g35/effffffffdg98/efffff7fffefffffefffffff7fffeg13/7g101/eg18/effffffeffffeefffeg23/eg",
  "29/eg12/eg12/eg15/defdffdg21/effeffdfdfefffffffffefffdg17/dfeeg40/dffffffffdg182/dg11/",
  "dg13/efffffffff7g17/7fedg32/dfffffdffdfffffdg334/efffffdg15/7g25/dg193/"]

/-- Packed bitset 44 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask44 : Nat := sunMask% [
  "g329/dg16/dfffffdfffffddfffffdg16/dg41/ddg29/dg26/dg23/dffdg104/dffffff7ffffdg11/9g18/",
  "7g10/a7g34/dfffff9ffffff7g166/eebbg14/eg12/ebfffffdfffdfffffdfdg21/afd9g28/bbffffffffd",
  "fddg172/bg23/bg17/bg411/7fffff77ffff7g11/7ffffff7g16/eg29/6g36/7dfffffdg15/67fffffeg18",
  "/dg27/eg103/bfffbg35/3g77/dg11/dffdffffffffdffffffff9g11/dffdffdg14/bffbg23/bfffffbfff",
  "fffffdg55/bfff5g17/4g53/7fbfffffffffafdg30/9g17/dffe6ffffffbfffffd9ffffffffeg12/7g40/e",
  "ffbfffffffffedg45/77g19/dffffdfffffddg20/7fdg27/7fffffffdffffefdfff7g126/bg65/bbffffbg",
  "10/eg53/eg23/7fbg51/eg11/effffeffdfffffdg39/eg16/bffbg27/eg16/7ffffffefffffeffff3ffbg1",
  "4/7g20/bg38/bffffffffbg21/eg22/effffffeg11/effffeg66/eg29/efdg113/dfffffdg182/cfffff6f",
  "ffffdg23/7g17/7g35/dg323/efdg21/eg25/dg23/dg39/efdg151/"]

/-- Packed bitset 45 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask45 : Nat := sunMask% [
  "50fdfffffffff64cfffaccffc88fff5c0cffc4fcfffa2eff4f1cff4f4g15/551dff5f1fffc00cg10/8cff4",
  "f4effffffffeaffff430fff4f0cffc24cffffffff51f551fffffff64444fecc88eaafab560f30fffffff22",
  "6224f14204f4f44cf8c88663ff65ff55f5f9511400400642c00dfddff48c610ffffff430420420f0263262",
  "6c6240143040072fff2fffffff755f5ffffffc88ffc5405f1445df4f33ff35f15ff4f4ff45f15f1461df45",
  "555fdff15f14045f4ecfdf8cfcdg15/315f16ffff47337f3c225f15105f051fd41fffffff66d45fbcc89c8",
  "8fa9540c11444cf7f2ae275f1f214f4f654f0c0f441c455f1d195f1d11400cf1643c01df8c8f62ff3fffff",
  "ff42fe094a0f014f4c01d64c45fffffff1f768fffffff7666effffffd9fff8550438fffffff3373b5f1739",
  "5f4f6e5f1f39f51d2cff15395f153955467c772468df8caf55567cffffff530428732f2a532428d30c3951",
  "242873f77bfffffff77777fbffbbfbbfbb77f733fffffff337337f7733ffffff7f3733777f777f377b7f37",
  "b37337f37f3733ffbfbf737733ffffff7337b373bf3b73373ffbb7f3777733c9fdecg18/c98fa8dd8c98cd",
  "cdfcffffffcfbca8cfcfcccf8c88cd9c8cd99f9fdf9d99c9ac98efac88cf8f8fc9ce9g14/b9f98cbacf8df",
  "cccdc98c8860f540g13/aefeaeaafea5404505555f5f226f2cf15614fcf644f4648441c44551559ffffff4",
  "0044064644fcf8ccf404650ffffffcfeccc420f5042a440c24cc1f91440g13/64f54feccdceccffc7f4454",
  "ddddfff66f766f55f44f4f544f4654445c74d5555dffffff45445474645fcfecdf5446f6ffffff46f454ce",
  "efdc56c45fc6f45545645ff0f541fffffff66445faee89f8efa9d4645f4464f5f666234f74214f6f45cfec",
  "89447f05dbfd995f7511406401646401fffeaf716611g12/626f01526401d266014fecf1g144/d9fdd9g13",
  "/bddb9d99fb955f511ddfffff37f337f55395f5ff5df9d99557d555115997f17115195f1ffbd9fffffff51",
  "575fffffff531511731f11531511d75555ffffff60f540fffffff64544facd8aeaafabd514104f44f4f626",
  "f24f3420ffffff4f0500441c04511559ffffff4f0400642400cfcccf404650ffffff420400ff8f88420680",
  "c2f60f71140051fdfffffffff75d55fbfffff99fbd5f5d55dddffdf33f375f1f35dfdfdd5f1d1555fd5551",
  "1d1d5f1d15515f15753f15ff9d9f515f15ffffff531d15533f555bfd95d71f15511d1551f7f1g13/bdff9f",
  "99ff95597f1dfdffdf7f7f75f97f15fdff55f97f155bff55197ff5f97f15997f175f7f1df9fff5fd7f1fff",
  "fff579ff1ffffff5397f1d397f95197f1g14/4f4ffacf8fd88fffd50f1f54fffff3bf3f5f5fff5f4fff5f4",
  "f0f561f0f555fff5f1f1g13/df9f9f726f3fffffffd20f0f520f8f722f2fd20f2f513f1ff0f540fffffff6",
  "454ffeed88f88fe8544d557445f4f6676fff15f0dfcfcc7f3733541f0455d55d5f1511500d00ffffffdf9d",
  "af515711g12/d20ff0560500d3054171052f66f544fffffff67445faee88ccefec5f24184464f4f22e324f",
  "3c204fef644f2400463f24d9bdd9ffffff733515742f00ffffff416610ffffff4226004e6f44422444caac",
  "994124f0f9fd40fffffffe4544ffcdc8cccfec5c1d50ff45f4ff37334ff5205f4f445f1d156e7f26593519",
  "ffffff480500ec2f00efcdcfdd5711ffffff4a0500da8f8a4a054fca2501ffffff72f7f2fffffff6f666ff",
  "fffffaffaa76f632fffffff2f6227fff337fff777ff626fffffffbffbf7ff773f2f6a276f622ffffaf72f6",
  "f2ffffff7ff6a372ff2272f622f2f6237ffe22fff546fffffff64446fffffff99ff9f626f2fc44f4f66662",
  "ffdce8ffff44ff4444f41c44f99dd9ffffffff8460fcace8ff8ccff04e50fffffff2f440f20f42f206f0f7",
  "1773f1044462f766g13/beeaaffffff7626326e66fff63662efbeaa6f6f66ff262a66ff2673373f7f373f6",
  "62626666622effeafe266b2ffffffe6666e7f7f33e236f2e226236326f26ff7efffffffffef66ffeeeaffa",
  "fea7f2676efeefeff2772efbeea6f6f66ff366a6f3efe7f377fffffff6f66f26ff662ffbffffff772fffff",
  "f6f2662ff2f66ffffffef26e36faf6a41f7c5fffffff64645fbcefdc88fed7417f74446f5ffffff6f16a55",
  "f4fcfdf9f9d445e0555575f5f1715446ef5642687cf8e8f5466f5ffffffcf8e8df20f8542f645c20605454",
  "64540f5f0fffffff64444fadc8ac88fa85404104f4cf4f226224f14214f4f666f2e22541cf4511519fffff",
  "f400410ffffffcf8caf40c610ffffffcaac88f60f804f1f00c60401ffffff7af772fffffffe4644faeeeaf",
  "88fa87c04107c44f4fa26267f9464ff4ff5ff36227e3e26ff373b7f3519780f02fc6400ff8f8f7d5755fff",
  "fff7b1f117a1f027e5421fb84017b0440g144/c5f540fffffffeefccfeedc8ccafe9ffffff4465f4f6a762",
  "ffffff6f6ff64f2c424cbd4ffdbdd95fb5d14424c0ecffd8cfaccf44f650ffffff462442573f51d7ff59c6",
  "64454524f055f75g15/cdafcd8faf55151f4545fff7a72f5f1d2f6fff6fffffff459d4f5f151f7f151f4f0",
  "51f65f50fcffd8g13/c7150fffffff67372fc70f0f5d15ff45f548fffffff744fdffcc98cfcfa8554618ff",
  "fffff3662a4f54a8ff4f4c4f4408455c4c515d19ffffff4144086d6f28cfdc8f51571fffffff4f6408474f",
  "4c5344fcd35519f1ff0f"]

/-- Packed bitset 46 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask46 : Nat := sunMask% [
  "40fdfffffffff64cfffaccffc88fff540cff44fcfff22eff4f1cff4f4g15/511dff5f1dff400cffffffffc",
  "f8cff4f4effffffffcafcff420fff4f0cffc20cffffffff51f551fffffff64444facc88eaafaa540f10fff",
  "ffff226224f14204f4f44cf8c88663ef65ff51f5f1511400400642400dfdddf404610ffffff420400420f0",
  "0622622c2040141040062f7f2fffffff755f5ffffffc88ff85405f04445f4f337f34f15ff4f4ff45f15f14",
  "41df45555fd5f15f14005f0ecfdf8cf8dg14/5315f14ffff07337f3c205f14105f040fd41fffffff64c45f",
  "acc89c88fa9540c11444cf5f22e234f1f214f4f454f0c0f441c055f1d195f1d11400cf1642c01cf8c8f62f",
  "e3fffffff42fc01420f014f0c01c64c45ffffff51f568fffffff7666effffffd9fff8550438fffffff3373",
  "b5f15395f4f6c5f1f39551c2c5f15395f153955446c752428df8caf55467cffffff530428732f2a530428d",
  "3042951042873f773fffffff77777fbffbbfbbfbb77f733fffffff337337f3733ffffff7f3733777f77733",
  "73b7f37337337f3773733ffbfbf737733ffffff733733733f3373373ff337f3733733c9fdc8g18/c98fa8d",
  "d8c98cdccfcffffffcf9ca8cfcfcccf8c88cd9c8cd99d9fdf9d99c98c88edac88cf8f8fc9ce9g13/cb8f88",
  "cb8cf8cfcccdc98c8840f540g13/aeeeaeaafea5404505555f5f226f24f14604f4f444f0440441c4451155",
  "9ffffff40044064244fcf8ccf404650ffffffcecccc420f40420440c20441f10440g13/64f54feccdccccf",
  "fc5f4454ddddfdf66f764f54744f4f544f4454445c5455555dffffff44445464645fcfccdf4446f4ffffff",
  "46f454cecfdc46445fc6f45545445ff0f541fffffff66445faec89c8efa954641f4464f5f266234f74214f",
  "6f45cfec89447f05d9fd995f7511406401646401efeeaf406611g12/426f01426401c264014f64f1g144/d",
  "9fdd9g13/bdd99d99fb955f511ddddfdf337335f15315f5ff5df9d99555d555115195f15115115f1fdbd9f",
  "ffffff51571fffffff531511531f11531511d75555ffffff40f540fffffff64444facc88eaafaa5404104f",
  "44f4f226f24f1420ffffff4f0400441c04511519ffffff4f0400642400cfcccf404610ffffff420400ca8f",
  "88420400c2f40f41040051fdfffffffff75d55fbffbfd99fbd555d55ddddfdf33f375f1d35dfdfdd5f1d15",
  "55fd15511d1d5f1d15511d15753d15df9d9f515f15ffffff531d15531f1553fd15d31d15511d1551f7f1g1",
  "3/bdff9d99ff95597f1dddffdf7f7f75f97f15fdff55f97f1559ff55197ff5f97f15197f175b7f1df9fff5",
  "fd7f1ffffff5397f1ffffff5397f1d397f15197f1g13/64f4ffacf8fd88fff540f1f54fffff33f3f5f1fff",
  "5f4fff5f0f0f541f0f555fff5f1f1g13/df9f9f726f3fffffff520f0f520f0f722f2fd20f0f511f1f50f54",
  "0fffffff6454ffacd88d88fa85445545445f4f6676f5f15f0dfcfcc7f3733541d0455555d5f1511500500f",
  "fffffdf8d8f515711g12/520ff0520500d2050151050f44f544fffffff66444faec88ccefec5f24104464f",
  "4f226224f34204f6f444f2400443f04d9bd99ffffff513511642f00ffffff406610ffffff422400466f444",
  "22400caac894124f0f8f540fffffffe4544facd88cccfec5c0510fc45f4fb37334ff5204f4f445f15116e3",
  "f26591519ffffff4805006c2f00cf8d8f595711ffffff4a0500ca8f884a050fca0501ffffff72f7f2fffff",
  "ff6f666fffffffaffaa76f632fffffff2f6227ff7337fff777ff622fffffffbffbb7ff73372f62276f622f",
  "ffeaf72f6f2ffffff7ff62272ff2272f622f2f6237ff622fff540fffffff64444fffffff99ff9f62672f44",
  "4f4f22662ff9ce8ffff44ff4444f41c44f99dd9ffffffff0440fcacc8ff8ccff04650fffffff2f440f20f4",
  "0f204f0f31551f1044062f762g13/aeeaaffffff7626326666fff22622efbeaa6f6f666f262266fe267337",
  "3b7f373f622622662622effeaf626632ffffff666666733f336226f2e226236326f26ff76fffffffff6f66",
  "ffeeeaefafea7f2672efeefeff2662efbeea6f6f666f26626f3ef67f377bffffff6f26f26ff662ffbfff6f",
  "f672ffffff6f26626f2f62ffffffef26636f2f6240f745fffffff64645facefdc88fad5406f54446f5ffff",
  "ff4f16254f4f4fdf9f9d441e0555575d5f17154446f5642605cf8e8f4046f5ffffffca8e8df20f0542f605",
  "c2060545464540f5f0fffffff64444facc88c88fa85404104f44f4f226224f14204f4f446f2622441cf451",
  "1519ffffff400400ffffffcf8c8f404610ffffffca8c88f20f004f0f00c20401ffffff7af762fffffffe44",
  "44faeeaaf88fa87c04107c44f4fa26227f14207f4ff47f26227e3e267b373b7f1511780f007c2400ff8f8f",
  "7d5755ffffff7b1f117a0f007a0400fa0401790400g144/44f540fffffffeefccfeecc8ccafe8ffffff446",
  "4f4f62662ffffff6f6ff64f2440443c4fddbdd95f3551442440ecffc8cfaccf44f650ffffff462440573f5",
  "157ff51c664454524f055f55g15/cd8fcd8faf55051f4545fff7272f4f152f6fff6fffffff451d0f55151f",
  "5f151f45050f65f50fcffd8g13/47050fffffff67272fc70f0f5515ff41f548fffffff744fcfbcc88c9cfa",
  "8554418fffffff3662a4f5428ff4f4c4f4408455c0c515519ffffff414408656f08cfcc8f51571fffffff4",
  "34408474f4c4344f8d35519f1ff0f"]

/-- Packed bitset 47 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask47 : Nat := sunMask% [
  "50fdfffffffff64cfffaccffc88fff540cff44fcfff22eff4f1cff4f4g15/551dff5f1fff400cg10/8cff4",
  "f4effffffffeaffff430fff4f0cffc24cffffffff51f551fffffff64444fecc88eaafab560f30fffffff22",
  "6224f14204f4f44cf8c88663ff65ff55f5f1511400400642c00dfddff404610ffffff430420420f0263262",
  "6c6240143040072fff2fffffff755f5ffffffc88ffc5405f1445df4f33ff35f15ff4f4ff45f15f1461df45",
  "555fdff15f14045f4ecfdf8cfcdg15/315f16ffff47337f3c225f15105f051fd41fffffff66d45fbcc89c8",
  "8fa9540c11444cf7f22e275f1f214f4f654f0c0f441c455f1d195f1d11400cf1643c01df8c8f62ff3fffff",
  "ff42fe09420f014f4c01d64c45fffffff1f768fffffff7666effffffd9fff8550438fffffff3373b5f1739",
  "5f4f6e5f1f39f51d2cff15395f153955467c772468df8caf55567cffffff530428732f2a532428d30c3951",
  "242873f77bfffffff77777fbffbbfbbfbb77f733fffffff337337f7733ffffff7f3733777f777f377b7f37",
  "b37337f37f3733ffbfbf737733ffffff7337b373bf3b73373ff3b7f3777733c9fdecg18/c98fa8dd8c98cd",
  "cdfcffffffcfbca8cfcfcccf8c88cd9c8cd99f9fdf9d99c9ac98efac88cf8f8fc9ce9g14/b9f98cbacf8df",
  "cccdc98c8860f540g13/aefeaeaafea5404505555f5f226f24f15614f4f644f4648441c44551559ffffff4",
  "0044064644fcf8ccf404650ffffffcfeccc420f5042a440c24cc1f11440g13/64f54feccdceccffc7f4454",
  "ddddfff66f766f55f44f4f544f4654445c7455555dffffff45445474645fcfecdf5446f6ffffff46f454ce",
  "efdc56c45fc6f45545645ff0f541fffffff66445faee89f8efa954645f4464f5f666234f74214f6f45cfec",
  "89447f05dbfd995f7511406401646401fffeaf716611g12/626f01526401d266014fecf1g144/d9fdd9g13",
  "/bddb9d99fb955f511ddfffff37f337f55395f5ff5df9d99557d555115997f17115115f1ffbd9fffffff51",
  "575fffffff531511731f11531511d75555ffffff60f540fffffff64544facd8aeaafab5514104f44f4f626",
  "f24f3420ffffff4f0500441c04511559ffffff4f0400642400cfcccf404650ffffff420400ff8f88420680",
  "c2f60f71140051fdfffffffff75d55fbfffff99fbd5f5d55dddffdf33f375f1f35dfdfdd5f1d1555fd5551",
  "1d1d5f1d15515f15753f15ff9d9f515f15ffffff531d15533f5553fd95d71f15511d1551f7f1g13/bdff9f",
  "99ff95597f1dfdffdf7f7f75f97f15fdff55f97f155bff55197ff5f97f15197f175f7f1df9fff5fd7f1fff",
  "fff579ff1ffffff5397f1d397f95197f1g14/4f4ffacf8fd88fff550f1f54fffff33f3f5f5fff5f4fff5f4",
  "f0f561f0f555fff5f1f1g13/df9f9f726f3fffffff520f0f520f8f722f2fd20f2f513f1ff0f540fffffff6",
  "454ffeed88f88fe8544d557445f4f6676fff15f0dfcfcc7f3733541f0455555d5f1511500d00ffffffdf9d",
  "af515711g12/520ff0560500d3054171052f66f544fffffff67445faee88ccefec5f24184464f4f22e324f",
  "3c204f6f644f2400463f24d9bdd9ffffff733515742f00ffffff416610ffffff422600466f44422444caac",
  "994124f0f9fd40fffffffe4544ffcdc8cccfec5c1d50ff45f4ff37334ff5205f4f445f1d156e7f26593519",
  "ffffff4805006c2f00efcdcf5d5711ffffff4a0500da8f8a4a054fca2501ffffff72f7f2fffffff6f666ff",
  "fffffaffaa76f632fffffff2f6227fff337fff777ff626fffffffbffbf7ff77372f6a276f622ffffaf72f6",
  "f2ffffff7ff6a372ff2272f622f2f6237ffe22fff546fffffff64446fffffff99ff9f626f2f444f4f66662",
  "ffdce8ffff44ff4444f41c44f99dd9ffffffff0460fcace8ff8ccff04e50fffffff2f440f20f42f206f0f7",
  "1773f1044462f766g13/beeaaffffff7626326666fff63662efbeaa6f6f66ff262a66ff2673373f7f373f6",
  "62626666622effeaf6266b2ffffff66666e7f7f336236f2e226236326f26ff7efffffffff6f66ffeeeaffa",
  "fea7f2676efeefeff2772efbeea6f6f66ff366a6f3efe7f377fffffff6f66f26ff662ffbffffff772fffff",
  "f6f2662ff2f66ffffffef26e36faf6a41f7c5fffffff64645fbcefdc88fed7417f74446f5ffffff6f16a55",
  "f4fcfdf9f9d445e0555575f5f1715446ef5642687cf8e8f5466f5ffffffcf8e8df20f8542f645c20605454",
  "64540f5f0fffffff64444fadc8ac88fa85404104f4cf4f226224f14214f4f666f2e22541cf4511519fffff",
  "f400410ffffffcf8caf404610ffffffcaac88f60f804f1f00c60401ffffff7af772fffffffe4644faeeeaf",
  "88fa87c04107c44f4fa26267f1464ff4ff5ff36227e3e267f373b7f3519780f02fc6400ff8f8f7d5755fff",
  "fff7b1f117a1f027e5421fb84017b0440g144/45f540fffffffeefccfeedc8ccafe9ffffff4465f4f62762",
  "ffffff6f6ff64f2c42443d4ffdbdd95f35d14424c0ecffd8cfaccf44f650ffffff462442573f5157ff59c6",
  "64454524f055f75g15/cdafcd8faf55151f4545fff7272f5f1d2f6fff6fffffff451d4f5f151f7f151f4f0",
  "51f65f50fcffd8g13/47150fffffff67372fc70f0f5515ff45f548fffffff744fdffcc98cfcfa8554618ff",
  "fffff3662a4f54a8ff4f4c4f4408455c4c515d19ffffff414408656f28cfdc8f51571fffffff4f6408474f",
  "4c5344fcd35519f1ff0f"]

/-- Packed bitset 48 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask48 : Nat := sunMask% [
  "fffdg10/cdg23/dg10/9dg46/9dffffcg23/bfffffeg12/55bg14/de9bg32/dfffffbcfafffffeg20/bdff",
  "ffddffffde9ag14/bf3effbf3fffffffffb67ffffff6g11/7g20/dff6ffffffff9fffffdffeff9ff7fffff",
  "eg26/dg32/7ffffffffeff6fffdfdffffffffefdfffcecdffcfedffffffffcdg10/dfffffdfedfffcfffff",
  "dddg15/efffffdffffddg24/efffdfedffeeeg10/76g10/67g41/eg10/deg16/67ffff5g36/6g10/77g16/",
  "7g35/73fffffffffb7f3g15/7bbfff7ffffbff7ffbfffffffbbg14/bffbffffffffbffffff73bfffdeg21/",
  "cfecfffffffffdg11/dffffffccffcefefffdfdg15/efffffdfdffdfffffcedg18/effffffffeefffffefe",
  "fff750g33/7g10/b77fffff76ffe6fafffeddg20/efffff9effffcefcg14/aff2ffbf50ffeefbfff773g14",
  "/cfd4ffcfddffcffcffffffffddg16/dfdcffcffffffdfcg15/75g10/dfffffffeg17/effdg11/e7fffffd",
  "41fffffffff555ffeea9ffefefffffffffecg11/4g18/ddfffffffff777fffecffff5f7fffeffffeebg15/",
  "ef23ffff01ffeeabg176/dg29/dfffffddfffffdg23/dg10/dg23/dg162/dg10/ddg10/dffdffffffffdff",
  "dg14/dfddfffdf7fffdg12/3fffff5fffbfffff9g23/bff7g14/bf77fff7f3g17/bg26/9ffffffff7g21/7",
  "ffffb7fffff7f7ff9fffffdffbg23/7ffbg25/5fffefafffcg35/cfffffffcg11/bg15/9g23/efefffbf2f",
  "ffefafffbf3g16/77g22/5g10/b5g10/b7f3fffffdg10/bbffbf3fffffffffbg29/bf3fffbfffffb7bffff",
  "7f4fffffffff5f7fffff9fffffcfffffffffefefffffffffcfffffffdg26/b7ffffbg12/efcg23/4ffbeff",
  "ffb6f2fffddfffffffffe55fffefcfffefecfffffffff5f4fffffffffdffffff4fffbdg22/b76fffaffdff",
  "fdg22/afeaffbf6fffaffbg11/6fffffffffef6g10/eeg22/7fffff7g24/7fff7eg16/efeg16/36fffffff",
  "ffefffffe6efff54g33/d5g11/effffffcfffd4fffffccg15/b6ffffbdg10/dfdg15/bf6fffffffffbffff",
  "fb6fffff7f6g14/eeg16/e6g10/beg11/6fag15/7fffff6ffffeffffffeffffeg20/3ffbffffffffbffaff",
  "2g14/eff6ffffefffefefffffffffeffeg16/66fffffag29/7g28/77ffffffffefebffef6afff7f5g14/df",
  "fdffdg11/c7f5fffffffff7ffffdg26/7ffffffffa7ffff9effffeg17/affffffff5fffffffff6f7fff5g1",
  "1/454ffdeffffcfefffffffffdff5fffffffff6fffffff7ffeefffffcfcg16/dfffffffffdcffffcefcg14",
  "/eff7ffdf4dfffeeg10/772ffffffffe676fffefbfffffeffffffffc6f6ffffffffd6fffffff7fff6f3g15",
  "/7fbffffbfffeff7ffdg25/32ffdg11/e672g291/7g22/eg11/c7g10/dg35/b7g52/b7fffff7g10/e6g35/",
  "eg10/e6fffffeg52/eg21/"]

/-- Packed bitset 49 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask49 : Nat := sunMask% [
  "fffdg10/eg89/eg23/bg36/eg70/bg29/bfffffbg32/7g47/7g65/7ffffffffeff7g14/efffffeeffffeg9",
  "7/eg10/eeg11/7g10/e7g71/7g53/7g66/7g16/bfffffffffbff7g10/bg35/3g27/effeg21/dfffffffdg2",
  "7/eg16/eeg29/efffffeffffff50g46/7fffff77ffeffag26/eg29/afffffff52fffffbffff73g14/eff4f",
  "feffdffeffeg29/dg28/7g18/eg32/efffffff41fffffffffd55ffeefdffeg24/eg30/77fffecffffff7ff",
  "ffffffeebg23/03g219/dg227/dg11/dg42/ddfffdf7g16/7fffff5fffbg29/bg20/7g86/bg73/dfffefaf",
  "ffeg55/bg39/efefffffafffffag23/7g34/dg30/bbffbf7g39/bg11/bfbffffffcfffffffffdg13/cg29/",
  "dg45/efcg27/efffffefbfffdg10/edg35/dg11/dg22/bfffffeg29/afffffbg30/ef6g34/7g30/7ffffeg",
  "16/efeg27/efffffe6ffffdg47/eg11/dg28/bg31/6g15/befffffff7g59/bg62/bg14/7g14/eff6ffffff",
  "ffeg31/7ffffffeg29/7g44/ef7g24/dg68/eg11/eg17/eg18/ef7fffdg12/5g42/7g28/dg18/dg22/5g17",
  "/7fffffffffef7ffffeg29/eg72/7g17/7g375/bg53/bg147/"]

/-- Packed bitset 50 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask50 : Nat := sunMask% [
  "g14/eg83/bdffffeg23/bg36/eg70/bg29/bfffffbg74/effbff7g65/7ffffffffeff7g148/6g53/eg83/7",
  "g63/bff7g26/bff7ffbg43/3ffffdg22/efecg21/dffffffcfffeffeg21/eg16/eg20/eg15/effffff76g4",
  "6/7fffff7effeffeg32/bg23/aff2ffbf51g10/73g14/effcffeffdffeffcg29/cg28/7g10/dfffffffeg1",
  "7/eg14/efffffff61g10/ddffeef9g27/cg35/ecffffff7ffffffffefbg23/11g219/dg227/dg54/ddfffd",
  "g18/7fffffdfffbfffffbg23/bff7g14/bff7g86/bg11/bg61/dfffefafffeg35/eg19/bg41/efffffbg11",
  "/7g52/dg30/bbffbf3fffffffffbg29/bf3fffffffffbfbffffffcg23/cg21/cfffffffdg32/bg38/cffff",
  "ffffbefbfffdg47/dg11/dg35/dg25/eg23/6g11/eg10/eg23/7g35/eg18/eg33/e6ffffdcg46/effffffc",
  "ffffdg23/effffbg31/6g15/befffffff6g15/eg29/eg13/eg21/eg11/eg25/3ffbg11/ag17/effeffffef",
  "ffefeg29/6ffffffeg58/77g14/efeg24/dg59/7ffffffffafffffbfffffeg17/ag18/ef7fffdg12/dg71/",
  "dg36/7ffff5g17/73ffffffffeffefffffbg41/7g17/bffffbfffeg31/73g16/73g374/bg53/bg147/"]

/-- Packed bitset 51 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask51 : Nat := sunMask% [
  "g14/cdg34/9dg52/eg23/bg18/7g16/deg34/dffffffeg40/dg330/77g82/e7ffff5g47/77g52/73ffffff",
  "fffb7g18/bbffffffffbg14/bg14/bffbffffffffbffffff73bg26/dffdg21/dffffffdfffcefffffdfdg2",
  "1/dfdffffffffcg36/eg52/bg11/effffffffdg50/affbffbffbffeffbfffffbg14/dfffffdfddffdffdg2",
  "6/dffdffdffffffdfdg16/5g39/dg12/7fffffd79fffffffff55dfffef9g27/4g18/ddg10/7ffffedffff5",
  "g12/bg17/3fffff9bg225/dg23/dg10/dg23/dg162/dg11/dg40/dfddfffdfffffdg12/7fffffdfffbg29/",
  "bg17/bf7ffffffbg17/bg26/9g42/7g10/dffbg52/5fffffffffdg35/cg19/bg47/bfffefbfffffbg16/77",
  "g33/b5g10/b7g18/bbffbf3g45/bfffffb7fffffffdg17/bfffffdg21/cfffffffdg26/bfffffbg41/beff",
  "ffbefbfffddg17/dffffffdg21/dffffff5g36/dg63/eg36/7g82/efffffe7ffff5g47/eg10/dcfffffdg1",
  "6/beffffbdg10/dg17/bg11/bg12/7g17/eg29/eg35/eg37/bffbffffffffbffaffbg14/eg43/7g75/efff",
  "ffeffffffffdg17/dg27/7g41/7g47/6g150/7fffffffffef7g33/dg37/bg35/7fffdg11/ef7g292/7g82/",
  "bg53/b7g146/"]

/-- Packed bitset 52 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask52 : Nat := sunMask% [
  "g14/edg23/dg10/bdg52/eg23/bg18/dg17/eg41/dg28/bdg28/bfffffbg11/befffffff7g11/7g47/7g65",
  "/7g26/efffffeeffffeg60/eg47/eg12/7g83/7ffffdg36/7g11/7g66/3g16/bbffffffffbg14/bg14/bg1",
  "9/3bg26/eg12/dg11/dfffffffdffeg30/dfdffffffffefdg28/efffffeffffff55g44/bf7fffff77ffeff",
  "bg38/eg17/afffffbf53fffffbffff73g16/d5ffffddg15/dg19/dg28/5g58/d71fffffffffd55fffefdg1",
  "5/cg11/eg30/77fffedffffdf7g10/bg17/7fffff33g219/dg29/dg197/dg11/dg42/ddfffdf7g16/7ffff",
  "fdfffbg29/bg17/bff7g50/bg109/5fffffffffeg55/bg39/efffffff3fffffbg23/7g22/dg11/dg13/3g1",
  "6/bbffbf3g39/bg11/bffffffff5g23/dfffffffffeg19/dg75/efffffef3fffdg35/dg11/dg11/dg95/eg",
  "36/7g82/efffffe7ffffdg35/dg11/eg11/dg22/bfffffbg29/bg26/7g14/eeg17/eg25/bg21/eg40/bfff",
  "fffffbffaff3g14/eff7ffffffffeg31/77g80/eg44/5g89/7fffffffffef7fffdg11/c5ffffeffffeg14/",
  "5fffffffffeg10/eg25/dg15/eg17/efffffff5g17/7fffffffffef7g71/bg35/7g15/eg497/eg81/"]

/-- Packed bitset 53 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask53 : Nat := sunMask% [
  "dbg12/eeg27/bffffdf9eg20/55dfffffffffd5dg17/eg10/bffff578fff7f9g15/51f7f9fffffffedefdf",
  "edef9g21/6fbffffff7fdfffef9fffffffff5ff7ffffbfff519ff96fbff9ffffffffdff9fffffffbf7ff4f",
  "9ffb6fbfffffffffefbefbg24/eg18/3g22/46ffff55g10/53g40/7g11/7g150/1f779ffffffffeeefffff",
  "ffddg17/3f7fb5f97fd5fdf6f7f9g14/dffbf7b55d77d77e669fffffff5ff7dffffffffa66f77af6fffa67",
  "fffffff7ff76b73f77bg13/bfffbg19/3f7bbfff73fffffff7fb7ff77ffff7ff77fffffff73b7ff7fbf3bf",
  "ffffff3fffbg12/77bffb7fbf3fffffff7ff73bcdg22/cdcfedg18/cfffedcfdfcfff9effcdffcddddfdff",
  "fbfbbffbffbefae89fffffffdcfbg15/9ffbefaeffffffffdffe9dg47/bffbffd6fdfff6fffff66ffff7dd",
  "ffdffffff73bffb64g24/efff6f8ff96faff9ffffffffdffbg14/dfdffffeddeddffdg13/7ff7fffffff4f",
  "dffdefdeff45fffdfddfddffffff55f75d75f75ffffffff7g13/65fcffffd7fd6ffffffff5ff65ffff7f9g",
  "10/ddffeed9fdfffdg13/6e6fb4ff63dcfffedffffff45ffcddfffddffff3b55ff1975f719fffffff3ef3g",
  "13/66ef69ffff19ffffff4feefdg144/d9fff9g13/bfff9dddg16/3fffb7fd7fd5ffffdfffffff5fffd75f",
  "7fdffbffb5197f9ffbg10/5dg10/bb7ff7f9fffffd7f9g12/75f7dfffffffffdfdfffffdg20/7f7ff7ff7f",
  "fffffff7fd7fff5ffff55d7dfffffff5fd7dg14/5dfdg10/7dg19/7fdfff71g41/3ff7f5fdf3dffdfddfff",
  "ffff5fffd55df5dffbf7f51dfdd75bf1dfffffff9df9dfffffffbbf7f77bffdg12/5f9f1df5f7fdg19/ddg",
  "16/7f7ff5f97ff5fdffd7ff7fff5fffd55d7fffffffbd9bff975f7fdffffffffdffdg20/97f9ffffff5ff7",
  "f9g16/cfffffffdceg16/bff3f5fdfff5fdfffffdfff5effef5ddfffffbfbg32/aafcf5e9fefffafbfffff",
  "ff5fbf1ffaff7bfffffffeefeffefffffdg24/bfffdfffcd7fbfff5fffcf5dff5dffbf3b59bf1dg13/9ff1",
  "9g12/deaff97faf3bffffff7faf2ff6ff5dfffffffefecffaff8dcfffedg13/2fe3fcffead5fff7defbeff",
  "67ffefddffddffffff73ff1d7ebf0dfffffff1ff1g11/5f4eff6deffe7dffffff4fbffdfdff5dg10/cdfff",
  "fcfccffedg15/73f4ff76f5fff4d7g11/5df75dg12/ecff0dg10/1dfffffffaf74fdeffff6ff77g13/7eg1",
  "1/efeeg26/af62bffff7f7fff7ffff6g21/bf7bbfef6abg11/bfffffffff6eg10/6bbffffff7ffe6bfff75",
  "ffffffffececg26/6e67bfffefdffffcdffd6fffeffcffddfddffffffffd779fcaefffffffff0ff59fffff",
  "ffaf6eff6af6bg14/8ecf63f7g15/bfeg21/6fefbefbeffeg11/6fffff77f7ffffbfff77b7ff76fefbg20/",
  "e6ff7ffffbefb6ffffffff6fa6fb6ff7g10/efeffffeefffefeg15/e77feffeef6fff6fffffff6g17/7ff7",
  "ff6ff6g22/e66fffef7g13/efefefc9fffdg13/bcefddccffdg18/6f96fd5fdfffff9fff44fffd55d7ffff",
  "bfff55fffde4a6fffffffffdeg11/aefffe8g15/cffefdg144/7aff7bg14/efebfeffeg14/befff7f9ffdf",
  "ffffdffbg17/bf3bf99f9bfcef19fffffffdff5dfffffffbbfdfff9f7b7fdffdffffff7faf6bg144/cff7f",
  "ffffffffefffffeeffffceg27/eg11/4efffffdg10/5ff7fffeg23/ef6ff57g16/4fe6ff7ff7g20/ddg17/",
  "7f7bfffffag13/77fffffff7dfffffffffb79fe5f78g21/bfefffffff6ff7bfffffffffb7g146/"]

/-- Packed bitset 54 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask54 : Nat := sunMask% [
  "dg13/eg36/eg32/dfdg17/eg21/7g17/5ff7fdg14/deg32/7g29/dfdfff7g26/7ff5fdfff7g41/eg59/dg4",
  "1/7g11/7g152/77g49/7g38/7g23/77g19/7ff77f7g59/7ff7g20/7ff7ff7g29/7g17/7ff77g25/efcffdg",
  "18/cfffffefffffffdg41/cg17/dg15/dfffddg54/6fffff6g29/6g25/efff6fcfff7ffffdg26/dfffffff",
  "fdefdffdg24/6g29/5ff77g28/77fefffff7fd7ffffffff7ff7fffffffdg11/dffeefdg24/4ff6ffeg29/5",
  "fffdffff7g10/ef7g13/6fef7dffff5dffffff6feeg172/dg21/7fdfff7g29/5fdg17/dg23/dffdg156/7g",
  "81/7f5fdfdf7g27/7f7ffffdg12/5fdffdfff7g22/dg21/5fd7ff7fffff7ff7g20/dffffffff7g10/dg24/",
  "7ffffffff5ff7g26/dfeg23/dg11/dg53/efdfdfdg15/dfff5g85/5fff7g31/dfffff7fff7fffffff7fff7",
  "fffffddg16/ddcffffdg21/eg66/dg10/efdffffffdfffffffffdg17/dg25/5ff77f7fffff7g45/7g10/75",
  "fdfffff7ff7g14/7g51/7f7g32/7g41/6ffffffff7ffe7ffff75g46/eg10/d6g22/d7g18/7g10/6ffffff7",
  "g15/deff7g20/eg62/7g31/efff7ffffffffeg10/efff6ff7g10/effffffeffffeg27/6g29/7fffff6ff7g",
  "22/e67fffff7g13/efefffeg19/dffddfdg21/effeff7fffffffdg21/5fffffefe7g10/eg11/efffffcg15",
  "/cffefdg144/7g47/7fdg35/dfffffeg13/7g15/df7f7fdfffffffff7fff7g145/dff7g22/eg27/eg29/5f",
  "f7g50/4fe6ff7ff7g84/dfeg35/6g14/7g146/"]

/-- Packed bitset 55 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask55 : Nat := sunMask% [
  "dg50/eg20/55g10/d5g34/5g24/dg15/dfefefdg30/7g30/5fffd7ffffdg21/7g50/eg18/7g23/6ffff55g",
  "10/dg53/7g150/5f7g39/7ffff5ff7fd5fffeg25/55f7fdf7f6eg23/ef7fffeffffeffffffff7fffeg146/",
  "dg22/edcfedg18/cfffedcfffcfffdffffdfffddfdfdg13/efffddg26/dg15/dfffddg53/d6fffff7fffff",
  "feg23/cg24/efffefcg35/dffffffffdeg18/7g10/4ffffdfffffffdfffdfddffdg13/5f7g23/7ffcffffd",
  "ffdg35/eeddfdfffdg15/effdffffdcfffedfffffffdfffddfffddfffffffdffddfdffddg24/efefedg12/",
  "efeeg169/dffdg16/7ffff7fdffd7ffffdfffffff7fffd77fffdffffff77dffdg38/dffdg13/dg12/dffff",
  "fffdg39/dffffdffffdddg11/dg53/dg46/7g14/ddfffffff5fffdg12/55dfdd7dffdg25/7g17/5fdffdg2",
  "6/dg21/dfdfffdffffdg11/ddfdfffffffffdffffdfffffdg32/dffdffffffdg29/dceg21/dfdfffdfffff",
  "ffdfffffffffdddg40/eefefdfdfeg13/dfffdg14/eeg10/dg28/dfffcdg12/5fffddffffff7g35/dfeffd",
  "ffeg11/efeg20/effefcfffedg13/6feffcffeed5ffffdeffefff7ffffddffddffffff77ffff7ffffdg24/",
  "4fffedeffefdffffff4ffffdfdg15/dffffdg25/5fffff5ffffd7g11/5dfffdg16/ddg24/dg23/7g12/eg2",
  "9/ef6efffffff7ffffffff6g23/7g30/eg19/7ffeeffff7g39/6f6fffffefdffffddfff6fffeg19/7fdg25",
  "/ef6eg25/77g19/eg21/6feg26/77g10/77fffffefeg22/eeff7ffffffffeffffffff7fffff7ff7g41/7ff",
  "ffffff7g29/7ffffffff7g23/7g26/cdg21/ddccg21/efdefddfffffffdffffeffffdddfffffffffdffffd",
  "edeeg22/eg21/dffefdg144/7eg18/efeffeffeg19/7fdffdfffffdg26/dfdffcefddg26/dfffffdffffff",
  "fff7fffeg145/cff7fffffffffefffffefffffceg27/eg12/efffffdg13/7g50/cfeeff7ff7g41/7g21/7f",
  "ffffff7g12/dfe5f7dg31/eg161/"]

/-- Packed bitset 56 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask56 : Nat := sunMask% [
  "g159/efdfffeg53/7g13/dfffffdg45/eg335/7ffffdfffffdfffffdg23/d7ffffe7g28/effffffeg11/7g",
  "47/7fffff7g89/7g28/dg31/dfffdfffffffddffdg17/efddg45/eddg56/dg59/efffffeg43/dg70/7dg22",
  "/eg11/eg325/dffdg23/d7fffffffdg11/dfff7fdffffffffd7fdg38/dffdg15/7dg17/dg39/dg11/d7g10",
  "/d7g106/dfffffdfddg11/dg14/dfddffffdg45/dfddg26/dg23/dfffffdffdg11/dffdg14/dfffffdg98/",
  "dfffffdg17/dg67/dg15/eg43/ddg10/dffffffdg10/dg33/eg17/efffffffdg10/eg35/efffffffdfffeg",
  "24/ddfffffdg33/efdg11/dffffdg17/dg35/dg35/ddg63/eg29/7g17/6g23/7g29/eg23/efffff7g10/ee",
  "g28/e6fffffeg11/6g23/7fdg27/eg47/eg23/eg70/eg12/eg11/efffff7g10/effffffeg22/effffffeg3",
  "5/7fffff7g22/eeg22/eg24/efdg65/dg27/eg23/efdg188/efffffdg35/dfdfffefddg32/dffdg159/7g1",
  "6/eg66/7g29/eg22/e6g47/7g29/7g18/dg193/"]

/-- Packed bitset 57 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask57 : Nat := sunMask% [
  "g149/dg11/dffdeg34/dg38/dffffffffdffdg327/7g54/7g23/7ffff77ffff7g47/77ffffffbg45/73fff",
  "ffffffb7g23/7ffffbg14/bg14/bffbg15/73bg26/dffdg28/dfff9effffffddg10/bbffbffbfffffdffff",
  "ffffcfbg15/bffbg15/e9dg50/bg35/bffbg26/efffffaffbffbg11/dffbg14/dfffffffddg32/dffdffdf",
  "fffffffdg15/75g29/5fffffffffdg353/dg53/dg23/dg209/dfffffdfddg22/7fffffdfffbg23/bf7fffb",
  "g17/bf7g27/dg23/97g11/7g29/7g10/dg23/9g12/7g18/dg33/dg65/afdfffbfffffffbg11/9g59/ddg10",
  "/dg11/bbffff1g36/bg16/7fffffddg10/dg12/dg21/effffff7dg28/7fffbg13/7g17/7ffffffdfffffff",
  "fbfffffffdg17/dffffffdg22/7fffff5g36/dg63/eg36/7g34/7bg52/e7ffff7dg10/eg35/eg10/d6ffff",
  "ffdg16/7ffffbg13/5g10/effffbf7g22/7g17/eg29/eg35/7g28/eg11/bg11/affbfff7g10/effffffeg2",
  "9/effffff7g34/7g22/ee7g21/effffffffdg17/dfffffdg21/7g41/7g47/efdg167/bg26/9g11/bg20/bf",
  "fbfbbffeg13/7g21/dg11/af7bg291/7g83/7g53/7g146/"]

/-- Packed bitset 58 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask58 : Nat := sunMask% [
  "g305/dg23/dg17/dg11/dfffffdg11/dg47/dg11/dffffffff7f7ffffffdg22/7fffdfffff5ffdg14/5ffd",
  "g14/7f7dg22/7fffff7g22/7g40/77ffff17ffffff7fff9g18/77fffdfffffa7g28/2f7fffbfffff8fffff",
  "f67g150/dg20/dg24/ebfffffdfff9effffff9dg10/bffffffbffafd9ffffffffcfdg15/bfbbffffffffdf",
  "ddff8ef9g38/5fffff6fffff3g17/3fffff5g11/9g17/5g11/efffff2fffffbfffffefffff9g19/5fffffd",
  "g23/7ffff7g12/dfffff7g17/dfffff5g35/dffffedg339/7fffff57ffff5g11/7ffffff7g10/dg17/5g11",
  "/7fffff7fffffdg18/7dfffffffff77dfffffdg15/d7ffff7g17/dfdfffffffffd7g10/dg17/dfdfffffff",
  "ff7g25/dg39/dffdffff7fff1fffffdffdffff9fffff5g11/7fffdfddff3f5fffffffff5f9dffffffff3f7",
  "fff3g11/9f9dff9f1dg23/9ffdg11/dffdfff7ffff97fffffffdffffffffbffdffd7fffff7fffffffdfff7",
  "f9ffffffffdffdg20/bffbff9ff9fff7g18/5g29/3fff5fffff5g11/3fffffdfffffff7g33/afffff3fbff",
  "fffbfffafbg22/75ffffff9ffdg11/dffdfff77fffd7ffffdfddffbfbfffbf1ffff7fdffffbfff9f9g17/3",
  "bg14/bffbffffffff9fdg11/ddfffffffff7dfffeg17/66ffff7f7ffffeffffff7dfffedfff7f7dg16/ddf",
  "f6f5fffffffff7f7g15/6f7fffffddffeeddffe7ffffffdg17/ddg22/7fffff7fffff5dg10/3g17/bfffff",
  "fdg11/dg16/bg11/ddg11/bg39/7bbffff3fffff7ffffebg23/bbg17/bfffffffffeg17/efffffe7bfff7g",
  "10/7g36/eg11/effffbffdfffffdffffffffbffdffaff9ffffffff6ff9fffffffffeffff2ffbffbff9ffbf",
  "fbfffffffff7g17/eg16/66fffffefffffeffff7g17/77fffff7g13/bffffffff6ffbg20/bffbffbffbffa",
  "6fbfff7g17/eg22/effffffeffffff7ffffeg29/77g21/6e7g16/effffeffffffffdg15/efdg15/eg31/dg",
  "17/dg17/dfffffffffeg13/dfffffdfffefdg158/7f5g21/cfffffefffff9f7fffffffffbfbfffbf3fff7f",
  "ffffff7fff9f9fff6f5g11/5g21/dfffffff9fff8fdg309/eg17/efffffe7ffff7g19/dg10/7g12/dg21/7",
  "g17/efdffff7g146/"]

/-- Packed bitset 59 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask59 : Nat := sunMask% [
  "g634/7fff9g18/77fffffffffe7g28/af7fffffffffaffffff77g150/dg20/dg31/dfff9effffffddg10/b",
  "ffffffbg14/cg17/bffbffffffffdffdfffeg52/bg35/bg17/dg11/efffffafffffbfffffefffffbg19/df",
  "ffffdg65/dg447/dg23/dg31/dfffffdg39/dg41/dfdg75/dffdffffffff9fffffdffdg10/dg11/7fffffd",
  "dffbg11/df9dffffffffbf7fffbg11/dfffffbf7g39/dg11/97g29/7g11/7g10/dg23/bffbffdffffff7g1",
  "8/5g33/dg31/7g33/afffffbfbfffffbfffefbg22/77ffffff9g27/7ffffffddffbfffffffdg11/bfffbf9",
  "g36/bffffffffbg14/dfffffffff7g23/eg11/efffffffdg11/dg63/efffff7ffffffdg17/dg29/7fffff5",
  "g29/bffffffdg11/dg16/bg12/dg58/7g35/bg28/eg17/efffffe7g52/eg11/eg22/bffdffbg14/9ffffff",
  "fffeffffbffbffffffffbffbg27/eg16/e6g11/eg29/7g46/bffffffffbffaffbg21/eg29/effffff7g34/",
  "7g22/ee7g16/effffeffffffffdg17/dg15/eg49/dg27/eg19/dfffeg162/7g21/eg11/9g11/bg23/bf9g1",
  "7/5g21/dfffffffbfffag329/eg42/7g52/effffff7g146/"]

/-- Packed bitset 60 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask60 : Nat := sunMask% [
  "g621/7ffff9g11/9g18/7ffffdfffffe7g28/eg11/9ffffff7g172/dg24/ebfffffdfff9fffffffddg10/b",
  "ffffffbffafd9g28/bbffffffffdfddff8efdg38/dfffffefffffbg35/bg29/efffffefffffbfffffeffff",
  "f9g19/dfffffdg23/7g23/7g23/5g35/dfffffdg345/d7g23/7g10/dg41/dg18/7dg11/dfffffdg15/d7g2",
  "2/dg12/7g10/dg55/dg39/dffdffffffffdfffffdffdg10/5g11/7fffdfddffbf5g21/bf7g17/ddff9f1dg",
  "26/dg11/dffdffffffff97fffffffdg11/dfff7fffff7fffffffdfff7fbg32/bffbffdffffff7g48/3fffd",
  "g31/7g33/bfffffffbfffffbfffag32/9g22/7g11/ddg10/7g17/9g36/bg10/dg11/dg34/effffff7ffffe",
  "ffffff7dfffefffffffdg16/ddffff5g29/7ffffffdfffeddg10/dg41/7fffff7fffff5g36/dg28/bg11/d",
  "dg52/bbffff3g10/eg24/bbg27/eg17/efffffe7bfff7g47/eg11/eg22/bffdg27/eg10/bffbffbffbg27/",
  "eg16/eefffffefffffeg43/bg32/bffbffbffbffaefbfff7g17/eg22/effffffeffffff7g34/77g21/ee7g",
  "16/effffeg24/efdg15/eg77/eg19/dfffefdg182/cfffffefffff9f7g29/7fffdfdfffef5g33/dfffffff",
  "9fffafdg309/eg17/efffffe7g24/dg23/dg39/efdg151/"]

/-- Packed bitset 61 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask61 : Nat := sunMask% [
  "g329/dg17/dg11/dfffffdg59/dg22/7ffffffdg22/7fffdg23/dffdg16/7g23/7g69/77ffff5g11/9g18/",
  "7g10/a7g28/6g11/9ffffff7g172/dg24/effffffdfff9fffffffdg21/afd9g28/bbffffffffdfddfffffd",
  "g38/7g11/7g109/7g29/7g47/7g381/7fffff7fffff7g11/7ffffff7g40/7g43/dfffffdg41/dg143/bfff",
  "ff7g11/7fffffffff3f7g21/3f7g23/3g24/bffdg14/dffffffffd7fffffffdg11/dffd7fffff7g11/7fbg",
  "38/dffffff7g48/3fff5g17/7g13/7g33/bfffff7fbfffffffffag32/dg17/dffff7g11/ddg10/7g65/dg4",
  "5/77ffff7f7ffffeffffff7dfffedffffffdg20/7f5g27/7f7fffffdffffeddfff7g48/7fffff7fffff7g1",
  "1/7g24/dg28/bg71/7g64/eg24/7g52/eg11/efffffffdfffffdg39/eg16/bffbg27/eg16/6ffffffeffff",
  "feffff7g17/7g20/bg41/bfffffbg21/eg22/effffffeffffff7ffffeg30/7g40/eg29/efdg47/dg45/eg1",
  "9/dfffffdg182/efffffefffffdf7g21/7fffffff7fffffffff7fdg33/dfffffffdg333/efffffe7g70/7g",
  "171/"]

/-- Packed bitset 62 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask62 : Nat := sunMask% [
  "g329/dg17/dg17/dg11/dg77/dg26/dg23/dffdg124/7fff9g18/77fffffffffe7g28/bf7fffffffff8fff",
  "fff77g171/dg31/dfff9fffffff9g21/affbffffffffcg17/bfbbg17/bg50/7g23/dg11/bg17/5g17/bfff",
  "ffbg31/dfffffdg28/7g36/dg41/dg351/7fffff7g47/7g53/7fdfffffdg39/dfdg39/dfdg101/bg17/7ff",
  "fffffff3g11/7fbfffffffff3f7fff3g19/7g24/bg17/dffffffffdffffffffdg14/dffffff7fffffffdff",
  "f7g10/dffdg20/bffbffdffffff7g18/dg33/5g23/dfffffff7g33/afffff3fbfffffbfffeg32/dffdg14/",
  "dffffffffd7ffffdfddg28/dg45/dg47/77g19/dg11/dg20/7g11/7g17/7g18/7g54/7g17/bg17/bffffff",
  "dg11/dg16/bg71/7g64/eg24/7g52/eg11/eg13/dg17/9g21/eg13/bfffffbg27/eg16/6g12/eg22/7g20/",
  "bffffffff6ffbg20/bffffffffbfffffbg21/eg29/effffff7ffffeg54/7g96/dg17/dg27/eg19/dg164/7",
  "f5g33/dg11/bfbfffffbfff7g13/9fff7g13/5g21/dg419/7g24/7g146/"]

/-- Packed bitset 63 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask63 : Nat := sunMask% [
  "g305/dg11/dg11/dg17/dfffffdfffffdg17/dg57/dd9g10/dfffee99g15/dg10/9fffffdffdfffcffffff",
  "fdg10/bbffeeffffbg25/dfffbfffffffbfffeeg66/7g11/bg10/73ffffe7ffff5g23/cffffff3fffffbff",
  "fffbffff73g150/dg20/9fbdfffffffffdg11/dffffffddff8efffffe9dg10/bbffaffffffdg10/cf9g15/",
  "bg11/ddfdfffffbfffffdg35/dffffffff3g11/effbfffffdff7g11/bff9g14/dg11/efffffafffffbffbf",
  "fdffbff3ffbg159/75dfffef9g15/cg11/4bg10/df9ffff9dfffffffff77ffffeddfff5g12/bbg16/3ffff",
  "ffbg178/bg27/7f3fff5g25/3g10/dg10/dfdg21/df9fffddg155/dg10/5g26/dffffffff1fffffdfddfff",
  "dfdffffdg11/7fff7f9dff3g11/df9dffffffff3f7fff3f7fffffffffdfffff3ffffffff9g17/bffbffdg1",
  "1/dffffffff9ffffffffdfffff9g15/7fffffffdfff7fdffffffffdffdg20/9ffbffdg23/7f5fffffdfff9",
  "g47/7fffffff3g33/afdfff2fbfffffbfffcfbg22/77fffff99ff9ffdfffffffff5g10/95ffffdfdfffb7f",
  "bffffbg11/bbffbf1g45/9dffffb7fffffffdffffffff77fffffffbfffffdfffffffffeg19/dg26/3fffff",
  "3g41/bcffff37fbffffdg17/ddfffffdg22/3g35/bffffffdg22/5fffffbg11/bdg58/7g29/7g34/eg17/e",
  "ffffff7ffffdg22/9ffdfffffffff6g11/cg10/dcfdg20/befdffbdfdffffffffdff9fffffffffc7fffbff",
  "fff9ffbffbffbg26/eeg17/6g11/ebg12/bffffffff7ffffff7ffff7e7g15/efbbffffffffef7fffffbfff",
  "bfffffeefbff37fbg20/eeg29/effffff7ffff6fffffeg17/efffff7g23/e7g15/eeg13/dg23/dffffffff",
  "f7g11/7g13/dg23/dfff7g23/eg17/efdfff7fffffdg10/575fffdeffffdg14/dg14/7f7fffeefffffefdg",
  "14/7f5dg14/cg11/eeffff6fffffdfdffffffdg20/7f7fffffffffbfbg21/9g11/bfffffffbfff7g11/af3",
  "fff7g11/dg17/7f7fffdfffffffbfffbg341/7g30/7ffff7g29/7g24/7g16/7g47/effffffeffff7g41/6g",
  "27/"]

/-- Packed bitset 64 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask64 : Nat := sunMask% [
  "g452/eeg65/eg144/7ffff5g30/7g16/77g184/dg11/dffffffddffeg19/bfffbffffffdg10/ef9g15/bg2",
  "0/bfffffdg44/bg11/effbg56/ag20/bg159/75ffffeg17/cg11/6g18/dg11/7ffffedffff5g12/bg17/7g",
  "256/dg41/dg202/bfffffffddfffdfdg22/dfffbg13/ddg14/bg26/bg17/bffbg23/bg30/7g11/7g34/bg3",
  "1/5fffffffffbg55/bg39/efffffffbfffffbg22/77fffffbbg15/5g11/5g11/7fbg16/bbffbf3g46/dfff",
  "ff7fffffffdfffffffff7fffffffbfffffdfffffffffeg19/dg75/dfffff7fbg22/dg65/bg35/bg71/7g29",
  "/7g59/7g93/bg71/eeg17/6g25/bg15/7fffffeg36/bfffbg14/bg58/7g114/dfffffffff7g11/7g13/dg7",
  "1/dfff7fffffdg11/75ffffeg19/dg20/eg25/dg15/eg17/efffffffdg29/7g11/bg59/bg35/7g448/7g64",
  "/eg81/"]

/-- Packed bitset 65 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask65 : Nat := sunMask% [
  "g448/dfffeeddg26/dfffffdffdfffeg23/eg46/eeg66/7g22/77ffffefffff7g30/7g16/77g171/dg31/d",
  "dffdefffffffdg32/cg17/bg71/bg35/bg17/dg17/afffffbfffffdg497/dg47/dg23/dfffffdg203/9fff",
  "ffdfddg22/7fffffdfffbg11/dfddg14/bf7fffffffffdg14/bg17/bg26/9g30/7g11/7g10/dg23/9fffff",
  "dg25/5fffffffffdg95/bfbfffffbfffefbg22/77ffffffbg27/7g30/bbffbfbg45/bffffff7fffffffdff",
  "fffffff7fffffffbg15/eg19/dg26/bfffffbg41/befffff7fbffffdg17/dg65/bffffffdg28/bg12/dg58",
  "/7g82/effffff7g40/7g11/eg10/deg22/beffffbg11/dg17/bg11/bg29/eeg17/6g11/eg29/7fffffeg40",
  "/bffffffffbfffffbg58/7g90/dg33/7g11/7g13/dg27/7g41/efdfff7g162/7g33/dg37/bg39/dfffffff",
  "bg436/7g146/"]

/-- Packed bitset 66 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask66 : Nat := sunMask% [
  "g305/dg23/dg17/dg29/dg75/ef9g26/9fffffdffdfffeg19/bfffeffffbg29/bg11/eg67/7g22/77g10/7",
  "g30/7g16/77g150/dg20/bfbg29/ddff9fffffff9dg32/cg17/bg20/bg50/7g53/dg29/dfffff7g485/7ff",
  "fff7g281/1fffffdffdg10/dg17/ddff3g11/dfbdffffffff3f7fff3f7fffffffffdfffff7ffffffffbg17",
  "/bffbg14/dffffffff9ffffffffdg21/7fffffffdfff7g10/dffdg20/9ffbffdg25/5fffffffff9g55/7g3",
  "3/afdfff3fffffffbfffeg24/77ffffffdffdg23/d7ffffdfdfffbfffffffbg11/bfffbf9g45/9g14/dg17",
  "/bg15/eg19/dg81/7fbffffdg17/ddg28/bg35/bffffffdg28/bg71/7g29/7g59/7g52/eg11/eg23/efdff",
  "fffdg35/bfffffbg27/eg17/eg34/7g12/eg16/effbffffffffeg11/bffffffffbff7ffbg21/eg29/effff",
  "ff7ffffeg23/eg30/7g30/dg83/dg47/dg164/7f7fffffffffbfbg21/9g11/bfffffffbfff7g13/bfff7g1",
  "1/dg23/dg419/7g24/7g16/7g59/7g41/6g27/"]

/-- Packed bitset 67 in the quad geo8r05pos y certificate. -/
noncomputable def certificateQuadGeo8R05PosYMask67 : Nat := sunMask% [
  "g305/dg23/dg17/dfffffdg94/dfffeef9g26/9g12/eg18/bffffeffffbg29/bfffffffbfffeg91/bg41/b",
  "g17/bg150/dg52/ddffceg40/cf9g15/bg20/bg50/7g11/eg41/dg17/eg11/dfffff7g162/7g23/eg41/7f",
  "ffffefffff7g216/bg27/7fffff7g25/bg47/bg207/9fffffdfddfffffdffffdg17/dfff3g11/dffdg14/3",
  "g11/dfffff7ffffffff9g17/bffbg23/9ffffffffdfffff9g15/7g11/7g10/dffdg20/9fffffdg23/7fdff",
  "fffffff9g55/bg39/2fffffffbfffeg24/7g10/9g12/7g11/7ffffdffffffffbg16/bbffbfbg45/9g14/dg",
  "17/bg15/eg19/dg81/7fbffffdg17/dg29/bg35/bg264/dg41/bg23/bg32/eeg17/6g25/bffffffff7ffff",
  "ff7fffffeg16/effbg20/bg11/7ffbg20/eg162/7g11/7g13/dg71/dfff7g160/7g13/bg21/dg23/7g13/b",
  "fff7g11/dg23/dg444/7g16/7g47/eg11/7g69/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R05PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R05PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R05PosYMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo8R05PosYMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R05PosYMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R05PosYMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R05PosYMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R05PosYMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R05PosYMask8
private noncomputable def m9c0 : Nat := certificateQuadGeo8R05PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R05PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R05PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R05PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R05PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R05PosYMask14
private noncomputable def m14c0 : Nat := certificateQuadGeo8R05PosYMask15
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R05PosYMask16
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R05PosYMask17
private noncomputable def m21 : Nat := certificateQuadGeo8R05PosYMask18
private noncomputable def m22 : Nat := certificateQuadGeo8R05PosYMask19
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := certificateQuadGeo8R05PosYMask20
private noncomputable def m26 : Nat := certificateQuadGeo8R05PosYMask21
private noncomputable def m27 : Nat := certificateQuadGeo8R05PosYMask22
private noncomputable def m27c0 : Nat := certificateQuadGeo8R05PosYMask23
private noncomputable def m27c450 : Nat := certificateQuadGeo8R05PosYMask24
private noncomputable def m28 : Nat := certificateQuadGeo8R05PosYMask25
private noncomputable def m29 : Nat := certificateQuadGeo8R05PosYMask26
private noncomputable def m30 : Nat := certificateQuadGeo8R05PosYMask27
private noncomputable def m31 : Nat := certificateQuadGeo8R05PosYMask28
private noncomputable def m32 : Nat := certificateQuadGeo8R05PosYMask29
private noncomputable def m33 : Nat := certificateQuadGeo8R05PosYMask30
private noncomputable def m34 : Nat := certificateQuadGeo8R05PosYMask31
private noncomputable def m35 : Nat := certificateQuadGeo8R05PosYMask32
private noncomputable def m36 : Nat := certificateQuadGeo8R05PosYMask33
private noncomputable def m37 : Nat := certificateQuadGeo8R05PosYMask34
private noncomputable def m38 : Nat := certificateQuadGeo8R05PosYMask35
private noncomputable def m39 : Nat := certificateQuadGeo8R05PosYMask36
private noncomputable def m40 : Nat := certificateQuadGeo8R05PosYMask37
private noncomputable def m41 : Nat := certificateQuadGeo8R05PosYMask38
private noncomputable def m42 : Nat := certificateQuadGeo8R05PosYMask39
private noncomputable def m43 : Nat := certificateQuadGeo8R05PosYMask40
private noncomputable def m44 : Nat := certificateQuadGeo8R05PosYMask41
private noncomputable def m45 : Nat := certificateQuadGeo8R05PosYMask42
private noncomputable def m46 : Nat := certificateQuadGeo8R05PosYMask43
private noncomputable def m47 : Nat := certificateQuadGeo8R05PosYMask44
private noncomputable def m48 : Nat := certificateQuadGeo8R05PosYMask45
private noncomputable def m48c0 : Nat := certificateQuadGeo8R05PosYMask46
private noncomputable def m48c450 : Nat := certificateQuadGeo8R05PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo8R05PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo8R05PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo8R05PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo8R05PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo8R05PosYMask52
private noncomputable def m54 : Nat := certificateQuadGeo8R05PosYMask53
private noncomputable def m55 : Nat := certificateQuadGeo8R05PosYMask54
private noncomputable def m56 : Nat := certificateQuadGeo8R05PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo8R05PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo8R05PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo8R05PosYMask58
private noncomputable def m60 : Nat := certificateQuadGeo8R05PosYMask59
private noncomputable def m61 : Nat := certificateQuadGeo8R05PosYMask60
private noncomputable def m62 : Nat := certificateQuadGeo8R05PosYMask61
private noncomputable def m63 : Nat := certificateQuadGeo8R05PosYMask62
private noncomputable def m64 : Nat := certificateQuadGeo8R05PosYMask63
private noncomputable def m65 : Nat := certificateQuadGeo8R05PosYMask64
private noncomputable def m66 : Nat := certificateQuadGeo8R05PosYMask65
private noncomputable def m67 : Nat := certificateQuadGeo8R05PosYMask66
private noncomputable def m68 : Nat := certificateQuadGeo8R05PosYMask67

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [111275, 37504, 38767, 45153, 108712, 217470, 167, 111510, 293737, 129667, 37595, 10137, 208479,
    37601, 26770, 268021, 45208, 115397, 34557, 125134, 94152, 34535, 42520, 69911, 163755, 78999,
    48524, 129714, 27117, 64150, 260700, 100670, 104088, 61606, 68273, 34579, 492, 109373, 381634,
    279875, 104516, 308876, 279258, 70024, 150352, 104344, 281602, 408035, 168401, 39111, 150343,
    139980, 27476, 138720, 66366, 95098, 169462, 140048, 124880, 39252, 104175, 160704, 221058,
    112190, 266543, 35427, 80001, 95215, 95036, 142747, 94813, 293954, 255612, 317552, 180300,
    61798, 129874, 79832, 1070, 53934, 205554, 199673, 79877, 37984, 64767, 270035, 11548, 319302,
    80123, 406946, 189126, 150677, 112036, 335147, 129470, 95018, 198626, 317044, 210899, 80347,
    1538, 124587, 95375, 46702, 53891, 70651, 70755, 128627, 300366, 70528, 163872, 104764, 71078,
    39656, 80282, 147236, 129534, 12231, 45289, 147216, 96127, 11053, 286847, 101615, 150757,
    95565, 72782, 282180, 80520, 290985, 140316, 28669, 266464, 95421, 95523, 266558, 28582,
    124621, 158227, 28338, 28575, 12305, 44060, 158262, 27957, 108366, 28477, 46241, 270773,
    140596, 284810, 365087, 180395, 103408, 80939, 200006, 271527, 45411, 140112, 61840, 104652,
    228329, 197563, 101274, 116149, 66400, 62190, 375444, 178246, 96262, 126987, 13656, 206412,
    81933, 54312, 112663, 97531, 294215, 108015, 151113, 193574, 167327, 83044, 379857, 14221,
    243801, 124668, 111436, 164219, 244198, 351076, 46262, 29335, 2374, 344215, 147280, 272581,
    229406, 335541, 71168, 229640, 261534, 179311, 179379, 81886, 12906, 284700, 104864, 209076,
    163864, 151305, 209478, 28911, 39609, 136999, 110054, 341082, 137021, 400902, 123359, 116401,
    236631, 228111, 72101, 136606, 56302, 13396, 209222, 180435, 266957, 200920, 28611, 123608,
    126054, 357785, 49762, 327304, 206523, 108951, 267045, 116012, 272859, 50563, 71468, 317650,
    95950, 72299, 74377, 73351, 212298, 304430, 5369, 96795, 351914, 217872, 279650, 4192, 170860,
    84745, 262102, 301927, 383526, 252879, 131991, 340080, 65518, 67220, 240754, 14477, 43225,
    4425, 66839, 151749, 190164, 108032, 164297, 197676, 244091, 132063, 368562, 55306, 31668,
    29111, 401999, 177464, 179941, 84037, 319369, 55483, 273255, 161616, 294396, 131400, 346807,
    181201, 362206, 189939, 316725, 127495, 382678, 130299, 128781, 63236, 40743, 209582, 140632,
    170738, 278052, 346749, 136782, 167133, 368833, 179472, 29931, 236797, 50658, 83130, 97727,
    72355, 317669, 185964, 147700, 73364, 131826, 107457, 50747, 250440, 3062, 178293, 118037,
    16704, 96832, 40262, 50174, 233760, 140391, 130783, 143367, 66544, 73517, 83489, 97953, 17962,
    159290, 97993, 40305, 16843, 290093, 144033, 250477, 206000, 200408, 30048, 117795, 201279,
    132006, 313108, 339899, 64195, 261411, 126281, 196214, 229574, 73869, 15509, 149081, 178305,
    131039, 284890, 46542, 107528, 271603, 229752, 262150, 83732, 82736, 320127, 395575, 343882,
    341027, 126310, 271575, 144378, 209371, 294678, 47129, 164742, 147841, 181166, 137546, 337895,
    97111, 227867, 208296, 212101, 254669, 335674, 69258, 73944, 105180, 302544, 256016, 105835,
    220439, 18173, 138862, 16231, 17680, 50355, 208971, 150115, 295020, 140587, 97266, 150132,
    117357, 292308, 43088, 74366, 31181, 341103, 268612, 43147, 101992, 104986, 131802, 406973,
    43153, 304782, 102109, 40238, 152470, 396676, 149221, 82640, 55102, 294790, 107498, 374445,
    117772, 286270, 111598, 166352, 49838, 187204, 84963, 170968, 261665, 201358, 144129]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [364438, 55944, 36641, 209657, 181099, 108454, 132246, 313019, 212611, 159510, 200579, 47031,
    152798, 309177, 15729, 254996, 241414, 164380, 374452, 15853, 249783, 325803, 83846, 282137,
    405716, 369274, 397868, 62458, 200652, 325238, 341041, 262229, 65773, 218169, 17696, 322855,
    17740, 200758, 282619, 196673, 405733, 195469, 367397, 113595, 320408, 132888, 295194, 397807,
    352051, 419222, 372267, 406844, 132946, 330029, 426040, 171450, 316219, 305155, 139577,
    337428, 376132, 144807, 410944, 194484, 362505, 378890, 182071, 404080, 418716, 133139,
    237370, 285547, 274073, 86459, 305234, 56704, 406978, 309336, 274108, 400983, 18771, 404117,
    315157, 270999, 293079, 305321, 312302, 425414, 407016, 417830, 341488, 268952, 389132,
    390547, 400687, 86676, 355525, 237525, 410109, 335916, 195530, 242503, 258635, 262938, 405523,
    67671, 313404, 108540, 86963, 182332, 333788, 244883, 418091, 287834, 182389, 191186, 369730,
    6637, 263048, 254556, 251308, 350889, 274471, 334947, 19762, 57267, 57326, 369748, 145773,
    254077, 407060, 133666, 383695, 145872, 133696, 337203, 87319, 57421, 114208, 20049, 394604,
    382720, 331560, 62589, 141344, 245002, 283138, 407074, 327742, 213895, 358104, 219055, 237827,
    313443, 263439, 149647, 407089, 416383, 395168, 214026, 379026, 230844, 392872, 296173,
    172098, 20435, 428201, 318049, 280858, 159602, 357287, 387722, 162424, 32620, 371162, 296218,
    41638, 182911, 361471, 365089, 159675, 214255, 43400, 371995, 428812, 20799, 224487, 198316,
    256627, 312418, 230972, 98968, 274957, 106241, 391742, 327864, 428824, 119088, 341664, 214304,
    352628, 166500, 346905, 407166, 360582, 88197, 75200, 329980, 389955, 407182, 380548, 346331,
    154217, 426092, 381968, 373841, 323748, 313685, 75456, 382028, 370868, 251828, 346126, 75601,
    191992, 424909, 367747, 385546, 278398, 339907, 231422, 283512, 251993, 192036, 357399,
    380224, 380265, 358472, 316424, 253404, 162587, 408982, 407207, 214554, 179724, 396993,
    159892, 408996, 172850, 172871, 202947, 186786, 341804, 89061, 326022, 231572, 172920, 214664,
    22006, 178872, 172935, 183590, 58788, 207442, 390941, 99172, 348016, 228672, 275512, 275530,
    409015, 58987, 264104, 296825, 347137, 428844, 391804, 338924, 347208, 394748, 306700, 186965,
    275726, 407236, 214937, 317485, 407250, 347948, 183819, 407287, 306767, 384972, 231791,
    410278, 407320, 278498, 76023, 51589, 173326, 110898, 366061, 386310, 59344, 408202, 421494,
    236262, 407341, 401675, 252271, 134286, 219648, 426307, 162828, 91949, 141485, 121939, 407374,
    426695, 185181, 342652, 409512, 418527, 428863, 363506, 42211, 129435, 345678, 428878, 397681,
    358939, 216607, 174971, 278800, 265403, 407400, 324636, 398461, 241857, 308081, 325503,
    219819, 270364, 342796, 388837, 232838, 92546, 156922, 277197, 293414, 424042, 141615, 326482,
    315491, 317359, 148501, 278899, 248540, 324718, 359016, 298179, 416237, 315649, 326317,
    157060, 122380, 424160, 308276, 342952, 240700, 139009, 329375, 406401, 428884, 93185, 135662,
    122606, 277574, 354380, 353625, 122697, 282104, 226248, 100420, 233329, 26155, 324852, 139270,
    359917, 160603, 233400, 185536, 217334, 327059, 302882, 372403, 235990, 387107, 279142,
    122875, 217379, 217404, 377272, 401948, 108258, 122929, 350861, 136101, 329584, 210693]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9948]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9948]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [77, 69661, 166780, 124428, 52564, 94254, 119, 103020, 193336, 180160, 78946, 69972, 61593, 317,
    37668, 103066, 279555, 270383, 125488, 106981, 69773, 68314, 94003, 299002, 250, 68228,
    285999, 26710, 42638, 136235, 310428, 199432, 103105, 26726, 79088, 64538, 37578, 115422,
    49352, 79468, 45351, 52782, 293171, 10690, 376015, 157839, 79423, 286004, 250099, 37954,
    48870, 163045, 37921, 243556, 169219, 229038, 139919, 39373, 53518, 27861, 125615, 303881,
    150292, 566, 95458, 70933, 49973, 35029, 109461, 45932, 208795, 44016, 63696, 71028, 39564,
    205845, 236322, 403194, 259372, 272412, 285657, 189444, 61725, 227845, 136293, 136342, 243523,
    884, 35213, 193457, 11433, 54030, 199733, 64013, 360379, 115686, 108830, 45227, 80572, 209414,
    101576, 272340, 104614, 1697, 199797, 128708, 1527, 175792, 243694, 68553, 331691, 272542,
    2474, 268520, 198506, 142916, 195665, 180575, 178093, 151259, 217967, 201176, 1488, 28327,
    269896, 161506, 1131, 70878, 68508, 1167, 95646, 11516, 49953, 64941, 36068, 2340, 222043,
    261062, 239774, 97406, 130372, 170156, 142134, 165852, 71541, 46317, 163970, 378055, 378302,
    151073, 362088, 294238, 13218, 81440, 35655, 139046, 30985, 357228, 50606, 322578, 255812,
    117836, 321311, 56120, 139172, 49907, 107970, 79635, 36037, 130093, 127707, 81649, 196478,
    62139, 294162, 282388, 348727, 188245, 270866, 112650, 54252, 12787, 152140, 206348, 293649,
    2631, 300582, 151282, 36258, 72043, 96534, 36361, 158664, 101926, 221198, 164465, 201713,
    108980, 54607, 170757, 103760, 217822, 46910, 123386, 167442, 343689, 226627, 304455, 113182,
    374598, 300522, 310233, 85689, 281054, 170977, 209327, 164679, 240507, 117124, 279393, 41229,
    132444, 372499, 55441, 303300, 67590, 272975, 286276, 117286, 5008, 171129, 209727, 129363,
    143720, 149088, 44364, 186067, 45244, 97320, 38106, 158095, 63264, 28397, 1642, 208834,
    150926, 158158, 2306, 271541, 12677, 325768, 142889, 160881, 81843, 292298, 222802, 71667,
    82878, 164018, 197276, 235483, 284726, 48542, 31014, 35695, 74341, 372230, 310890, 233845,
    131586, 116472, 294760, 152252, 14347, 194116, 153130, 322592, 160968, 127078, 117568, 131737,
    229693, 312971, 84529, 290921, 110132, 143280, 325294, 48557, 222923, 279367, 348685, 384833,
    262361, 419461, 153232, 65110, 140727, 97981, 262114, 255765, 365429, 30012, 140818, 273425,
    180701, 304808, 30031, 190415, 126248, 180725, 151774, 83604, 267875, 255936, 206664, 170458,
    280521, 338164, 217890, 211134, 382937, 220424, 177981, 147813, 241392, 131179, 320108,
    282253, 361638, 181540, 132405, 152853, 83906, 187526, 177472, 56174, 239907, 206104, 206800,
    84085, 261459, 123891, 162377, 17596, 113528, 252963, 117919, 5085, 340068, 315124, 5278,
    240523, 84279, 208335, 138890, 18217, 18239, 287019, 18304, 390720, 295268, 390760, 236051,
    320253, 309320, 393699, 408300, 86291, 195505, 86347, 285530, 248981, 269710, 322961, 344388,
    380360, 359367, 376178, 305420, 323080, 201987, 262991, 408764, 428901, 425691, 106171,
    271775, 394557, 400326, 202396, 111759, 57478, 230738, 393874, 171919, 197892, 394310, 421099,
    172095, 146286, 87748, 390220, 172181, 263577, 302043, 341625, 119048, 353991, 362805, 306076,
    392135, 419419, 166485, 219171, 74895, 288933, 411977, 254771, 75058, 358366, 164947, 369028,
    422906, 414208, 88350, 178473, 379090, 424121, 256858, 196940, 263880, 58361, 345167, 390008,
    386682, 172883, 328135, 428921, 406743, 408167, 173012, 58943, 385656, 203140, 22191, 183652,
    296784, 328218, 219286]
private theorem eq4c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) c4c0
  = m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [316442, 340186, 22435, 173366, 120281, 197046, 156677, 246485, 350686, 366575, 383253, 378045,
    111132, 297979, 24963, 354300, 134640, 385485, 342773, 409345, 134810, 270555, 424533, 293435,
    66755, 265604, 241891, 92799, 175344, 252655, 207901, 401932, 333609, 246970, 135920, 146955,
    226349, 308734, 388942, 48438, 141940, 205363]
private theorem eq4c450 : m4c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) (c4c0
  ++ c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [87, 157759, 34648, 266359, 66773, 43845, 139829, 43607, 180188, 303693, 27009, 298, 10382,
    61667, 44585, 27099, 34924, 104187, 103079, 37626, 300216, 94169, 61582, 272015, 293853,
    26807, 79599, 139853, 27663, 79498, 42779, 249570, 26789, 48148, 100991, 12158, 104607,
    208250, 94385, 100835, 10340, 281562, 242859, 79676, 79109, 66885, 37799, 1388, 49939, 124942,
    79907, 163698, 312840, 266610, 361399, 49306, 385414, 104355, 35070, 11679, 63318, 94627,
    129810, 165983, 150657, 80202, 66931, 38875, 136436, 1179, 115814, 112251, 303978, 351027,
    129741, 94951, 150734, 39122, 44679, 129928, 140019, 64889, 112546, 105249, 303706, 101642,
    29307, 223109, 268490, 112626, 200101, 71126, 45324, 304207, 300390, 151120, 239585, 168926,
    97637, 272102, 212473, 116821, 82501, 159240, 282448, 338125, 65599, 381386, 212663, 3544,
    147874, 193835, 402, 53952, 95001, 104442, 136400, 150771, 163804, 95229, 101022, 28546,
    158134, 150634, 3748, 369334, 242395, 294153, 269995, 327238, 379809, 200942, 185812, 13726,
    221483, 97502, 197620, 250285, 68636, 300594, 38253, 16397, 2016, 13183, 326884, 304059,
    181276, 158641, 31053, 158677, 180640, 248268, 29906, 17850, 109820, 273365, 44706, 229901,
    261993, 159248, 304436, 73578, 4403, 326684, 55127, 3277, 371577, 4600, 190202, 279920, 36631,
    17263, 303285, 51115, 131264, 65698, 288271, 96079, 39832, 4971, 18119, 84137, 233834, 51204,
    141028, 84231, 383032, 131531, 5224, 137715, 421549, 32037, 32072, 32085, 410937, 44382,
    137824, 144796, 335703, 369379, 312284, 86509, 218811, 360232, 57342, 263174, 146063, 367522,
    197947, 370780, 118904, 263476, 20428, 263529, 87816, 214264, 197297, 360569, 154196, 183283,
    345087, 154399, 365249, 287104, 362985, 416538, 328094, 360000, 406029, 390923, 378747,
    111490, 33269, 265138, 385866, 403691, 392117, 287181, 134451, 399365, 342656, 399378, 375143,
    428928, 129307, 330244, 78334, 122298, 419375, 122393, 93173, 388887, 280272, 100390, 383337,
    205036, 277671, 234928, 258363, 157502]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22, 93898, 52551, 157731, 69631, 48210, 157759, 139829, 26980, 63965, 45722, 48800, 43845,
    308893, 61675, 34648, 180188, 106971, 26825, 34924, 208126, 26807, 272015, 79498, 38875,
    37799, 42929, 112120, 281562, 361399, 104187, 100835, 385414, 239566, 236300, 208250, 101642,
    266610, 260934, 260961, 124466, 35191, 112508, 11679, 11985, 104607, 11200, 223097, 66931,
    49306, 94951, 70774, 63318, 70750, 1457, 80038, 129838, 303726, 188256, 55598, 327238, 179424,
    15879, 123430, 383032, 94385, 129741, 64171, 150734, 3697, 104442, 1102, 150771, 112546,
    95262, 80606, 272168, 294153, 136964, 112626, 211650, 71126, 185812, 163842, 44153, 68636,
    151120, 239585, 163363, 46405, 168926, 292496, 239830, 180640, 31097, 71501, 239703, 407625,
    190385, 229788, 14567, 304923, 136889, 186437, 193835, 84231, 131531, 85563, 5224, 313139,
    144796, 197794, 137928, 367522, 57550, 197947, 370780, 118904, 263476, 408945, 360000, 208371,
    390972, 408344, 428955, 257247, 216543, 129307, 334576, 157502]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22, 93898, 52551, 157731, 69631, 26641, 157759, 199369, 87, 139829, 26701, 26980, 63965,
    301589, 78833, 45722, 48800, 298, 308893, 10082, 26789, 79397, 93934, 129741, 112120, 66773,
    63178, 42929, 38875, 139967, 34937, 239566, 281571, 272015, 112508, 11985, 28546, 303726,
    28159, 223097, 327, 43696, 142831, 266577, 79997, 64104, 188256, 369334, 46282, 179424, 96548,
    43329, 94385, 70701, 115756, 150734, 39122, 3697, 254494, 158212, 53987, 150771, 79936, 70750,
    158421, 29307, 80038, 129838, 148977, 136964, 112626, 272566, 320603, 327238, 127737, 30824,
    185812, 167279, 97502, 188325, 38253, 151120, 301815, 239585, 82367, 105345, 302621, 31097,
    239703, 258465, 139449, 169275, 341018, 116954, 113376, 152634, 170506, 31603, 123430, 186437,
    72671, 14687, 56502, 48584, 284913, 131531, 85563, 313139, 340672, 133097, 19250, 137928,
    367522, 57550, 255441, 197947, 182760, 328016, 220241, 360000, 408344, 76039, 257247, 129307,
    394265, 388195, 100401, 210617, 205145, 135944, 334576, 391415, 308763, 157502, 375584]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [52551, 195205, 34397, 26641, 87, 100617, 69631, 48800, 45722, 10403, 10382, 66773, 10108,
    180188, 106997, 10082, 94169, 349, 139853, 44585, 93934, 327, 26789, 11230, 308895, 37626,
    26807, 632, 79599, 27007, 285678, 211467, 27608, 161252, 61574, 109217, 79397, 142831, 266610,
    158064, 10340, 70701, 35070, 48839, 64125, 188227, 361399, 79109, 112120, 35826, 242859,
    80615, 104607, 39026, 52725, 339877, 104355, 260948, 64889, 303706, 94627, 139967, 163698,
    312844, 150657, 82367, 82578, 38875, 53952, 95001, 112508, 39122, 44679, 229067, 162033,
    158421, 29307, 148977, 205893, 327238, 29538, 196514, 97637, 137055, 65599, 261661, 137604,
    294383, 101506, 129741, 43696, 254494, 79936, 70750, 49984, 79997, 242287, 3748, 369334,
    269995, 2552, 97456, 82858, 196059, 167279, 97502, 188325, 16397, 151120, 142958, 326884,
    14172, 304059, 124960, 117478, 164491, 248268, 176072, 45332, 256072, 261995, 180919, 233745,
    239703, 198596, 338125, 139449, 116954, 40990, 36542, 368309, 152634, 36631, 83876, 85808,
    39832, 18119, 85563, 16282, 32072, 410937, 44382, 369379, 341366, 309366, 218811, 270490,
    394527, 418222, 146063, 57550, 255441, 427996, 197951, 370780, 397469, 263529, 323438, 162464,
    400711, 380591, 426972, 202795, 41771, 220241, 328094, 306826, 134091, 366502, 385860, 128391,
    354358, 399379, 174957, 428928, 129307, 394265, 176620, 78104, 240562, 122298, 419375, 205143,
    277671, 157502, 185637]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [77, 69661, 48122, 87, 66773, 52566, 43607, 103020, 48889, 38832, 10082, 43845, 142038, 27098,
    27007, 37626, 10403, 27009, 61593, 94186, 45168, 37668, 279555, 313, 103079, 180188, 34662,
    303693, 69773, 38912, 104187, 61574, 68228, 44585, 100745, 299002, 115422, 285999, 10382,
    68314, 64538, 193348, 103105, 26807, 79599, 79423, 376015, 45351, 38875, 79468, 27663, 10690,
    129741, 68349, 39373, 27861, 293853, 361399, 205629, 49306, 109217, 235288, 311053, 303881,
    128708, 291325, 80134, 79109, 80615, 301788, 139966, 229038, 37921, 70257, 312840, 220322,
    100991, 35070, 242859, 44679, 63696, 39026, 147137, 150515, 163698, 189265, 360379, 361608,
    104355, 44016, 136436, 61725, 28546, 49973, 64013, 403194, 80038, 266610, 108830, 66931,
    53952, 39122, 1388, 1527, 112546, 28115, 205845, 227845, 29307, 109461, 79907, 300259, 53652,
    163839, 158081, 162033, 45932, 64125, 243523, 178093, 10340, 95001, 260948, 189547, 70734,
    11433, 95542, 303706, 70335, 199797, 268520, 169867, 117387, 193536, 200101, 294238, 201176,
    35940, 48593, 95229, 64889, 79635, 272340, 163900, 104614, 36037, 147255, 3748, 200776,
    268490, 351027, 223140, 101684, 308903, 378302, 45486, 151282, 250285, 151073, 82878, 68636,
    236450, 116821, 123386, 180919, 198596, 153232, 55083, 65599, 321311, 117124, 218471, 54048,
    45227, 35029, 80572, 45244, 161506, 70864, 70961, 1628, 151056, 35124, 1165, 95646, 11516,
    104607, 49939, 39564, 158158, 317532, 284674, 303978, 260213, 29359, 269972, 130119, 62123,
    190334, 348727, 170128, 327238, 2552, 379809, 165853, 229428, 45324, 81843, 197620, 176874,
    188325, 84379, 288164, 81988, 326884, 81469, 36361, 63748, 31014, 158664, 277954, 212473,
    170757, 73237, 14347, 168943, 15098, 282448, 256072, 196191, 226627, 407625, 419461, 125280,
    162213, 116954, 40990, 50935, 170411, 15325, 343709, 180701, 180714, 151766, 371577, 117836,
    36570, 159435, 382939, 15664, 273529, 62395, 322631, 279393, 17293, 361437, 294918, 83906,
    15945, 294354, 55441, 208958, 261459, 3544, 149983, 137604, 96079, 39832, 18119, 294383,
    149088, 101506, 44364, 240523, 294004, 260916, 1268, 105249, 79538, 2306, 369334, 407895,
    312632, 104639, 294153, 142889, 54252, 81168, 378055, 97502, 71667, 383290, 151120, 378069,
    48542, 242936, 158677, 201713, 180640, 103760, 164491, 143784, 109820, 322592, 168599, 117568,
    44706, 229901, 181372, 102061, 159248, 127306, 65378, 48557, 222923, 338125, 105462, 40861,
    354430, 139449, 136818, 73456, 140735, 262074, 111930, 97981, 40953, 40965, 73578, 278183,
    16820, 205983, 167503, 40350, 407634, 252889, 190415, 346779, 72592, 3277, 190202, 111601,
    280521, 162317, 218074, 315092, 220424, 177981, 267092, 193805, 151901, 36631, 36661, 300695,
    337417, 107542, 3450, 235684, 304548, 140941, 229788, 181512, 320707, 266819, 282253, 17263,
    85167, 36751, 236935, 132405, 131237, 185883, 132444, 372499, 177472, 65698, 288271, 56174,
    147540, 171129, 51204, 252963, 117905, 16282, 51261, 55560, 36853, 5222, 178233, 196241, 5278,
    84279, 153628, 18217, 407970, 132860, 329688, 390747, 32072, 32085, 410937, 44382, 335703,
    149517, 242464, 86291, 86347, 285530, 419717, 313222, 369379, 5861, 312284, 5917, 337674,
    201783, 322961, 240461, 249038, 407703, 218811, 171777, 255119, 87055, 349011, 138016, 138044,
    423196, 408513, 57342, 98772, 202396, 292974, 397469, 274741, 172095, 263529, 87816, 270282,
    388444, 312441, 74895, 197297, 7068, 306226, 255186, 417898, 414183, 286082, 408551]
private theorem eq9c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) c9c0
  = m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [248431, 414244, 183283, 377605, 154399, 380591, 365249, 263880, 413203, 231439, 287104, 202795,
    416538, 41771, 358491, 332655, 220241, 328094, 406031, 363094, 390923, 326046, 406743, 378747,
    177697, 258891, 58943, 58957, 220958, 345385, 328218, 343893, 377946, 411037, 195747, 33268,
    296902, 22435, 306826, 283763, 289700, 225656, 134091, 165596, 424492, 354358, 392117, 287181,
    134451, 399365, 397341, 342656, 375143, 386935, 330244, 407933, 385028, 254866, 386968,
    240260, 66108, 285897, 219935, 419375, 258092, 185299, 333375, 428971, 387026, 428985, 280272,
    207901, 100390, 100401, 205036, 210617, 298777, 277671, 226349, 234928, 388942, 26288]
private theorem eq9c450 : m9c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) (c9c0
  ++ c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [48105, 63059, 266318, 34397, 340022, 166780, 266359, 45769, 136235, 26889, 281562, 139853,
    125485, 94030, 64040, 199614, 193420, 286005, 419, 351618, 161253, 94355, 10501, 100903,
    44101, 79997, 10479, 79012, 142061, 61667, 104744, 34856, 158038, 163804, 63318, 37913, 1868,
    80969, 292427, 160949, 343689, 26710, 35826, 107062, 39388, 12158, 42644, 129928, 104442,
    95188, 140019, 28397, 158134, 48954, 150634, 49984, 48268, 11628, 1880, 209432, 180512, 80725,
    200316, 168926, 74341, 104949, 137055, 14418, 29949, 261993, 244255, 348685, 50756, 310237,
    304808, 137385, 3212, 212584, 144157, 221409, 113423, 229972, 98200, 201385, 209344, 181582,
    294942, 230029, 291716, 84137, 17596, 233834, 408451, 137715, 177578, 407848, 393717, 393565,
    362637, 209732, 105991, 220204, 401138, 20077, 367520, 393872, 139696, 146130, 188782, 225794,
    429002, 42489, 401932, 253524, 266089, 355163, 26447]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [157759, 285424, 94254, 139829, 34648, 69972, 26795, 106981, 266359, 78946, 166780, 193336,
    94030, 180160, 136235, 79088, 26726, 94003, 293171, 281562, 250, 300216, 139853, 26710, 37799,
    61667, 52782, 208795, 66885, 293189, 53518, 272251, 249570, 52646, 259372, 286004, 43696,
    37578, 43660, 104744, 70896, 136342, 351618, 884, 11356, 139919, 94355, 125615, 220374, 44747,
    209414, 12158, 163804, 136293, 150657, 80202, 2474, 48148, 48870, 95458, 158038, 68500,
    107970, 115814, 63318, 150634, 54030, 101642, 165983, 53675, 80969, 242395, 271541, 112626,
    142916, 130372, 180575, 261509, 304207, 362088, 50606, 168926, 137055, 233834, 143720, 107062,
    269896, 95188, 1131, 140019, 101022, 158134, 199733, 37913, 236322, 272412, 175792, 243694,
    81649, 253732, 211065, 112650, 46319, 163970, 152140, 151259, 300390, 201603, 38253, 2016,
    13183, 74341, 82501, 152252, 194116, 14418, 261993, 343689, 348685, 4403, 304808, 212739,
    4590, 241392, 164679, 56120, 181582, 291716, 4971, 84137, 17596, 5204, 137715, 320253, 393565,
    362637, 209732, 62563, 20077, 367520, 393872, 255441, 118904, 263476, 390220, 172181, 400698,
    166485, 87952, 219171, 191649, 349144, 75058, 67824, 371188, 345087, 58361, 183380, 362985,
    390008, 428921, 316442, 415751, 427860, 265138, 225794, 409345, 293435, 122298, 398220,
    380983, 383337, 401932, 333609, 266089]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [100617, 266318, 34397, 69631, 26641, 94254, 124428, 69972, 26789, 119, 166780, 106981, 180160,
    136235, 11230, 10108, 78946, 26952, 250, 139853, 349, 310428, 94003, 300216, 64040, 161252,
    37954, 53518, 632, 208795, 52782, 43696, 211467, 70701, 884, 139919, 34572, 103281, 34856,
    68508, 169219, 48839, 199614, 243694, 150292, 34937, 79397, 142831, 1589, 269896, 34889,
    107970, 71028, 49984, 95427, 136342, 43800, 272412, 70226, 148977, 36068, 68553, 130372,
    180575, 362088, 137055, 82578, 250734, 286276, 73995, 143720, 43329, 35826, 49907, 158038,
    101576, 229067, 208826, 44813, 199733, 136293, 79997, 236322, 130093, 209432, 211065, 304182,
    112650, 196059, 222594, 167279, 2631, 82327, 82367, 74341, 168440, 116472, 248268, 152252,
    194116, 29949, 233745, 244255, 189814, 66564, 253920, 158759, 368309, 170458, 229735, 221409,
    241406, 164679, 113423, 309220, 137532, 14660, 272975, 162377, 233834, 127901, 129363, 390720,
    341366, 393565, 408764, 62563, 19449, 419931, 428901, 111759, 393874, 255441, 20277, 390220,
    303391, 228542, 67824, 58361, 362985, 390008, 267486, 186112, 172883, 89365, 338934, 385866,
    216488, 390153, 394265, 78104, 146955]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [267832, 63059, 93939, 100617, 266318, 126927, 26641, 34397, 69631, 111810, 136235, 119, 310428,
    124430, 45722, 10108, 266359, 632, 44610, 161253, 235671, 79348, 43660, 199614, 193420, 79397,
    10501, 44101, 125485, 286005, 199733, 48839, 217628, 52646, 78946, 94914, 70701, 44604, 34856,
    107970, 49984, 79997, 243694, 247850, 304182, 74426, 349, 43696, 104744, 129953, 35826, 1589,
    269896, 49907, 95188, 158038, 261045, 158134, 37913, 95427, 13418, 148977, 211065, 239624,
    123561, 327249, 46402, 72214, 137055, 261919, 14418, 29949, 322754, 31205, 233745, 386708,
    82578, 244255, 83431, 189814, 40996, 66564, 368309, 200474, 144157, 221409, 294942, 250734,
    268780, 259778, 393717, 320811, 274187, 6268, 191128, 19449, 407727, 20077, 339726, 183105,
    67824, 156676, 385915, 111110, 225794, 429002, 394265, 379332]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [22, 93898, 63949, 69631, 157731, 63091, 167, 52564, 136233, 527, 125488, 42929, 34455, 139829,
    63965, 107874, 10486, 106971, 68273, 298, 193336, 317, 34795, 94385, 136214, 26770, 270383,
    64538, 286004, 37578, 94003, 64150, 52692, 69812, 129741, 68312, 142075, 272015, 49306,
    253584, 281602, 79498, 322428, 125147, 308893, 45966, 64573, 333720, 64071, 293189, 287967,
    346679, 376015, 189444, 408035, 168401, 800, 103407, 236322, 335505, 68289, 286064, 287999,
    243544, 260995, 1005, 196016, 158168, 210923, 11356, 129838, 299038, 260934, 129470, 109429,
    205554, 64104, 199665, 175792, 303726, 1546, 72782, 266558, 45289, 28669, 150734, 1123, 95373,
    80446, 49975, 293028, 11062, 35124, 104764, 39564, 95523, 288033, 30732, 95421, 64927, 272168,
    205845, 54030, 158212, 208834, 101642, 128627, 112508, 70774, 53987, 1116, 107970, 193457,
    49953, 37974, 64771, 35191, 3697, 68500, 286847, 64941, 150926, 12305, 49858, 70812, 300280,
    11410, 28479, 28495, 28357, 95262, 129889, 53744, 70994, 71055, 158154, 45227, 1167, 1711,
    189599, 331691, 357749, 81048, 136964, 81073, 222704, 55598, 195665, 12766, 13538, 200920,
    284810, 209464, 13726, 67091, 54316, 168484, 163114, 236176, 81440, 28983, 139046, 256057,
    96534, 103706, 82442, 12482, 50606, 239703, 229928, 190385, 354431, 143954, 226935, 50792,
    4219, 72494, 112813, 244053, 84963, 284890, 143459, 382937, 190423, 66614, 300695, 41199,
    138820, 66861, 304923, 15879, 240769, 132544, 244141, 55441, 113472, 12623, 180512, 196490,
    54755, 147280, 96225, 299174, 130365, 142842, 392630, 112626, 101670, 241209, 272581, 188245,
    270866, 43005, 320603, 142871, 178246, 112650, 300390, 229305, 330280, 123585, 299394, 267959,
    206412, 72920, 252861, 125252, 14849, 164018, 2038, 12946, 217783, 340052, 177367, 115019,
    408600, 311515, 107207, 151196, 273301, 82211, 164461, 72979, 13136, 5347, 13183, 62300,
    43088, 30985, 46405, 142253, 50132, 108980, 73364, 102109, 279367, 56339, 65075, 181391, 4147,
    346050, 143367, 143979, 131943, 113182, 255747, 167473, 149221, 30157, 186931, 193791, 85013,
    397872, 65657, 241392, 375457, 212398, 56436, 162334, 362177, 152798, 266818, 181119, 17232,
    14567, 164696, 261735, 14619, 116533, 282137, 288129, 132466, 98261, 181714, 47083, 369274,
    294678, 186437, 267159, 97111, 84068, 206104, 30379, 140997, 317823, 61999, 131328, 62495,
    186055, 167618, 56502, 16199, 137658, 131402, 235508, 5085, 131457, 5118, 123473, 30633,
    43331, 313139, 152120, 310314, 66625, 266703, 104652, 266900, 12397, 322533, 340045, 200090,
    54828, 325663, 254899, 179366, 179311, 254703, 52952, 13656, 250646, 117394, 321357, 71698,
    186906, 300410, 68610, 179424, 81329, 82914, 338077, 344280, 237087, 291546, 67420, 164092,
    95875, 229338, 357228, 123359, 97631, 292496, 335594, 38394, 130259, 35695, 258465, 74410,
    195428, 72427, 140735, 341018, 108418, 178305, 15572, 408425, 170977, 211134, 260315, 261706,
    148790, 197504, 194301, 149292, 209327, 171200, 98188, 209335, 43288, 15809, 15830, 361638,
    209371, 190536, 176974, 98302, 140984, 206151, 123891, 357854, 51224, 152057, 220435, 315124,
    132735, 201491, 223087, 170606, 200744, 223097, 5616, 149088, 102345, 200758, 74162, 112886,
    208335, 36099, 45411, 236726, 112970, 104790, 293649, 163842, 290112, 197266, 71821, 175872,
    194077, 107359, 164137, 66486, 235483, 348658, 322578, 223647, 130209, 46854, 105550, 162299,
    132208, 341027, 144429, 199964, 126374, 50363, 63511, 193845, 284791, 112858]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [5224, 5237, 5278, 186067, 320253, 248698, 133097, 239980, 98625, 118424, 223726, 372561,
    223778, 56704, 171678, 331356, 148020, 148040, 5797, 268885, 18771, 392806, 218714, 213278,
    239991, 6272, 137928, 407699, 267982, 36930, 396821, 67671, 230521, 408764, 288691, 429008,
    6456, 196853, 57149, 177636, 274427, 344619, 291043, 389837, 393006, 251308, 287845, 390192,
    271740, 323178, 102464, 57267, 118597, 330810, 271775, 19830, 114156, 133666, 145872, 408776,
    65926, 141294, 352353, 350284, 330817, 408797, 224030, 408804, 224034, 20026, 213787, 410981,
    114212, 133794, 213822, 331560, 213848, 288866, 367522, 323249, 408817, 57550, 230738, 20256,
    32425, 182650, 213950, 133931, 283185, 57632, 138157, 335172, 182719, 207226, 197947, 408861,
    182760, 134006, 202729, 392753, 325679, 287583, 69505, 417104, 254771, 119088, 296463, 251608,
    256664, 406464, 341736, 402220, 288972, 352672, 191726, 403291, 119230, 403311, 167799,
    114294, 154171, 327946, 231090, 88267, 102663, 154242, 220226, 259427, 231361, 231406, 408945,
    159826, 263908, 256952, 361483, 58519, 58538, 253404, 328016, 231480, 21876, 235599, 179724,
    33051, 408996, 328135, 89027, 421707, 227348, 267514, 348016, 361762, 203140, 376581, 296762,
    214731, 208371, 390972, 183666, 401438, 412057, 411477, 409037, 296825, 283658, 316442,
    418438, 89391, 203274, 296902, 275728, 89413, 89506, 129406, 197022, 332797, 338977, 75945,
    220678, 397717, 51589, 110898, 379181, 374359, 385678, 412771, 51615, 257247, 286413, 307010,
    257351, 425177, 340254, 47577, 394837, 409122, 412794, 120758, 353080, 380794, 347434, 23183,
    299761, 76598, 325417, 59588, 289305, 409140, 292721, 363342, 429039, 215510, 428278, 386842,
    270332, 99663, 60019, 314188, 297294, 409154, 307249, 394901, 314258, 289560, 380904, 203677,
    195106, 257498, 174194, 291953, 328750, 307388, 409192, 156129, 23740, 330578, 423379, 311933,
    365406, 90864, 321115, 409214, 234521, 156200, 91008, 429046, 257565, 166648, 187723, 384980,
    111063, 386357, 339405, 232294, 330616, 377775, 186628, 184743, 409217, 210427, 225430,
    307505, 370287, 210842, 193178, 319861, 24136, 193194, 376886, 393604, 146409, 300170, 235223,
    176620, 265403, 238721, 299917, 412435, 25149, 92342, 385485, 388793, 409339, 392518, 277342,
    429062, 233038, 381304, 217017, 234800, 290732, 402475, 356560, 314673, 233125, 371089,
    102952, 330713, 377164, 308520, 384806, 280726, 260053, 160538, 308582, 298558, 93173, 327027,
    52407, 429075, 135669, 388908, 324823, 61246, 350182, 204925, 334446, 210591, 370626, 93363,
    388927, 401922, 422502, 141913, 61402, 351730, 38731, 160603, 423604, 308740, 388942, 329525,
    391415, 48436, 141940, 353708, 124343, 217428, 235654, 419300, 26499, 139284, 386668, 160639,
    157627, 308825, 279219]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0,
  1) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9948]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 4, -1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9948]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 4, -3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [111275, 315676, 53389, 34321, 108716, 48175, 48814, 66773, 26701, 220086, 93934, 48210, 100642,
    166780, 26641, 157855, 69661, 112232, 127362, 285616, 252729, 119, 26825, 243481, 124466,
    199369, 37668, 129685, 10170, 69773, 111548, 169419, 78877, 10390, 94152, 61606, 340017,
    52576, 78833, 63178, 112120, 157839, 44624, 208126, 109485, 79397, 103256, 104200, 53518,
    211424, 301589, 142038, 385414, 272146, 44544, 311035, 104070, 148686, 247669, 36037, 205452,
    260738, 112036, 80016, 78999, 70903, 94611, 158417, 150797, 95344, 150966, 49628, 208250,
    199358, 317551, 272177, 49875, 43746, 71028, 139967, 95215, 49911, 163902, 150757, 112375,
    188256, 127711, 193537, 229428, 46345, 151949, 205774, 200652, 80486, 95001, 129534, 115756,
    1088, 140019, 63272, 108814, 112542, 71090, 35104, 46702, 80449, 303697, 79545, 44812, 64390,
    272515, 2474, 197563, 97406, 233606, 80761, 160885, 354409, 2631, 115001, 36246, 107985,
    151096, 187102, 28932, 187775, 152170, 223296, 101926, 105345, 164250, 304430, 317772, 65386,
    96795, 40981, 294596, 48310, 143519, 176178, 98114, 164345, 147509, 170526, 229801, 360529,
    343456, 117215, 294383, 31976, 254494, 189310, 35213, 28338, 158134, 63318, 301868, 12674,
    54252, 300333, 96310, 50445, 45472, 167326, 280799, 17815, 291583, 81513, 72126, 123365,
    277887, 13396, 241071, 304766, 304457, 83459, 124736, 153255, 195873, 229700, 167531, 46542,
    55976, 259752, 67560, 294911, 164679, 241414, 147825, 36776, 312765, 143613, 47090, 250704,
    47129, 123430, 17478, 14660, 380292, 327333, 16170, 18163, 47172, 30563, 335682, 40520, 85563,
    304658, 67341, 31939, 63252, 16360, 140587, 325320, 144796, 427767, 322942, 408680, 56768,
    118518, 19324, 191163, 171838, 413140, 237688, 247404, 396860, 254556, 145719, 182515, 330925,
    237796, 57478, 283155, 419734, 171951, 370779, 421098, 41580, 309693, 368673, 98984, 159781,
    258758, 166118, 364649, 159879, 179742, 401406, 172988, 406093, 296744, 203073, 360364,
    319778, 22131, 275606, 275619, 264142, 391794, 354511, 283768, 428955, 308395, 409762, 290751,
    234832, 366880, 62901, 329294, 375815, 422490, 377180, 246910, 266005, 308681, 333609]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, -3) (1, 0, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9948]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, -5) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9948]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, -7) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [45722, 260642, 169430, 199380, 101053, 39373, 160733, 52551, 208671, 266456, 42954, 327108,
    44064, 44101, 107129, 210899, 222511, 384, 199415, 247741, 148657, 281562, 300267, 70360,
    10968, 409796, 136520, 221967, 260144, 266850, 53800, 95021, 124621, 61764, 79892, 189579,
    300597, 103444, 50726, 334337, 132481, 304631, 85520, 368552, 49573, 161507, 101593, 63302,
    70650, 228061, 80124, 11966, 195265, 81647, 247850, 116164, 277929, 346240, 243737, 186397,
    72081, 292465, 162189, 127481, 250455, 3301, 98101, 161016, 132234, 55288, 331546, 239930,
    30450, 259290, 279439, 356719, 168687, 143741, 65797, 171681, 381764, 198919, 269063, 367499,
    87312, 202506, 372817, 278432, 384664, 119719, 89078, 293021, 361938, 173307, 215086]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, -7) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45722, 169430, 34557, 34572, 311021, 94226, 106981, 101053, 39373, 160733, 279258, 175775,
    52551, 42954, 52782, 44101, 107129, 26980, 79997, 70360, 210899, 79088, 384, 140009, 247741,
    180575, 266850, 101593, 124621, 61764, 228061, 80124, 10968, 206393, 124960, 222995, 132481,
    108767, 368552, 1342, 70651, 229038, 320054, 81647, 103408, 247850, 170156, 112981, 346240,
    72081, 229374, 292953, 170458, 170960, 385188, 85077, 206065, 250553, 212084, 85520, 97192,
    279439, 356719, 197801, 182117, 287045, 311477, 425285, 367499, 87312, 372817, 318187, 231010,
    313774, 89078, 293021, 384354]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, -5) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [111275, 37504, 52551, 48800, 26701, 26641, 45722, 45153, 48210, 93934, 166780, 69661, 69773,
    129685, 107775, 34557, 169419, 26980, 119, 52576, 37668, 34535, 157855, 199369, 103066,
    124466, 63178, 180160, 43783, 78999, 26710, 106981, 112120, 39373, 27861, 53518, 175775,
    52782, 138720, 303881, 49367, 94294, 95098, 311035, 79088, 34572, 279258, 243556, 34579,
    239566, 129766, 28159, 169219, 79877, 79936, 79997, 228061, 243523, 95215, 281571, 112036,
    125126, 157839, 44016, 46702, 61798, 229038, 210899, 320054, 266577, 44060, 94609, 158417,
    70651, 49907, 35213, 150757, 71028, 36037, 199733, 80939, 200006, 170156, 95001, 129534,
    254494, 11985, 70878, 150966, 116681, 180575, 142134, 158996, 188325, 151096, 187102, 151561,
    96913, 163269, 400644, 18163, 16231, 84230, 131531, 85563, 74270, 340672, 115756, 270035,
    1527, 71090, 150884, 62097, 28397, 61725, 37913, 188256, 81630, 36068, 188310, 61840, 348727,
    2474, 97406, 81760, 185812, 45472, 112663, 357785, 38253, 187775, 152170, 31014, 158666,
    101926, 201713, 105345, 304430, 96787, 83407, 97953, 17962, 170458, 170968, 48310, 309177,
    164679, 250704, 304621, 212695, 327333, 73944, 82788, 132737, 147216, 11087, 2306, 285715,
    64800, 68553, 103408, 375280, 271541, 254683, 62139, 294162, 282388, 197563, 142216, 130372,
    249504, 81096, 201574, 243708, 158449, 167279, 123608, 84353, 294215, 14156, 167326, 292308,
    65343, 137021, 164219, 116401, 71468, 152219, 14304, 31097, 147700, 394211, 304766, 304436,
    65392, 222923, 419461, 40262, 55795, 116516, 73517, 374598, 162242, 206664, 113376, 149081,
    46542, 152598, 152634, 187617, 370678, 212611, 170526, 159510, 320127, 321453, 31603, 83846,
    96040, 271575, 171072, 206065, 123430, 56174, 187545, 272975, 48584, 284913, 85481, 223509,
    240523, 140587, 68824, 309320, 408300, 144993, 341411, 182117, 270252, 287045, 285053, 19341,
    267339, 202098, 425285, 19655, 254556, 133696, 145991, 224072, 202481, 57478, 138125, 407074,
    409886, 6715, 191397, 392872, 32529, 41580, 150019, 146286, 416419, 374853, 318187, 397631,
    405927, 88197, 407945, 58026, 191850, 393098, 380548, 312490, 422906, 313774, 231379, 7749,
    395807, 159879, 179742, 380676, 203073, 58987, 119986, 275666, 347137, 372043, 275757, 306767,
    410278, 173366, 428955, 216543, 258950, 129433, 129307, 410594, 285292, 246638, 228873,
    363585, 308081, 410660, 139821, 277645, 394183, 333609, 221939, 136014, 327008, 375584,
    350861, 136103, 329584, 205363]
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 4, -1) (1, 0, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9948]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9948]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 8, -3) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [53389, 315676, 34321, 112232, 252729, 10390, 78946, 78833, 26825, 260775, 285616, 66773,
    169430, 311021, 301589, 100642, 340017, 385414, 103256, 111548, 79397, 279875, 208126, 247669,
    150292, 45351, 44624, 45932, 288010, 148686, 70903, 272177, 266610, 108716, 49628, 206226,
    317551, 49392, 28932, 260738, 150799, 49875, 80449, 124621, 112375, 199358, 247850, 223181,
    317772, 294596, 239739, 343456, 62458, 117215, 97192, 243481, 43746, 63318, 70750, 79545,
    44812, 64390, 139967, 243694, 136633, 81027, 101274, 233606, 80809, 229428, 115001, 151305,
    17815, 291583, 208275, 96642, 241071, 255916, 167531, 259752, 209657, 261713, 4880, 303222,
    331409, 380292, 227867, 16061, 16170, 47172, 335682, 40520, 19324, 191163, 383652, 396860,
    389882, 356958, 57532, 421098, 309693, 368673, 7109, 258758, 58853, 296744, 22131, 154915,
    361942, 266005]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [53389, 157759, 68228, 94254, 37595, 78833, 26825, 111510, 78946, 163755, 66773, 100829, 44624,
    301589, 37601, 311021, 34443, 492, 381644, 150292, 104344, 260817, 123047, 79397, 279875,
    94728, 80001, 272376, 79423, 45932, 139967, 78877, 540, 11548, 1071, 53934, 45351, 260738,
    206226, 2340, 53420, 48524, 161506, 158248, 80449, 95565, 124621, 317044, 29369, 327238,
    127737, 97502, 66544, 62458, 117215, 227867, 248612, 30563, 138890, 150132, 12215, 96127,
    43746, 105249, 70750, 79545, 1342, 64390, 243694, 272566, 335541, 180435, 80809, 96262,
    320078, 221493, 54298, 186378, 209076, 108951, 116012, 124668, 208275, 302621, 343689, 241071,
    304782, 304455, 131039, 201358, 177981, 209657, 351092, 320108, 181540, 303222, 331409,
    250553, 200652, 55483, 30426, 84164, 97192, 84279, 376132, 86291, 362641, 356956, 57532, 7109,
    256921, 399815, 408344, 258903, 120281, 93510, 363817, 157502, 423481]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 8, -1) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [157731, 52551, 103007, 52543, 93934, 48800, 66773, 260642, 34628, 27163, 78877, 180164, 167,
    78833, 301589, 63178, 195232, 239542, 45196, 52692, 78915, 285616, 94294, 139829, 199369,
    125134, 37668, 169419, 100666, 34535, 45351, 260738, 94092, 34557, 111548, 68312, 44624,
    69773, 112120, 268021, 115383, 104516, 260817, 125582, 311035, 39373, 27861, 221967, 293171,
    79397, 303829, 272146, 287212, 138720, 53605, 148686, 221349, 10572, 54030, 208834, 44101,
    320562, 593, 115457, 10726, 129889, 63302, 163349, 79533, 27918, 61798, 139317, 108816,
    107116, 107955, 80446, 64390, 327129, 357151, 52725, 217571, 104173, 10883, 115475, 12263,
    272376, 259372, 80282, 210899, 300176, 11985, 79739, 236340, 361412, 11966, 53987, 288033,
    80606, 64927, 49953, 1697, 124621, 95054, 179241, 300267, 281581, 319312, 266464, 35124,
    109461, 319302, 272412, 49420, 115672, 53741, 107911, 150556, 42595, 199665, 36037, 70903,
    70774, 1255, 112036, 222241, 129534, 112508, 3697, 123245, 49973, 49392, 35826, 35191, 63264,
    94611, 79936, 150966, 62097, 254494, 68538, 64771, 266577, 12215, 80572, 221155, 159110,
    164433, 200235, 103657, 313069, 360295, 72081, 254991, 151561, 13335, 35678, 223647, 316690,
    46854, 290801, 375440, 364386, 115001, 71309, 82081, 82108, 103706, 187775, 168546, 73068,
    167349, 36323, 124960, 139420, 130223, 82493, 13396, 127711, 12623, 200794, 293219, 180512,
    2462, 243618, 104652, 282388, 12709, 222704, 97398, 247850, 272581, 130372, 170156, 188245,
    3839, 123306, 284810, 300333, 37949, 36246, 112677, 201626, 179424, 254973, 55604, 54350,
    253629, 43052, 101177, 81329, 164033, 371378, 4013, 408600, 360461, 167084, 164461, 14059,
    211859, 169924, 164117, 322570, 229338, 304020, 170181, 160924, 167326, 82365, 137021, 49810,
    105345, 317648, 54988, 190383, 4132, 140735, 65151, 222995, 140756, 379436, 55083, 239739,
    5577, 304867, 286232, 164696, 281065, 312765, 288129, 250704, 252935, 325238, 16061, 140997,
    327333, 331336, 131328, 205823, 285443, 223083, 84288, 97292, 113570, 243694, 317748, 351076,
    407614, 266685, 82814, 303978, 45438, 333742, 188310, 81027, 62139, 170695, 269994, 3841,
    80809, 160885, 54252, 49737, 185792, 163970, 158449, 128781, 282632, 186378, 164018, 317640,
    261577, 331626, 68432, 161899, 96500, 223296, 302621, 211923, 300637, 15041, 14376, 46902,
    143805, 84483, 159210, 402382, 229693, 261958, 73351, 357174, 304430, 262025, 189796, 229928,
    304455, 222923, 74426, 149209, 244322, 56360, 198731, 294596, 300523, 193623, 55843, 244079,
    262088, 143988, 29027, 166352, 201262, 136863, 368309, 209247, 408622, 5528, 55886, 84953,
    181495, 272956, 46534, 55915, 55942, 132154, 331670, 206677, 267132, 190423, 370676, 397872,
    115156, 164679, 14577, 412524, 181540, 126310, 361436, 14636, 303222, 331707, 56174, 14660,
    117215, 117220, 55460, 273255, 212695, 325252, 304977, 294383, 357854, 152049, 132737, 30563,
    223097, 206176, 279439, 43329, 85570, 223509, 166475, 3688, 325320, 228136, 186077, 270061,
    409995, 125724, 71541, 82858, 81843, 124654, 111409, 267959, 206462, 197266, 400382, 82255,
    167287, 400924, 212187, 162143, 171146, 72317, 168601, 105400, 273014, 130679, 36459, 83130,
    31205, 115061, 83177, 181374, 45332, 170304, 290921, 244318, 130740, 72374, 143923, 72398,
    325290, 3060, 282656, 309022, 402665, 243862, 348685, 43177, 17950, 73489, 304478, 143954,
    374596, 152470, 55051, 212077, 29986, 190154, 67207, 66806, 84788, 107498, 48651, 188505,
    158740, 43209, 159346, 304800]
private theorem eq27c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [105609, 31354, 15447, 63389, 312203, 249523, 390701, 31489, 84900, 36568, 50206, 344131, 82672,
    3378, 147509, 179601, 194301, 85039, 229801, 255964, 313123, 320127, 4880, 83846, 96040,
    132548, 164738, 123430, 201401, 223446, 140518, 260627, 131402, 48584, 55548, 248612, 131457,
    124791, 315569, 138862, 63511, 112858, 98410, 105389, 217822, 280466, 243822, 160968, 147684,
    153161, 389397, 65386, 123401, 127620, 40902, 181391, 294790, 111649, 66839, 187617, 259752,
    209323, 163269, 400644, 181191, 56539, 182008, 177554, 244474, 133097, 237293, 239980, 409633,
    223726, 133139, 41451, 353892, 341366, 144997, 171678, 292591, 341411, 379501, 18874, 404117,
    401013, 357920, 221601, 402757, 244605, 105930, 234041, 383615, 149566, 392963, 201868,
    313335, 201876, 320829, 255059, 256281, 305397, 6145, 262834, 19120, 401056, 426153, 410109,
    6268, 133487, 86846, 189389, 312310, 182262, 244819, 182290, 86901, 258646, 237630, 383652,
    87051, 6470, 418091, 383208, 145686, 114130, 424284, 47283, 138000, 421456, 374464, 188735,
    389882, 87245, 295890, 334700, 330403, 383735, 148828, 305751, 228437, 145991, 355669, 202429,
    207094, 394594, 410125, 57478, 20116, 325086, 367522, 57532, 408817, 194591, 374295, 202611,
    410132, 138136, 411311, 409886, 57687, 419734, 171951, 171988, 87636, 191485, 207250, 302750,
    172095, 224280, 245135, 325911, 287583, 364455, 355716, 377591, 357595, 274876, 402079, 98956,
    427289, 412540, 338359, 306076, 179658, 235821, 74895, 106245, 292209, 413196, 128067, 429088,
    362857, 374853, 7050, 7109, 88218, 318192, 397960, 119315, 410157, 259427, 388033, 88672,
    192022, 256952, 361284, 58538, 327995, 395301, 21748, 220241, 367097, 280571, 395807, 408996,
    172871, 326769, 231572, 312532, 126680, 207429, 292683, 348356, 281748, 245636, 358547,
    347133, 322334, 382812, 173100, 59021, 320304, 401430, 165193, 290512, 154894, 410248, 173212,
    391794, 338924, 22307, 371502, 259634, 275728, 275757, 173259, 110879, 395390, 159937, 407269,
    162633, 338977, 415508, 203329, 391811, 173388, 358567, 89633, 348244, 257247, 260366, 354234,
    179191, 324116, 22696, 417264, 410315, 99317, 377380, 367149, 353023, 257296, 240043, 186209,
    426205, 320331, 339199, 162656, 416934, 343346, 418359, 177749, 276022, 399129, 348293,
    429110, 418949, 369501, 186557, 316635, 342075, 238338, 312094, 276107, 173879, 110969,
    386541, 429133, 410362, 192845, 286445, 284091, 215656, 269260, 270534, 410391, 342329,
    121130, 429145, 23604, 215749, 203673, 9237, 162745, 161134, 23740, 23760, 377728, 349610,
    429167, 369000, 360140, 9422, 349635, 321820, 166652, 384727, 333124, 184685, 174364, 370232,
    260471, 303737, 174379, 385806, 388679, 370287, 91276, 197205, 318824, 121408, 333194, 48389,
    321847, 33743, 227550, 207793, 314292, 177831, 307726, 246387, 91473, 333222, 404588, 178745,
    355118, 174686, 77427, 401661, 363425, 429177, 385850, 134091, 103987, 297844, 24632, 385860,
    219603, 390463, 407345, 134298, 302428, 134308, 91860, 409304, 403041, 216490, 146370, 300147,
    410587, 314459, 160215, 373674, 413939, 374571, 77987, 42211, 129433, 129307, 216588, 403780,
    324614, 225948, 408238, 25128, 42331, 284366, 385485, 342773, 386166, 78234, 326602, 227638,
    368208, 242079, 156922, 175069, 419120, 410633, 265598, 258092, 318991, 298179, 333323,
    333335, 368227, 221912, 252527, 122380, 92638, 333375, 241901, 409758, 285388, 405241, 260015,
    185334, 378678, 246862, 235945, 111165, 269494, 324805, 234734, 233011, 375580, 392565,
    429199, 62901, 382525, 410642, 375815, 368266, 383168, 359210, 386030, 314704, 317455, 330713]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0,
  1) c27c450 = m27c450 := by decide +kernel
private noncomputable def c27c900 : List Nat :=
  [149785, 135423, 377164, 165747, 416255, 308520, 320129, 401842, 165804, 61219, 126889, 247658,
    410660, 374629, 407526, 290785, 350790, 93454, 277645, 239341, 226226, 122725, 298669, 394183,
    52507, 429210, 308720, 429231, 146974, 100490, 333655, 363817, 157502, 375584, 353708, 423481,
    26387, 375218, 324984, 353768, 329584, 106931, 123025]
private theorem eq27c900 : m27c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1,
  0, 1) c27c900 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  ((c27c0 ++ c27c450) ++ c27c900) = m27 := (fastChain (fastChain eq27c0 eq27c450) eq27c900)
private noncomputable def c28 : List Nat :=
  [111275, 26616, 53389, 111287, 69631, 108712, 26701, 69661, 26641, 119, 193336, 38836, 52564,
    317, 78946, 270383, 136214, 64538, 45722, 327, 79088, 136233, 107874, 106981, 115422, 129714,
    310428, 69943, 42638, 27117, 322428, 69972, 78999, 260775, 303881, 211424, 52782, 243556,
    189444, 136293, 266525, 884, 150292, 34572, 228061, 64104, 28159, 303775, 53518, 286064,
    79997, 27583, 303726, 272015, 317551, 229038, 79423, 35213, 30732, 95373, 1005, 136342, 34911,
    28669, 206226, 107970, 1167, 46702, 281632, 104614, 70750, 1342, 139967, 175792, 70584,
    161506, 49907, 229067, 61725, 188227, 158421, 112956, 194009, 64982, 193537, 127737, 400902,
    209178, 28055, 70701, 1546, 80503, 71090, 11062, 79645, 80449, 39564, 150926, 70651, 29397,
    2474, 180575, 242006, 320601, 200115, 97502, 151096, 65343, 142253, 158666, 322578, 284739,
    108980, 209585, 290216, 322362, 62495, 30633, 31939, 63252, 28479, 150734, 261045, 115909,
    71028, 158154, 2306, 68553, 2328, 228321, 142216, 195665, 270866, 130421, 54828, 167279,
    389748, 294185, 299394, 49747, 151305, 96534, 357228, 101425, 152170, 280799, 291583, 12482,
    116401, 31014, 335594, 131943, 108418, 292953, 195873, 73603, 162242, 159339, 223047, 273153,
    73761, 110179, 267062, 288331, 321311, 261661, 151886, 206664, 187204, 149081, 178305, 385083,
    143446, 31512, 67067, 267092, 282580, 132246, 170526, 181119, 108851, 85279, 98261, 369274,
    227867, 200652, 84085, 84164, 30537, 235508, 51224, 294745, 84230, 97192, 138890, 128627,
    35892, 68508, 169219, 95413, 105249, 331691, 136964, 200090, 112650, 304678, 45472, 290112,
    82327, 327304, 291357, 101926, 239703, 394211, 149186, 304766, 169275, 341018, 50870, 382697,
    15266, 355332, 365429, 339710, 30031, 49838, 197648, 151790, 212347, 255812, 170922, 4682,
    170948, 113307, 170458, 137448, 218351, 152634, 158809, 151929, 344246, 132208, 209657,
    148790, 351092, 98188, 50283, 15830, 181558, 171072, 62458, 132622, 144421, 304621, 331409,
    55441, 124770, 40454, 209404, 161616, 85563, 102345, 67341, 30666, 55569, 284791, 152075,
    5278, 240523, 140587, 208335, 74270, 86291, 285530, 352165, 148020, 148040, 182117, 287045,
    418151, 213359, 376178, 249649, 111732, 410690, 230521, 196853, 191219, 256420, 419942,
    396860, 254556, 422140, 271775, 423653, 209937, 410705, 32310, 213787, 202481, 202604, 138125,
    274626, 407074, 171919, 118798, 394310, 6715, 148327, 354987, 327790, 197947, 355016, 6807,
    41580, 146286, 253158, 254771, 251608, 99018, 224662, 7079, 289030, 405983, 390008, 283546,
    260566, 422652, 21876, 313844, 421707, 172999, 58853, 296744, 203073, 89365, 258903, 364023,
    155084, 89574, 379181, 173366, 62839, 66755, 162848, 33932, 325522, 238987, 100208, 384354,
    308426, 402475, 380947, 138982, 185528, 157330, 385358, 52425, 333541, 350182, 337067, 93361,
    383001, 66238, 333609, 252688, 423604, 308740, 391415, 78574, 205363]
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 4, -1) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37504, 45153, 298, 166780, 100829, 26770, 63965, 52576, 198418, 125488, 26789, 279258, 129685,
    168401, 37595, 211465, 27679, 10082, 49306, 163755, 369527, 49367, 175775, 250, 125147,
    381644, 48870, 107129, 45932, 293954, 68228, 68287, 95098, 80288, 53857, 53934, 42929, 34937,
    308893, 279875, 35984, 11548, 243573, 68331, 150677, 43696, 61574, 35296, 205554, 64728,
    115767, 193457, 266558, 129470, 317044, 79877, 29369, 244141, 11024, 95018, 81073, 46282,
    71712, 51016, 132481, 206065, 186437, 61999, 187827, 142831, 44016, 368556, 270035, 44813,
    64800, 357749, 80939, 61840, 271541, 12677, 12358, 241209, 142134, 335541, 123561, 13656,
    293649, 320078, 12864, 123608, 357785, 209076, 13850, 217967, 116012, 30985, 124668, 73364,
    96787, 102123, 73517, 97953, 85687, 339899, 261411, 229574, 280521, 131039, 177981, 98114,
    212611, 117851, 249783, 282137, 240769, 132534, 51138, 206151, 171110, 56500, 16199, 17680,
    285457, 72741, 5224, 18769, 421594, 251178, 309440, 19265, 213848, 182760, 111984, 166500,
    352672, 344916, 338452, 256921, 7749, 328016, 162579, 197356, 154913, 177724, 89413, 340194,
    22435, 120281, 409345, 60784, 92669, 385973, 424160, 221008, 246823, 93433, 93510, 308761,
    100529, 350861]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, -1) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93898, 315676, 100642, 48210, 166780, 124466, 34455, 193321, 540, 157855, 10390, 94260, 198418,
    68287, 279258, 26770, 129685, 160733, 125488, 52576, 287967, 42954, 49367, 333720, 103256,
    53420, 125147, 53934, 384, 385414, 308893, 101642, 205554, 123047, 104070, 340017, 43696,
    140009, 279875, 368556, 129470, 166227, 49306, 260144, 49875, 28338, 79892, 80124, 210923,
    10968, 259153, 35296, 81760, 346240, 244141, 123065, 293028, 193457, 266558, 95565, 61766,
    272177, 81073, 158996, 223181, 206393, 28885, 123359, 222972, 255916, 105708, 48310, 152598,
    212611, 132481, 186437, 243481, 72782, 45293, 35104, 35256, 163902, 303697, 79545, 136633,
    81630, 80939, 81048, 294162, 62148, 241209, 189579, 112970, 233606, 142134, 209077, 50132,
    149936, 73364, 56339, 167531, 369572, 284890, 161016, 98114, 212398, 151949, 300695, 132234,
    41199, 197504, 261713, 261735, 282137, 240769, 380292, 97111, 199964, 206151, 61999, 187827,
    171110, 56500, 16199, 152089, 5224, 180764, 322942, 133251, 18769, 239991, 19324, 376292,
    191163, 209897, 202210, 19830, 87312, 213822, 251402, 402831, 283155, 171931, 202633, 379012,
    44408, 182760, 421098, 403311, 258758, 313774, 159826, 253404, 179724, 51486, 154913, 89413,
    225128, 366880, 102952, 160538]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, -3) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38, 315676, 100642, 148, 37546, 10390, 540, 64486, 266456, 53434, 125488, 61667, 37629, 124437,
    193321, 26789, 10486, 68287, 10082, 272, 103256, 63091, 94003, 369527, 79316, 100829, 198418,
    94260, 49367, 53420, 199415, 104268, 109217, 42954, 95160, 126939, 104200, 11119, 61602,
    45856, 107129, 199687, 11548, 243573, 123047, 100974, 28338, 35984, 53795, 150677, 80288,
    157855, 388, 123065, 71507, 49897, 158369, 101546, 79622, 115765, 63318, 1797, 177857, 80124,
    61840, 140073, 255916, 180663, 152596, 110359, 293936, 80092, 368556, 49875, 49573, 108814,
    101072, 112542, 193457, 163902, 124514, 66989, 53891, 260858, 101642, 185756, 81048, 112626,
    81073, 241209, 189579, 12743, 314986, 201602, 71712, 268257, 30985, 355374, 124668, 149936,
    253539, 130228, 123685, 73364, 102109, 299565, 4370, 152513, 295027, 190178, 315734, 4566,
    241144, 268419, 35739, 294631, 369572, 177981, 132166, 17205, 161016, 98114, 108456, 132234,
    41199, 261713, 159520, 97164, 171110, 56500, 16199, 302572, 85520, 5224, 180764, 428332,
    421594, 323048, 209837, 244793, 274399, 209897, 171931, 118893, 202695, 44408, 182760, 296132,
    371397, 256664, 403311, 374935, 253404, 183488, 278443, 388211, 22435, 409345, 60784, 33916,
    398468, 277429, 290751, 421233, 260040, 428249, 425403, 160542]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, -3) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38, 45153, 100642, 26680, 166780, 148, 45784, 124437, 68228, 10390, 52576, 279555, 26789,
    94260, 168401, 10086, 129685, 198418, 272, 10108, 100829, 163755, 66964, 49367, 48870, 384,
    104268, 109217, 94523, 126937, 61602, 279875, 115765, 11548, 243573, 68331, 35984, 205833,
    43696, 61574, 1797, 136398, 150677, 110359, 35883, 71507, 49897, 79622, 95542, 95427, 177857,
    80124, 317044, 142904, 140073, 304182, 142134, 71716, 96548, 149936, 229574, 159465, 212611,
    142831, 44016, 368556, 101576, 108814, 163900, 71009, 53891, 95565, 260858, 185756, 61840,
    12358, 222765, 12743, 143054, 123561, 177312, 123600, 327249, 357785, 110054, 30985, 73364,
    176138, 102123, 16704, 97953, 205983, 85687, 4370, 339899, 111601, 35739, 280521, 369572,
    177981, 17205, 161016, 108456, 132234, 41199, 304901, 47031, 261713, 282601, 84118, 17680,
    285457, 196241, 180764, 402705, 113948, 133361, 209837, 323084, 407051, 309440, 312350,
    182760, 296132, 191383, 138201, 7749, 183488, 22435, 409345, 241872, 33916, 277429, 165698,
    421233, 160477, 428249, 395510, 124328, 308761, 355209, 147050]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111275, 53389, 315676, 111287, 108716, 69631, 48210, 26701, 69661, 26641, 100642, 123047, 119,
    52564, 124466, 160733, 45722, 64538, 136214, 270383, 104070, 61602, 157855, 63091, 198418,
    53420, 136233, 68287, 37629, 107874, 266456, 10390, 310428, 115422, 126939, 340017, 322428,
    94260, 42638, 272, 384, 94003, 272007, 27099, 10486, 199415, 79316, 123065, 49306, 103256,
    104200, 333718, 369527, 287967, 125147, 78999, 42954, 385414, 69370, 79165, 260144, 150343,
    158168, 205554, 45856, 368552, 11119, 48246, 210923, 52712, 53934, 540, 129741, 69899, 302319,
    80288, 27583, 53857, 64104, 140009, 45293, 199358, 228061, 80124, 289945, 303726, 93999,
    53518, 35213, 28338, 163872, 107129, 79997, 79892, 317551, 166235, 150799, 72782, 101546,
    28669, 95373, 124514, 101642, 2474, 49875, 161507, 30732, 11062, 63318, 80449, 39564, 266558,
    1005, 272177, 139967, 10968, 81762, 169873, 243481, 28055, 12305, 108814, 293028, 35104,
    44064, 95421, 163902, 112375, 81647, 241209, 194001, 12743, 13538, 46298, 158996, 206393,
    107985, 151096, 55686, 48310, 244141, 30701, 49911, 101593, 71090, 123532, 303697, 158154,
    294274, 357749, 357475, 30783, 112626, 62148, 189579, 195665, 242006, 320601, 46783, 114973,
    346240, 290112, 236107, 249722, 46345, 209077, 28885, 178098, 201166, 96534, 152170, 142253,
    140619, 280081, 322578, 292465, 284739, 108980, 170044, 222972, 255916, 40981, 73623, 218305,
    223047, 74532, 73761, 190178, 212347, 4652, 3301, 48929, 152596, 66614, 67560, 170526, 290216,
    36776, 132481, 380292, 267159, 200652, 61999, 149352, 97164, 85520, 97192, 63252, 5278, 28479,
    128627, 266850, 115756, 80092, 150734, 189310, 35256, 66989, 150926, 285715, 284674, 188256,
    331691, 81048, 304167, 136964, 193978, 112974, 233606, 193537, 143054, 200090, 250188, 54828,
    223181, 299394, 45472, 168484, 201602, 103622, 209543, 158607, 201171, 327304, 280799, 116766,
    291583, 261277, 130228, 294105, 123685, 52757, 212460, 140632, 143760, 153108, 95958, 193709,
    130656, 14387, 239703, 73364, 102109, 83393, 229700, 159339, 409840, 41037, 355332, 310472,
    4358, 236869, 180663, 49834, 15375, 105046, 315734, 221225, 73869, 268419, 206664, 113376,
    178305, 132111, 144103, 167531, 105708, 284890, 320191, 152634, 161016, 98114, 151949, 132234,
    148790, 41199, 294911, 261713, 181119, 209335, 348532, 55288, 15830, 240769, 236945, 98261,
    190536, 304621, 250734, 97088, 82766, 209383, 187827, 161616, 16170, 30450, 171110, 56500,
    84164, 367118, 84230, 102345, 30633, 67341, 31939, 159576, 186748, 16360, 5224, 356719,
    334619, 140587, 74201, 143741, 144796, 396744, 86356, 322942, 65797, 148040, 182117, 18769,
    392814, 133293, 376170, 368369, 310949, 230434, 410823, 410899, 323048, 315261, 311477,
    230521, 376292, 191163, 319690, 274399, 209897, 367499, 145719, 87312, 209937, 213822, 418222,
    251402, 358104, 379012, 6715, 118893, 202695, 62647, 44408, 408861, 182760, 358138, 421098,
    41580, 417099, 254771, 372817, 256664, 99018, 364534, 227310, 403311, 387338, 7225, 253404,
    313844, 179742, 89078, 296744, 203073, 319778, 51486, 154832, 293021, 409037, 89413, 361514,
    411886, 225128, 155084, 379181, 423548, 429232, 425366, 307978, 302255, 121939, 392494,
    303511, 409345, 60784, 78357, 33934, 216870, 316870, 277307, 33993, 366880, 314698, 260040,
    163339, 160538, 241911, 353597, 246910, 350182, 337067, 333609]
private theorem eq33 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93898, 22, 48175, 112232, 34321, 38836, 193336, 317, 34455, 189444, 26770, 125488, 308893,
    52782, 211424, 279258, 34572, 46702, 150292, 1167, 193457, 158134, 81073, 64071, 35892, 80499,
    104764, 70750, 178246, 50445, 123359, 292953, 212611, 1088, 104614, 71028, 44812, 1342,
    180575, 142134, 325663, 314986, 123585, 321357, 72920, 50132, 116401, 149936, 229374, 72195,
    241071, 170458, 369572, 261706, 282580, 300695, 351092, 50283, 282137, 16199, 30666, 128984,
    133067, 133251, 237688, 350284, 408838, 197947, 214384, 7079, 183066, 159826, 21876, 388211,
    421707, 58899, 384354, 409762, 422490, 266005]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [93898, 22, 93956, 43582, 48175, 112232, 34321, 45742, 123081, 94152, 34455, 125488, 189444,
    199222, 208126, 308893, 222511, 252729, 10318, 70360, 409796, 53434, 71507, 193457, 53744,
    158134, 53891, 287454, 281562, 1167, 104764, 178246, 243584, 123328, 123359, 241071, 1088,
    112542, 95021, 198633, 44812, 268143, 142112, 195265, 2351, 81073, 50445, 123585, 321357,
    72920, 321402, 13902, 211562, 72126, 72195, 277887, 412965, 83459, 17974, 189903, 237155,
    98101, 288239, 123795, 188375, 47129, 17478, 331546, 304631, 47144, 16199, 47172, 123475,
    335682, 128984, 408680, 63852, 198919, 237688, 350951, 207050, 424312, 183066, 360364, 397717,
    173307, 409762, 135566, 228002]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [93898, 110, 93956, 100617, 22, 43582, 48175, 34321, 112230, 193321, 26860, 123081, 37546,
    69943, 79127, 38836, 34455, 10318, 189444, 70102, 150292, 308893, 268143, 124437, 293643,
    104268, 109217, 71507, 29328, 108279, 10877, 35892, 70990, 158134, 53891, 142216, 243584,
    201014, 53434, 70584, 242859, 49897, 1088, 28377, 229067, 79622, 11833, 11426, 104614, 198633,
    44813, 314986, 321402, 13218, 317603, 123359, 116401, 72195, 277887, 241071, 299565, 84725,
    170458, 369572, 110341, 123475, 17740, 335682, 50395, 128984, 282953, 63852, 87011, 237688,
    350951, 408838, 214384, 7092, 183066, 374935, 58899, 409762]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26616, 93956, 317, 38836, 26860, 123081, 193321, 37546, 193336, 64473, 124437, 293643, 129714,
    211424, 199687, 125488, 142763, 69943, 109217, 189444, 136301, 266525, 150292, 34572, 71507,
    188227, 150677, 104268, 35892, 193457, 71028, 53891, 53434, 1167, 281632, 11426, 71023,
    243573, 81073, 142216, 64982, 180575, 243584, 72195, 186437, 227867, 100829, 242859, 49897,
    101072, 112542, 206226, 229067, 79622, 104614, 70750, 44813, 2520, 314986, 123585, 54316,
    13902, 317603, 116401, 291357, 299565, 365429, 152513, 4682, 261661, 35739, 170458, 294631,
    143446, 369572, 237155, 132246, 188375, 98255, 62458, 144476, 110341, 51190, 128984, 180764,
    171764, 274626, 408838, 197947, 172050, 7079, 183066, 374935, 388211, 421707, 345359, 154865,
    22435, 173307, 384354, 277429, 289875, 333541]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [111275, 38, 26616, 53389, 315676, 26680, 26701, 69661, 26641, 93956, 43582, 108716, 100640,
    37546, 61602, 198418, 260700, 272, 115422, 126939, 53410, 38836, 26860, 69943, 123045, 69370,
    124437, 37629, 100829, 26996, 384, 64473, 340017, 266456, 53434, 303751, 61675, 94003, 199415,
    243481, 287350, 330946, 95160, 369527, 104200, 10486, 27291, 104268, 109217, 291325, 70430,
    69911, 69899, 142763, 129461, 258403, 199687, 150419, 27583, 150292, 189444, 368556, 42963,
    11119, 540, 311053, 42954, 355272, 80124, 150677, 10390, 128507, 45856, 107129, 139967,
    377310, 94340, 109485, 28338, 44813, 243573, 70102, 95122, 124514, 260858, 293753, 53518,
    35892, 242859, 28210, 161506, 49911, 44064, 281632, 53917, 243584, 70584, 293936, 150799,
    71507, 158369, 101546, 45293, 1405, 35213, 261045, 291512, 101593, 101072, 107971, 11833,
    66989, 11426, 266652, 61766, 81647, 194009, 46794, 152596, 28055, 70701, 49897, 140027,
    195358, 310434, 112542, 95373, 229067, 79622, 61725, 71023, 80449, 70626, 185756, 260213,
    130099, 54094, 357475, 241209, 189579, 2484, 12743, 320601, 140236, 200090, 314986, 346240,
    201602, 290112, 55686, 158583, 280799, 170044, 255916, 382697, 218305, 180663, 74532, 31325,
    4652, 221225, 163237, 209254, 113376, 3301, 369572, 378156, 159487, 66614, 110359, 85520,
    335682, 31939, 63252, 53973, 161495, 294015, 30701, 266850, 150802, 69447, 268246, 28377,
    11024, 53795, 53891, 39874, 150926, 13418, 269944, 142112, 109670, 217652, 81048, 136964,
    112956, 2474, 142216, 143054, 321431, 222768, 1964, 54261, 45486, 308958, 346723, 249722,
    292393, 209543, 13218, 282440, 151516, 30985, 355374, 317603, 142253, 116401, 67468, 253539,
    123685, 262312, 294507, 153114, 194112, 261945, 302331, 176105, 84522, 212247, 153177, 180881,
    72355, 73364, 304777, 102123, 262042, 279367, 83393, 299565, 46932, 50855, 250455, 73707,
    409840, 355332, 115111, 152513, 49834, 197648, 295027, 288331, 244101, 17030, 241144, 110196,
    206664, 170458, 132111, 55892, 144103, 294631, 143446, 237155, 200570, 313004, 337417, 132234,
    181119, 159520, 55288, 30450, 110341, 171110, 51190, 144534, 302572, 367118, 123475, 65788,
    84230, 149088, 50395, 30660, 350914, 356711, 128984, 168963, 178418, 391617, 248684, 310345,
    86356, 322942, 428332, 428462, 310925, 365600, 376170, 106024, 416828, 413050, 243228, 209837,
    145328, 344440, 247372, 244793, 171764, 367499, 145719, 374744, 118798, 6715, 118893, 62647,
    44408, 182760, 371397, 41580, 6863, 371287, 429254, 162461, 371175, 380475, 166111, 403311,
    418784, 7164, 183066, 372874, 162563, 374935, 180064, 88859, 8098, 411886, 155084, 173307,
    409345, 142586, 298205, 418541, 291197, 377825, 260040, 289875, 163343, 160542]
private theorem eq38 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 4, -3) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [111287, 69631, 317, 94233, 119, 157855, 10082, 310428, 193336, 42638, 148, 266525, 78999,
    129714, 52564, 136293, 177857, 158168, 160733, 327, 64486, 34572, 68287, 45722, 49367, 1359,
    28669, 35984, 79645, 71028, 103377, 80288, 198296, 321311, 385414, 10877, 49875, 11062, 35104,
    266558, 101642, 331691, 228321, 193978, 62148, 81762, 250188, 54828, 97498, 107985, 151096,
    201014, 82327, 282117, 158607, 110054, 140619, 291357, 284739, 108980, 239703, 169275, 50870,
    159339, 4370, 267062, 261661, 113307, 209657, 29232, 5278, 334619, 140587, 418151, 400158,
    209897, 327790, 408861, 254771, 364534, 379181, 308414, 421247]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, -5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [111287, 48210, 69631, 110, 94233, 157855, 112230, 119, 310428, 79051, 48246, 78999, 189250,
    37735, 70401, 68287, 158289, 199358, 158168, 280344, 80288, 29328, 52566, 385414, 148657,
    49883, 1088, 28669, 300287, 150757, 5278, 160733, 103256, 10877, 11062, 35104, 163872, 266558,
    285715, 69017, 200857, 193978, 62148, 250188, 54828, 271510, 151096, 201014, 201166, 158607,
    284739, 108980, 239703, 412965, 125276, 159339, 270197, 143524, 151949, 85074, 131419, 159576,
    186748, 16360, 334619, 140587, 133293, 418151, 402010, 63852, 191163, 417780, 427396, 358104,
    408861, 417099, 214384, 7092, 372984, 379181, 106849]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, -7) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [110, 94233, 107032, 148, 94138, 10086, 235264, 27705, 27129, 26932, 78999, 100759, 37735,
    48246, 189250, 205456, 148657, 199358, 70401, 64486, 195218, 10877, 39041, 280348, 80288,
    29328, 79099, 94928, 103281, 1359, 300287, 63692, 71028, 12082, 2335, 288075, 198296, 160733,
    49367, 68464, 49883, 35956, 35984, 49641, 11062, 35104, 163872, 266558, 40553, 235288, 149104,
    331691, 64820, 193978, 62148, 12769, 250188, 54830, 13588, 346713, 201014, 36265, 201166,
    362115, 412965, 125276, 17991, 46212, 4370, 229521, 200431, 3255, 171170, 131179, 104722,
    29232, 131419, 334619, 319630, 400156, 63848, 417780, 209897, 427396, 358104, 6738, 408861,
    191383, 191803, 397759, 21876, 59250, 285922, 395490, 345948, 394115]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, -7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [78769, 69631, 110, 317, 94233, 69329, 107032, 148, 27032, 310428, 94138, 10086, 327, 235264,
    27129, 27705, 45722, 78848, 52564, 314909, 34662, 129714, 37686, 148657, 287445, 64486,
    266525, 280344, 103281, 1359, 63692, 79645, 115765, 71028, 136293, 177857, 198296, 18044,
    94928, 49367, 68464, 68500, 35984, 300287, 124926, 95657, 70750, 12082, 235288, 331691,
    405464, 228321, 193978, 140596, 169865, 54828, 97498, 346713, 151096, 201014, 82327, 282117,
    158607, 291357, 320702, 362115, 239703, 16643, 50870, 181449, 159312, 159339, 4370, 267062,
    209657, 131179, 131419, 5278, 334619, 208335, 98692, 337471, 191383, 182963, 191643, 254771,
    191803, 59250, 379181, 345948, 421247, 394115, 385353]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, -5) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 26616, 26701, 108712, 100640, 26641, 69631, 26680, 37546, 43590, 10086, 119, 42528, 27032,
    148, 124437, 157823, 45722, 48467, 38836, 150268, 64486, 269856, 34795, 37629, 266332, 317,
    94260, 10108, 45784, 310428, 61602, 388, 327, 26789, 69943, 198418, 272, 150292, 126937,
    34572, 100829, 44585, 129714, 106981, 79476, 37686, 330946, 34662, 100974, 10390, 104268,
    211424, 94523, 161506, 53795, 243481, 104200, 109217, 49367, 303810, 107971, 375420, 293753,
    136293, 136398, 80124, 150452, 27547, 247961, 150419, 37984, 69911, 27291, 189444, 79423,
    53547, 277845, 198457, 52791, 281632, 70430, 80067, 142831, 884, 150677, 330158, 115686,
    269584, 310714, 66946, 70584, 1359, 28055, 115765, 80422, 243573, 177857, 11940, 11793,
    377310, 94340, 186890, 68464, 35892, 101593, 101072, 35984, 206226, 79622, 61725, 169219,
    266525, 139967, 112060, 10774, 368556, 242859, 49897, 158369, 150860, 12323, 80404, 61766,
    95427, 235462, 300431, 209178, 293936, 30701, 71507, 80503, 310434, 112542, 95373, 11024,
    79645, 66989, 280393, 70750, 1797, 70626, 44813, 140596, 142216, 36158, 117412, 66440, 178121,
    71381, 116401, 96596, 12542, 270096, 73364, 16643, 40867, 65464, 53183, 50283, 110359, 144534,
    152091, 53973, 150799, 49573, 45293, 261045, 68500, 30732, 11426, 71009, 266652, 71028, 53891,
    260858, 79795, 185756, 61840, 228321, 12358, 169865, 194009, 140073, 12743, 242006, 200090,
    36197, 314986, 151096, 29626, 249722, 46345, 82035, 169260, 96472, 302592, 82327, 158583,
    267045, 30985, 254942, 280799, 142253, 36343, 116766, 158664, 292465, 67468, 291357, 130228,
    284739, 294507, 101968, 102123, 65432, 153232, 97915, 46932, 169275, 73603, 223047, 4370,
    49838, 310483, 151790, 321311, 294631, 177981, 152634, 161016, 209657, 108456, 132234, 41199,
    170526, 55288, 113516, 110341, 85567, 285457, 36853, 168963, 208335, 180764, 11133, 1538,
    229067, 158421, 39882, 163779, 70651, 13418, 331691, 272542, 81048, 136964, 143054, 222768,
    39931, 123561, 108388, 97502, 45472, 346723, 71712, 16397, 49693, 268257, 169634, 163597,
    164096, 196538, 226822, 55686, 282117, 13218, 158607, 291583, 31014, 103741, 14281, 209606,
    72214, 310891, 140634, 217981, 320702, 278097, 180898, 110132, 239703, 394211, 304777, 175920,
    143384, 299565, 118056, 50870, 4276, 116954, 73707, 144033, 55109, 180663, 130930, 105581,
    197648, 267875, 267062, 4566, 149253, 255812, 244101, 261661, 113307, 110196, 170458, 55892,
    143446, 369572, 304560, 304901, 131179, 261713, 229822, 302572, 65788, 126404, 150115, 54740,
    5278, 143741, 86291, 248684, 352165, 86356, 5755, 402705, 305273, 315139, 418151, 213359,
    416828, 209789, 209837, 274281, 344440, 323084, 407051, 111732, 410690, 191128, 274399,
    270490, 312350, 19724, 118798, 391425, 194604, 234227, 148327, 202695, 197947, 182760, 296132,
    191383, 305943, 41580, 368957, 291750, 153833, 182963, 254771, 406464, 191803, 119278, 154150,
    222327, 21487, 374935, 278405, 183488, 21876, 278443, 258903, 22435, 59250, 155084, 89574,
    379181, 426854, 418137, 89990, 311406, 363315, 353041, 76564, 405107, 342164, 203414, 334046,
    429277, 322410, 203529, 371746, 195023, 345505, 9186, 366377, 174280, 193256, 359463, 232527,
    177001, 77362, 329218, 257858, 257880, 277088, 388195, 409345, 375642, 345847, 426716, 33916,
    252529, 33932, 398468, 308414, 277429, 421247, 138982, 428241, 395510, 308490, 394115, 160542,
    185536, 334576, 363744, 124328, 329920, 308761, 353695, 382660, 147050, 314846, 410789]
private theorem eq43 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 4, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [267832, 111275, 53389, 195205, 34508, 78769, 68228, 260720, 163755, 69661, 78946, 279555,
    129675, 43696, 235671, 69972, 64538, 42638, 115422, 303881, 27151, 66964, 61735, 11548,
    115397, 299002, 52564, 53518, 35213, 163900, 95542, 27583, 142904, 84848, 229574, 132246,
    322362, 161495, 35883, 261037, 49907, 101576, 70985, 39566, 49984, 270866, 96548, 268575,
    152170, 65351, 168943, 188454, 44706, 149186, 45524, 162242, 153292, 346777, 206664, 280519,
    110223, 267092, 282580, 152733, 365473, 18044, 285530, 322871, 5861, 258581, 113948, 309418,
    295803, 153883, 99018, 227310, 380947, 138505, 185528]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [111275, 315676, 111287, 53389, 93956, 53410, 540, 69661, 10486, 53434, 61667, 95160, 42638,
    11119, 78946, 266456, 94003, 142763, 129461, 42954, 45856, 52564, 78999, 103377, 42963, 27583,
    2484, 49911, 63318, 80449, 258403, 2474, 241209, 189579, 243584, 290112, 255908, 31325,
    273153, 31939, 63252, 199415, 53518, 161495, 1405, 35213, 101576, 11062, 150994, 124514,
    39564, 112956, 252815, 233606, 321431, 140236, 54828, 294185, 201602, 268575, 355374, 152170,
    322578, 123685, 45524, 50855, 159339, 295027, 206664, 267092, 365473, 181119, 171118, 228066,
    85520, 335682, 30633, 30660, 152075, 285530, 322871, 428332, 365600, 429291, 367499, 145719,
    171931, 118893, 327790, 371397, 403311, 418784, 405983, 388211, 173307, 425403]
private theorem eq45 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, -3) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [111275, 315676, 53389, 34508, 78769, 94233, 69329, 43582, 69661, 107032, 70012, 53434, 64473,
    26860, 79391, 68228, 61675, 95160, 69370, 63145, 94138, 94914, 10173, 27129, 287350, 69972,
    115418, 94003, 78848, 27151, 27705, 61735, 11119, 142763, 42954, 45856, 95122, 63692, 42963,
    136344, 201602, 266456, 53518, 103281, 11833, 103377, 984, 235288, 258403, 198296, 158960,
    243584, 346713, 308958, 31325, 52564, 199415, 161495, 261037, 1405, 49911, 80449, 95542,
    150926, 53917, 222765, 252815, 321431, 140236, 220779, 96548, 244212, 355374, 147636, 50855,
    153278, 181449, 159339, 295027, 206664, 132111, 378156, 334337, 18044, 171118, 228066, 85520,
    335682, 63252, 30660, 322871, 428332, 98692, 171931, 371397, 381891, 408588, 418784, 173307]
private theorem eq46 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [267832, 298897, 53389, 43537, 195205, 34508, 68228, 78769, 161794, 43696, 260720, 69370,
    163755, 63145, 78946, 94138, 10173, 379745, 299002, 235671, 64538, 69972, 44610, 27151, 94206,
    115418, 303881, 260810, 186588, 163900, 100745, 53521, 61735, 95542, 78848, 129675, 115397,
    70126, 95294, 13837, 138790, 84848, 322362, 53952, 260840, 64767, 161495, 35883, 261037,
    49911, 129989, 11833, 124514, 39566, 142904, 189579, 3905, 229352, 96548, 268567, 147636,
    168943, 261919, 44706, 153292, 31325, 346777, 110223, 267092, 82717, 375461, 56022, 152733,
    179591, 18044, 258581, 113948, 309418, 195556, 295803, 6972, 173399, 241600, 238213, 419826,
    168269, 380947, 386403, 138505, 425403]
private theorem eq47 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, -1) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [69631, 108712, 43537, 63949, 26641, 66773, 119, 100829, 78833, 26952, 10082, 10108, 327,
    106981, 78946, 349, 313, 129675, 37595, 10137, 64538, 100712, 43588, 269584, 68228, 37668,
    61593, 125126, 69911, 299002, 161252, 38875, 48516, 142038, 69972, 310428, 103105, 26789,
    205439, 64486, 303693, 43696, 68314, 61602, 115422, 79088, 115397, 34535, 34937, 316994,
    27918, 63996, 293860, 402503, 27921, 161275, 49367, 322424, 187415, 11216, 11245, 52782,
    381644, 402493, 277845, 226464, 250099, 66964, 27861, 79348, 27705, 632, 259217, 566, 66366,
    220322, 303881, 79397, 147236, 53952, 64767, 3697, 254494, 279596, 161506, 28546, 884, 48839,
    80038, 317044, 361399, 150677, 39062, 158061, 388265, 48480, 46031, 377310, 289980, 285708,
    11548, 163698, 312844, 247961, 236340, 369457, 142831, 293911, 136293, 95054, 139967, 229038,
    37921, 956, 108830, 242287, 80503, 63302, 301788, 114818, 46012, 79997, 188227, 385123, 80067,
    53934, 124587, 61725, 124621, 855, 293954, 68331, 64104, 1546, 260948, 95231, 150860, 63272,
    229067, 226544, 95427, 95001, 70701, 46241, 1527, 115767, 68538, 272425, 205548, 49907,
    158081, 196141, 53891, 39656, 1131, 68508, 101576, 1797, 208838, 79562, 39122, 1589, 71090,
    11053, 105249, 95565, 79795, 158158, 163900, 28717, 44109, 261045, 70985, 95542, 269896,
    136515, 36099, 304678, 282632, 81440, 35655, 14172, 360295, 96548, 44813, 36068, 127707,
    80939, 194009, 112970, 82858, 14776, 114999, 250238, 197616, 354738, 82878, 35635, 158607,
    82367, 379857, 268567, 187775, 206531, 73068, 48542, 36361, 111432, 222657, 209178, 31014,
    223651, 65351, 136509, 200342, 54988, 1642, 38129, 407614, 148977, 39895, 116059, 2400,
    282409, 46148, 312632, 61840, 270773, 12677, 169867, 97406, 249504, 325768, 271501, 54252,
    261534, 97502, 71712, 49747, 103636, 357785, 113046, 96330, 16397, 317640, 341066, 178121,
    404017, 29643, 371378, 160834, 115038, 300431, 351858, 175823, 13218, 280799, 400902, 116401,
    124960, 158666, 253538, 316700, 291357, 72214, 168440, 322592, 31205, 239703, 394211, 304430,
    55727, 304455, 137237, 181391, 299547, 63408, 15572, 338164, 54657, 260315, 288352, 83906,
    132444, 85277, 187827, 196478, 209014, 239774, 12358, 269994, 142216, 272566, 327238, 123561,
    196059, 254703, 340629, 45486, 209478, 66440, 2773, 158532, 350417, 247158, 375672, 104907,
    279304, 177395, 167007, 304693, 137055, 46443, 170757, 14347, 74364, 16498, 273014, 292488,
    85634, 110132, 180919, 147700, 386708, 65386, 123401, 48557, 40832, 44281, 3108, 372249,
    125280, 97967, 97981, 50870, 300494, 294602, 40319, 16820, 117726, 250477, 253920, 166352,
    230033, 321311, 111601, 218059, 385083, 170960, 201358, 143459, 177981, 267092, 344172,
    282580, 108456, 313019, 322362, 29102, 47031, 152019, 230052, 187134, 85226, 181150, 399636,
    249783, 83876, 132463, 179941, 317630, 256002, 293541, 56174, 55441, 228416, 72671, 96079,
    286276, 200732, 337377, 208335, 138890, 243694, 2306, 357771, 104642, 335541, 321289, 220499,
    400892, 13996, 217796, 166265, 96472, 163601, 4107, 38037, 103760, 273351, 411216, 341103,
    160968, 188454, 402382, 277977, 44706, 302366, 115061, 233745, 189796, 105462, 127881, 139449,
    50174, 143367, 198696, 15227, 97943, 166855, 116954, 163574, 55083, 66564, 205983, 236705,
    301927, 74538, 180681, 180701, 339702, 30031, 211000, 181692, 368309, 17011, 229574, 36570,
    113307, 143446, 144129, 137458, 229752, 67537, 67067, 50219, 170092, 179577, 171200, 309220]
private theorem eq48c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [236935, 280167, 326688, 117851, 273556, 171072, 282256, 299994, 14660, 200635, 126362, 39832,
    47139, 294383, 30466, 140546, 129363, 315124, 16223, 5118, 17680, 17696, 285457, 240523,
    113570, 340674, 222765, 201656, 200181, 2960, 226822, 299531, 159210, 102038, 83177, 125893,
    212018, 124766, 164630, 200408, 43225, 49838, 151766, 310505, 65562, 64214, 15503, 151837,
    369553, 315092, 153371, 181540, 312765, 185875, 303202, 65698, 240443, 252963, 14687, 16231,
    294745, 196241, 5278, 85570, 422099, 287019, 406696, 407655, 268726, 362404, 390760, 410937,
    268787, 236051, 147966, 356874, 320741, 242464, 408300, 86291, 311713, 378890, 256147, 139632,
    373935, 18701, 171651, 244570, 5861, 249009, 317304, 382955, 274238, 315209, 213359, 113954,
    86669, 209789, 133361, 323048, 305397, 305420, 302003, 407051, 244793, 311290, 220212, 6289,
    374714, 312310, 230498, 19250, 407703, 410690, 362641, 262974, 268985, 295697, 244838, 87055,
    19449, 19511, 6584, 428901, 349011, 19606, 389837, 427034, 422140, 213657, 244909, 305654,
    393475, 394574, 295910, 337203, 125363, 213823, 202481, 57478, 20116, 373889, 202604, 138115,
    406707, 326910, 230728, 393874, 221741, 182625, 41506, 133845, 255441, 407074, 20273, 427996,
    285075, 263439, 207143, 141390, 394310, 148327, 332185, 197951, 32502, 102518, 87638, 379043,
    271162, 419751, 309727, 186766, 227154, 355735, 323438, 227170, 420228, 263553, 408588,
    362805, 427289, 330475, 405071, 87931, 87936, 245217, 159725, 230982, 182963, 327864, 411977,
    253158, 153883, 409556, 389276, 344871, 306217, 183022, 309800, 166500, 358335, 227310,
    384611, 191803, 256743, 291823, 309809, 251679, 312490, 414183, 428691, 7276, 424856, 7296,
    58146, 326433, 332385, 365918, 58181, 358401, 398867, 195944, 335294, 7401, 75495, 259838,
    400711, 245446, 119617, 429310, 380591, 424069, 420973, 196940, 289072, 263880, 364649,
    429320, 214490, 429328, 413203, 426972, 159826, 332528, 256921, 429351, 58415, 426191, 202795,
    416538, 41771, 358472, 406003, 335343, 278405, 7749, 231484, 162587, 88912, 290484, 219278,
    214577, 380676, 421707, 172999, 395335, 418342, 374351, 296744, 328218, 326973, 411037,
    203258, 356751, 89365, 89391, 120084, 407236, 214937, 173259, 89506, 311997, 258903, 22435,
    231791, 220678, 391819, 155092, 183924, 89574, 306826, 399833, 120281, 416149, 341908, 286052,
    178555, 385712, 22682, 324172, 99317, 360823, 227409, 89901, 379570, 241574, 393176, 275998,
    363296, 41881, 215330, 173653, 428095, 162656, 66729, 161686, 110958, 8548, 280923, 342037,
    184106, 411115, 297174, 369501, 120781, 102753, 406644, 238237, 166921, 353098, 51673, 419810,
    176482, 403512, 238330, 53234, 215540, 99588, 414878, 374416, 177198, 307249, 336623, 394901,
    33535, 375051, 428134, 203673, 257498, 289570, 203685, 339270, 397211, 366406, 413629, 393261,
    23740, 356395, 420131, 429167, 321072, 162762, 156154, 342357, 114647, 91076, 247524, 276535,
    384980, 417672, 406226, 176554, 53258, 156293, 370248, 91188, 91276, 184814, 280211, 193121,
    393367, 165461, 414981, 48389, 401616, 289700, 219586, 174729, 385866, 278724, 249324, 128391,
    342559, 385915, 354358, 111110, 392117, 411179, 399379, 371026, 124869, 363506, 42183, 232735,
    300170, 249360, 129307, 235111, 134564, 388775, 405361, 394265, 407933, 78104, 146452, 176629,
    324642, 354596, 278889, 232838, 66108, 92546, 287876, 242690, 157012, 400080, 258073, 258092,
    416227, 78385, 265604, 366670, 241872, 308256, 175135, 252529, 33932, 398468, 411985, 247641,
    221008, 428969, 403163, 317492, 175181, 106760, 350748, 317273, 366807, 233039]
private theorem eq48c450 : m48c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0,
  1) c48c450 = m48c450 := by decide +kernel
private noncomputable def c48c900 : List Nat :=
  [185408, 308378, 345952, 424976, 308426, 402475, 401814, 380947, 298354, 421233, 359210, 138982,
    138505, 176733, 395510, 360282, 135458, 387026, 148547, 374505, 298544, 52405, 308606, 394143,
    42454, 52433, 122642, 100401, 240337, 282077, 210617, 162990, 146955, 165813, 226371, 185536,
    411191, 277720, 379396, 308761, 157502, 327008, 142675, 124343, 210693, 386668, 413850, 42505,
    412506, 205363]
private theorem eq48c900 : m48c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0,
  1) c48c900 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  ((c48c0 ++ c48c450) ++ c48c900) = m48 := (fastChain (fastChain eq48c0 eq48c450) eq48c900)
private noncomputable def c49 : List Nat :=
  [38, 267832, 37504, 195205, 48122, 87, 34397, 77, 78769, 27009, 217470, 279555, 100674, 235264,
    38832, 124430, 34662, 111810, 45722, 266332, 150, 45208, 279244, 42562, 285999, 48889, 104088,
    34443, 44585, 163755, 484, 69812, 193348, 10199, 150292, 78915, 286005, 44610, 169462, 39373,
    298916, 10690, 291497, 42518, 94206, 45351, 61574, 235671, 109217, 157872, 95098, 37954,
    104516, 39307, 94914, 29307, 27500, 27608, 43660, 1026, 109461, 180234, 80282, 222009, 310689,
    64013, 199614, 45932, 80134, 210899, 64889, 205825, 79538, 355267, 259583, 70484, 166956,
    109347, 163839, 158421, 49984, 112190, 403194, 1085, 361412, 11883, 290015, 96125, 279284,
    406946, 235462, 27163, 103281, 100991, 129953, 35826, 80615, 151056, 1167, 63696, 317669,
    28477, 195825, 48593, 44679, 61798, 205845, 80123, 80248, 160704, 200776, 81707, 189705,
    46402, 117478, 108998, 29949, 356832, 159248, 107461, 111930, 108366, 35406, 128627, 35070,
    242859, 128708, 97320, 34856, 158227, 34889, 94609, 300280, 101613, 28115, 71078, 95523, 1462,
    266558, 49973, 28582, 284674, 3748, 13418, 351076, 80692, 109502, 229406, 193536, 378055,
    126987, 327249, 188325, 112677, 331661, 104864, 179455, 272754, 82024, 243991, 222851, 16428,
    81469, 243665, 169795, 12557, 235501, 164491, 117499, 261919, 31181, 302325, 327369, 117568,
    29931, 43147, 15098, 294553, 236806, 180898, 290077, 290921, 124725, 185964, 82578, 102109,
    176123, 338125, 189814, 73456, 46934, 4194, 97993, 40996, 290093, 317697, 190415, 270415,
    229735, 271603, 36631, 82717, 209657, 181099, 375461, 30243, 320108, 266819, 17263, 344081,
    95119, 70961, 129891, 43746, 293900, 11516, 104614, 27957, 369334, 46715, 29359, 304132,
    199797, 136950, 294132, 228329, 199834, 239624, 66400, 375444, 179389, 206374, 194033, 123608,
    176874, 2733, 81988, 383284, 151305, 240740, 71309, 159106, 193610, 235710, 39609, 110054,
    130472, 116012, 123359, 228111, 63748, 181302, 13396, 212459, 36424, 294507, 300637, 95950,
    168943, 167133, 162142, 268612, 190036, 405409, 256072, 212292, 102061, 130742, 196191,
    244255, 196558, 226631, 222923, 198596, 74426, 153232, 299290, 262074, 73517, 83489, 130829,
    50943, 144033, 36542, 252889, 357809, 322798, 151749, 346777, 130949, 243922, 72640, 333747,
    201323, 178305, 30156, 131039, 107528, 143472, 221409, 261709, 300695, 96960, 132228, 56022,
    140941, 82734, 85039, 18044, 115156, 4880, 102392, 396031, 218514, 195477, 389569, 416313,
    284957, 268780, 44382, 376132, 259788, 149517, 410944, 396785, 404117, 409679, 270463, 322961,
    240461, 274187, 309418, 86676, 68837, 86710, 6128, 6268, 258635, 218823, 6567, 20551, 270282,
    309729, 396138, 312418, 106241, 255467, 254159, 311340, 429360, 299663, 301047, 406491, 21225,
    183287, 251828, 424909, 287698, 231439, 385146, 407883, 220241, 367097, 328094, 267486,
    159892, 361260, 418137, 363245, 231913, 22709, 311406, 241600, 179205, 8423, 106544, 155441,
    414418, 403483, 379634, 99663, 176502, 301173, 174146, 387208, 232153, 365406, 328800, 225656,
    134091, 281946, 156676, 134286, 219648, 77691, 426726, 429386, 121914, 375143, 428863, 330244,
    379332, 407400, 254866, 398461, 388106, 78246, 122137, 134896, 424533, 359016, 204590, 342936,
    78506, 345929, 321627]
private theorem eq49 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 4, 3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [266318, 93939, 45153, 38767, 48500, 52551, 293737, 100745, 52615, 129741, 104187, 78999, 63109,
    205590, 111510, 180, 79109, 53652, 10382, 93934, 139972, 193420, 211451, 317036, 37601,
    260916, 80520, 129470, 11580, 42528, 66931, 94476, 150307, 198626, 39026, 55066, 70024,
    103226, 80347, 35029, 107970, 123249, 303706, 169247, 70651, 335510, 150494, 147255, 104776,
    107414, 304435, 84745, 27117, 68493, 294004, 129534, 44604, 35883, 136436, 46702, 124926,
    11831, 95646, 271527, 35484, 206241, 81107, 272608, 112663, 84379, 28911, 151120, 127771,
    54156, 408600, 83024, 195851, 341117, 14418, 181374, 73370, 325230, 96795, 337612, 66839,
    105115, 36661, 370722, 171450, 315157, 86750, 191128, 270685, 339726, 390596, 283420, 385526,
    367747, 32913, 196953, 425347, 192562, 377423, 111000, 115341, 184426, 156094, 397341]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, 7) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [266318, 93939, 166780, 45153, 38767, 69661, 52566, 293737, 129741, 78999, 250, 34572, 111510,
    180, 79109, 10382, 139972, 53652, 79173, 186890, 93934, 150343, 35892, 129470, 11580, 37601,
    129714, 138720, 80520, 150494, 96795, 70024, 80347, 129534, 70864, 107970, 163872, 198626,
    303706, 70651, 180575, 49762, 341082, 74341, 152252, 83130, 84745, 42528, 27117, 150307,
    35029, 1488, 46702, 11831, 95646, 71009, 104607, 71028, 79739, 130093, 68553, 269972, 268509,
    112663, 151120, 54156, 355311, 408600, 167084, 82292, 82327, 142958, 108951, 54607, 212473,
    73237, 194112, 162155, 131737, 107414, 73364, 288297, 343709, 152634, 320127, 390720, 171450,
    372556, 315157, 372664, 111732, 218811, 408764, 346091, 75456, 367747, 196953, 172662, 377423,
    257457, 156094, 176977, 401675, 176620, 226060]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, 5) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26616, 103007, 298897, 45153, 48814, 52551, 69661, 242111, 34572, 129714, 93934, 272280,
    260736, 27117, 260720, 78999, 100745, 112120, 221967, 78877, 79173, 186890, 10478, 211451,
    48870, 39882, 107129, 299049, 70584, 260917, 80520, 163779, 27583, 42528, 80347, 35413, 35892,
    79936, 71028, 1342, 79739, 82814, 267875, 217740, 35883, 1488, 62097, 11024, 11831, 271383,
    272376, 2444, 13632, 254973, 13930, 82108, 2996, 82327, 209542, 72013, 116024, 222650, 239854,
    152252, 83130, 118004, 288297, 244322, 84744, 82640, 55066, 273153, 250375, 344131, 181495,
    152634, 286232, 132246, 221117, 365473, 320127, 152803, 164696, 111732, 191128, 420258,
    352663, 7079, 346091, 58258, 395235, 32913, 196951, 172662, 199067, 8385, 23152, 174125,
    345505, 176620]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, 5) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [266318, 93939, 103007, 298897, 38767, 52551, 48500, 52615, 100745, 205590, 78998, 34572, 53652,
    129741, 79173, 34454, 79109, 266359, 129714, 260720, 211451, 10374, 10478, 317036, 42528,
    94476, 260917, 150515, 299049, 195232, 70584, 1345, 35892, 1838, 123249, 95646, 303706,
    163779, 253884, 107414, 72412, 4127, 304435, 27116, 70659, 44604, 35040, 35883, 1488, 70708,
    11831, 169219, 71023, 39882, 169247, 79739, 271527, 35484, 206241, 176854, 84379, 243635,
    13930, 355311, 82108, 408600, 82292, 55688, 82327, 72013, 223647, 223317, 152252, 123706,
    194112, 185936, 162155, 304406, 102025, 150095, 181374, 340925, 107447, 73370, 288297, 244322,
    84744, 55066, 137385, 250375, 132063, 181495, 152634, 98140, 152803, 191128, 408764, 43382,
    339726, 390596, 346091, 283420, 395235, 32913, 172662, 192562, 276091, 174125, 176620]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [195205, 166780, 37504, 26616, 103007, 52543, 69661, 48800, 93934, 45153, 52551, 180160, 266332,
    279555, 34557, 48467, 26824, 78999, 45722, 139829, 52564, 34425, 94169, 45196, 163755, 79173,
    260738, 106997, 150292, 34443, 69943, 34572, 45351, 27291, 112120, 129714, 27117, 279875,
    44010, 45744, 39373, 104516, 79423, 310715, 279258, 186890, 163349, 147174, 48870, 42528,
    45932, 179239, 211465, 266392, 270035, 109461, 107129, 210899, 115686, 138720, 53547, 64125,
    403194, 27163, 260766, 150307, 80520, 205833, 1342, 217571, 42638, 61574, 189444, 128627,
    49953, 11966, 239542, 35892, 97320, 95523, 54030, 272376, 112036, 79739, 361412, 27583,
    115383, 129534, 1488, 35213, 61798, 28582, 158421, 107051, 70484, 205554, 199797, 35826,
    115791, 300280, 62097, 206226, 95018, 1697, 49973, 70651, 243523, 236332, 199665, 193536,
    167279, 304977, 70774, 44747, 28669, 94609, 11062, 79645, 104614, 71028, 266558, 163728,
    80958, 195665, 270866, 180575, 12766, 180435, 409995, 378055, 158453, 320078, 151096, 164018,
    197276, 167084, 168546, 124668, 54607, 169275, 374598, 73603, 178305, 83891, 288129, 331707,
    84037, 85563, 79936, 1167, 169219, 70750, 322474, 68553, 81027, 228321, 2474, 101274, 188245,
    96262, 160881, 378302, 294185, 299394, 294215, 272754, 282502, 235710, 166319, 229467, 95875,
    71937, 82327, 301815, 282117, 142958, 299218, 116012, 272859, 286214, 243665, 236631, 151561,
    322578, 35681, 278052, 162090, 217981, 229664, 362120, 102109, 288297, 16704, 244322, 73517,
    262088, 252879, 85687, 339899, 267875, 170458, 280521, 239739, 161988, 209657, 181099, 344081,
    29111, 312646, 218453, 132525, 132548, 303300, 200652, 208296, 61999, 261459, 161616, 131400,
    248612, 367104, 31913, 315569, 181201, 223097, 43329, 97292, 186067, 128708, 36037, 261062,
    136950, 199834, 112650, 71172, 166991, 111366, 101301, 123600, 186378, 151305, 71309, 63366,
    186682, 82967, 39609, 389009, 223296, 12482, 50132, 123359, 71468, 117478, 116472, 294760,
    152252, 162155, 96744, 83130, 229693, 261958, 312971, 73359, 72355, 45332, 97780, 290921,
    340925, 124725, 118004, 185964, 143280, 304766, 222923, 262361, 74426, 153232, 96870, 299290,
    299565, 113182, 40996, 107498, 365429, 273153, 110179, 72640, 131039, 170977, 46542, 162299,
    107528, 55249, 152634, 286232, 370676, 335415, 82717, 300695, 132246, 304548, 140941, 212611,
    320108, 115156, 320127, 108851, 4880, 164679, 164696, 325752, 96040, 152853, 227867, 16061,
    248061, 162377, 260627, 85464, 132737, 322857, 223083, 30563, 200758, 376132, 213001, 427712,
    285530, 341366, 310590, 305234, 309328, 287045, 418151, 269710, 234041, 86676, 111732, 38586,
    360217, 254556, 271775, 394557, 19949, 423653, 202396, 356958, 423664, 230738, 409886, 355016,
    41580, 417850, 390220, 387722, 420258, 338359, 306076, 111984, 258705, 352663, 7079, 389955,
    7636, 390008, 380265, 220241, 413916, 88936, 289143, 197356, 33109, 173012, 58853, 173047,
    275676, 414832, 306767, 407309, 338977, 384972, 418922, 120295, 426854, 409076, 231913,
    314030, 411076, 347297, 311406, 241600, 403483, 23152, 379634, 342075, 343594, 238369, 264495,
    99663, 367165, 207593, 51744, 156094, 176977, 180104, 291953, 365392, 328800, 349610, 33621,
    342392, 121229, 207793, 329212, 174957, 428928, 129433, 257858, 277102, 176620, 407400,
    278872, 342773, 240562, 246782, 134896, 424533, 359016, 66755, 385954, 324807, 334823, 142645,
    122776, 246970, 122823, 221939, 298777, 325126, 226349, 363817, 217379, 240364, 329951,
    375218, 350851, 329584]
private theorem eq54 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 4, 1) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [111275, 38, 77, 298897, 38767, 94254, 34397, 87, 111510, 37601, 285678, 100674, 492, 235264,
    235671, 250, 70024, 53518, 64013, 80001, 147141, 104173, 193336, 48881, 136235, 70878, 63696,
    112190, 180234, 129470, 160704, 79877, 109217, 35029, 35070, 28115, 136342, 44585, 72782,
    70933, 44679, 80615, 140316, 44060, 64889, 46702, 162033, 95646, 198626, 29307, 27957, 355267,
    80123, 229406, 339877, 178093, 196514, 112663, 151120, 326884, 201176, 72101, 73364, 206000,
    270415, 229735, 209404, 73995, 101506, 150132, 285999, 80347, 95119, 158227, 96125, 107970,
    163872, 71009, 39564, 49984, 80134, 130093, 369334, 200776, 205893, 239624, 2552, 29538,
    13656, 151113, 110054, 243801, 46402, 341082, 81469, 164219, 13396, 164491, 256072, 356832,
    317669, 82578, 244255, 325294, 189814, 73456, 4192, 84745, 50943, 290093, 117795, 206664,
    149081, 30243, 309177, 18044, 149983, 36826, 259290, 137658, 16282, 305321, 309366, 376178,
    213858, 263529, 357287, 312418, 312441, 274957, 287698, 231439, 316442, 110898, 366061,
    379332, 92506, 134810, 293435, 345929, 321627, 235624, 106912, 385050]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, 3) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [111275, 53389, 157731, 52576, 298, 26701, 136214, 26770, 78877, 193336, 270383, 63178, 199369,
    129685, 484, 94092, 175775, 157839, 53518, 11985, 35984, 167, 250, 272015, 95098, 70584,
    53973, 80001, 147141, 281581, 49392, 104173, 79877, 125488, 126937, 53987, 158227, 288033,
    63696, 64013, 136342, 259372, 49420, 222241, 160704, 293649, 150734, 70933, 12263, 112190,
    129470, 175792, 389748, 84353, 179424, 272508, 12215, 35191, 70903, 72782, 95373, 46702,
    64927, 71009, 39564, 282388, 229406, 339877, 13656, 194033, 254973, 96534, 243801, 206000,
    158740, 62495, 209404, 84164, 48584, 150132, 80347, 112508, 45289, 96127, 30732, 107970,
    205845, 49984, 94805, 272542, 271541, 136964, 66400, 284810, 112663, 13850, 229338, 65343,
    164219, 310890, 95950, 31171, 46910, 73364, 40902, 351914, 73489, 290093, 66806, 117795,
    206664, 113376, 149081, 181495, 309177, 181119, 271575, 405716, 181558, 303222, 98261, 123430,
    327333, 16195, 51224, 284913, 133097, 352165, 239980, 337440, 305321, 376178, 376292, 191186,
    369730, 383695, 213848, 408817, 57550, 357287, 312418, 251608, 352672, 75200, 207442, 245636,
    366061, 409345, 60784, 385973, 52425, 350182, 205145, 208002, 205183, 356667, 391415, 217404,
    385050]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 8, 1) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [267832, 111275, 38, 53389, 298897, 26680, 157731, 148, 260720, 37686, 100674, 10390, 260642,
    78877, 136214, 94092, 235671, 167, 45784, 53518, 158030, 109217, 259372, 281581, 27151, 384,
    221967, 104173, 44585, 126937, 53973, 27756, 70584, 189310, 11985, 35984, 288033, 64927,
    163779, 123306, 254973, 39215, 35191, 35883, 112508, 53987, 12323, 107955, 53795, 46702,
    79622, 61735, 39882, 185756, 142904, 12709, 242006, 71541, 178816, 389748, 229338, 110054,
    229354, 65343, 49810, 272508, 310891, 143805, 177075, 147684, 101968, 29949, 40902, 66806,
    126248, 151790, 84848, 151886, 206664, 113376, 147800, 149081, 56022, 18044, 309366, 313335,
    309418, 376178, 218838, 338343, 274957, 251608, 385941, 285388, 321627]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, 1) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [267832, 38, 298897, 26680, 34397, 199401, 235264, 260720, 87, 484, 242111, 78877, 260642,
    44610, 148, 37686, 44585, 78769, 220105, 285678, 100674, 94206, 235671, 52791, 180234, 195232,
    136373, 107911, 285999, 291497, 39307, 70584, 44679, 48881, 10390, 53973, 80615, 355267,
    259583, 177931, 235462, 109217, 221967, 368556, 64013, 112190, 80123, 229423, 96802, 35413,
    195825, 35883, 261037, 189310, 64889, 39882, 160704, 179424, 254973, 151113, 82108, 105389,
    73456, 170339, 290093, 270415, 261709, 193348, 126937, 80347, 35191, 95119, 158227, 53795,
    124926, 11831, 28115, 163779, 49984, 229406, 66400, 13556, 3905, 81834, 29538, 13656, 194033,
    327249, 185783, 325728, 163597, 159106, 209542, 201176, 110054, 46402, 239854, 272508, 310891,
    261919, 31181, 302325, 29949, 294571, 117663, 317669, 189814, 82640, 153292, 206000, 317697,
    181495, 108085, 132228, 56022, 365473, 18044, 305321, 309418, 396138, 274957, 253180, 385146,
    235827, 22640, 179205, 418949, 174125, 336625, 232153, 333084, 216588, 252448, 321627]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 8, 3) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38, 267832, 26616, 298897, 52543, 103007, 195205, 34508, 48800, 26680, 93934, 78769, 26700,
    52551, 260642, 260720, 34572, 78877, 124437, 38836, 69703, 45196, 112120, 10390, 167, 148,
    45784, 78915, 150268, 45722, 266332, 100674, 79173, 45351, 180160, 69931, 44585, 100745,
    163755, 26824, 44610, 129714, 34795, 195232, 42528, 94206, 150292, 260736, 388, 27116, 37686,
    259372, 27032, 48467, 27151, 211424, 179241, 70484, 63109, 104516, 272376, 79739, 361412,
    48881, 34662, 235671, 52791, 150452, 27756, 221967, 279858, 158030, 115686, 217571, 95294,
    109217, 189444, 163349, 35413, 235462, 115383, 126937, 61574, 39215, 53547, 260810, 70584,
    260840, 189310, 80404, 66989, 320562, 186890, 68464, 53973, 368556, 261037, 97320, 260858,
    49984, 106997, 35826, 35191, 35883, 35892, 95119, 35984, 30732, 62097, 123245, 53795, 39882,
    163779, 344229, 96802, 97915, 110223, 115791, 158195, 79701, 108814, 11024, 79622, 61735,
    80422, 185756, 351076, 82814, 12709, 36197, 123306, 252776, 167279, 364386, 254973, 104864,
    169634, 325728, 82108, 96535, 229352, 147315, 46402, 168546, 151561, 13335, 103741, 223317,
    310891, 294507, 143805, 138790, 40867, 223005, 244322, 170339, 169275, 73603, 280519, 239739,
    273487, 107528, 286232, 370676, 209657, 181098, 41199, 137513, 1359, 28055, 80638, 12323,
    79936, 124926, 115909, 71028, 49973, 158421, 317748, 130328, 116628, 142904, 322490, 242006,
    3905, 312055, 259729, 71172, 178816, 123600, 327249, 36246, 112685, 151096, 201626, 29626,
    331626, 272754, 63366, 159106, 38284, 2996, 71937, 55686, 82327, 351876, 201200, 110054,
    48365, 371265, 124668, 167349, 223296, 67468, 130223, 239854, 152252, 15041, 261919, 320702,
    177075, 211946, 83130, 226892, 180898, 340925, 130742, 222923, 84608, 83427, 40903, 74426,
    153232, 299565, 118056, 113182, 56360, 144033, 153292, 317697, 346777, 30088, 267875, 84848,
    198245, 147800, 55892, 181495, 162299, 152634, 250536, 344246, 161016, 397876, 82717, 375461,
    337417, 132234, 56022, 304901, 170526, 152733, 365473, 18044, 115156, 320127, 162341, 4880,
    229822, 254995, 344081, 418151, 253046, 309418, 323084, 111732, 6567, 338343, 263625, 396138,
    408887, 296384, 253180, 406464, 251616, 119278, 21487, 390008, 220241, 367097, 88936, 120410,
    311406, 241600, 367886, 59514, 418949, 23152, 342075, 405107, 343594, 336625, 334296, 333084,
    356401, 428928, 216588, 257858, 302868, 385485, 342773, 388106, 42367, 385954, 285388, 378678,
    324805, 375580, 407760, 25651, 277425, 429199, 409528, 422493, 428241, 185528]
private theorem eq59 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 4, 1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [37504, 34397, 69661, 104088, 111810, 27163, 235264, 180234, 199401, 279555, 79380, 291497,
    109461, 403194, 314909, 220105, 147170, 210899, 39307, 259583, 211451, 44679, 28115, 112190,
    272225, 128627, 1488, 179455, 290093, 178305, 261709, 193348, 64889, 11831, 129891, 61798,
    1697, 268143, 160704, 303673, 229406, 325661, 13656, 194033, 194063, 331661, 383290, 151305,
    229467, 12557, 36424, 300637, 117478, 229664, 29949, 294553, 290921, 102109, 73456, 73517,
    339899, 270415, 30163, 132246, 269710, 401013, 86676, 191128, 259596, 270282, 318103, 355790,
    352663, 33005, 210187, 267486, 426854, 179205, 370942, 379634, 176500, 301173, 345505, 387208,
    51744, 122137]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, 3) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [37504, 157731, 69661, 27163, 279555, 199401, 52564, 198457, 109461, 403194, 210899, 104173,
    94092, 94260, 53987, 42638, 107911, 1697, 27583, 300597, 179455, 221155, 300637, 129534,
    128721, 270035, 11985, 94609, 300280, 11831, 129889, 61798, 54030, 70626, 125724, 158449,
    314986, 151305, 54155, 161899, 127784, 229338, 36323, 73081, 147684, 29949, 294553, 65464,
    244079, 339899, 151790, 151886, 294631, 105087, 132246, 269710, 401013, 313335, 189389,
    218834, 368957, 355790, 111984, 220226, 426854, 416934, 345505, 90677, 51744, 349610, 399445,
    33916]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, 1) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [157731, 100640, 161794, 94138, 27163, 269856, 78848, 26912, 10229, 198457, 129461, 314909,
    37728, 186588, 66946, 109461, 199445, 272, 94260, 42638, 158369, 53987, 210899, 104173, 69370,
    293753, 193348, 272225, 379745, 53521, 70126, 63145, 53457, 294015, 129889, 54030, 70626,
    27547, 67382, 117412, 300597, 127784, 36323, 300637, 244079, 105087, 161495, 71507, 112525,
    129989, 101593, 101072, 94609, 300561, 11833, 80606, 61764, 105324, 303673, 163915, 314986,
    151305, 54155, 229338, 95888, 110068, 301838, 96596, 14281, 162143, 175920, 170860, 65464,
    31315, 270415, 151790, 294631, 55944, 304560, 179591, 313335, 189389, 218834, 191128, 368957,
    291750, 219194, 426854, 176500, 345505, 257880, 399445, 249394, 33916, 363622, 168269, 317455,
    135423]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34397, 161794, 26912, 104088, 68249, 94138, 10493, 235264, 34443, 111810, 10229, 298916, 78848,
    291497, 314909, 220105, 37728, 186588, 66946, 147170, 109461, 69370, 53641, 199445, 379745,
    211451, 205710, 28115, 104173, 272225, 29250, 95488, 129891, 40578, 117412, 300597, 14281,
    300637, 193348, 35406, 112525, 80098, 44679, 266625, 129989, 180334, 64889, 11831, 193873,
    123249, 124514, 11413, 70626, 61764, 142791, 105324, 303673, 229406, 357333, 96310, 223174,
    314986, 243635, 81988, 151305, 179455, 54155, 82967, 95888, 181302, 96596, 36424, 162142,
    73295, 15071, 73456, 73517, 170860, 31315, 270415, 30163, 55955, 300551, 313335, 86676,
    334244, 191128, 270282, 368957, 318103, 355790, 291750, 352663, 224726, 267486, 155157,
    421783, 179205, 176500, 301173, 345505, 51744, 134761, 122137, 399445, 249394, 363622, 403928,
    92974, 100317]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38, 267832, 26616, 298897, 103007, 195205, 87, 34508, 34397, 78769, 110, 52551, 26700, 199401,
    260642, 38832, 42562, 78877, 260720, 124430, 279555, 484, 45722, 34572, 111810, 48467, 235264,
    34443, 148, 34454, 100674, 112120, 314909, 10199, 106997, 27116, 129714, 104088, 193348,
    34662, 94206, 100745, 10229, 44585, 163755, 10478, 44610, 61574, 27032, 298916, 94138, 42528,
    286005, 126937, 260736, 272280, 63109, 221967, 211451, 48198, 291497, 39307, 147170, 79173,
    220105, 235671, 79380, 10690, 37686, 48500, 10390, 109217, 195794, 100854, 195232, 277826,
    53547, 64889, 235462, 266392, 109461, 299049, 361412, 42518, 43660, 35413, 44679, 112190,
    79739, 95294, 48881, 70584, 260917, 80098, 123249, 71028, 38976, 79538, 49984, 112375, 80123,
    406946, 272376, 103281, 35883, 72782, 261037, 48593, 34889, 205710, 49925, 28115, 39882,
    36197, 261109, 110223, 375461, 35826, 35191, 35040, 142175, 123201, 53795, 79622, 101613,
    124926, 129891, 1462, 49975, 158421, 163779, 27957, 160704, 82814, 252776, 286203, 101301,
    378055, 206374, 167279, 314986, 320638, 123608, 327249, 188325, 168910, 112677, 81988, 151305,
    179455, 13930, 159106, 82108, 193610, 222851, 55688, 209542, 105328, 72013, 223290, 96535,
    46402, 63748, 223317, 36424, 294507, 300637, 123706, 143805, 243839, 341117, 107447, 73370,
    258474, 73456, 55796, 170339, 84744, 40996, 41051, 144033, 158759, 267875, 270415, 243922,
    30156, 209290, 286232, 261709, 151901, 82717, 209657, 181098, 82734, 152803, 108366, 35406,
    44604, 35892, 80638, 28669, 70708, 108814, 196084, 95232, 35984, 150966, 300280, 11024, 11831,
    124514, 80422, 115909, 71079, 143005, 13472, 2444, 80692, 303673, 229406, 222768, 71172,
    43030, 13656, 194033, 36248, 151096, 243635, 254973, 383290, 281503, 2996, 82292, 82327,
    322498, 110054, 229352, 116024, 163562, 222650, 181302, 12557, 117478, 261919, 31181, 162142,
    302325, 327369, 15071, 236806, 180898, 290077, 256072, 107414, 340925, 124725, 130742, 159248,
    317669, 4127, 138788, 97839, 304766, 175920, 189816, 74426, 300340, 143980, 73517, 170860,
    18015, 153292, 30039, 190415, 250375, 346777, 72640, 229588, 198245, 186022, 178305, 181495,
    284890, 109874, 152634, 337417, 132228, 56022, 221117, 140941, 304901, 365473, 18044, 4880,
    415342, 240461, 274187, 218798, 400687, 86626, 372643, 309418, 86676, 68837, 6128, 218823,
    369701, 191128, 86927, 202126, 145479, 139677, 259596, 357594, 43382, 270282, 309729, 318103,
    355790, 396138, 413742, 352570, 311340, 245286, 21225, 183287, 32913, 21768, 407883, 220241,
    267486, 338772, 367796, 120295, 245765, 363245, 311880, 120410, 421783, 311406, 370942, 23152,
    173849, 337940, 238360, 174125, 176500, 301173, 345505, 387208, 336625, 37293, 192983, 257858,
    176620, 379332, 317229, 388106, 204590, 342936, 363622, 161169, 25651, 351427, 188093, 407459]
private theorem eq64 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 4, 3) (1, 0, 1) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [93939, 37504, 48122, 205590, 78915, 27009, 160766, 49266, 45351, 157872, 52615, 285999, 180234,
    186588, 403194, 70484, 53641, 27163, 150515, 166956, 61567, 69988, 53652, 169462, 1488, 80134,
    94476, 298967, 317036, 29250, 150725, 1838, 243991, 188439, 81469, 70659, 128627, 112503,
    1298, 96125, 70961, 49628, 1167, 104614, 28721, 12263, 35484, 331661, 2733, 84371, 321402,
    104864, 355311, 46824, 38284, 116012, 169795, 43147, 102025, 72412, 185964, 196558, 222923,
    136818, 262074, 4194, 290093, 98140, 115156, 299663, 283420, 22640, 286397, 106544, 342075,
    281874, 330244, 407400, 290667, 398457, 204488, 333348]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, 7) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37504, 26680, 48814, 52543, 48122, 78915, 69931, 266332, 27151, 45351, 157872, 285999, 180234,
    186588, 403194, 70484, 69703, 210899, 27163, 150292, 169462, 189444, 186890, 317036, 80134,
    27009, 115383, 29250, 128627, 1488, 129989, 166956, 351076, 124437, 39215, 368556, 70961,
    123245, 104614, 1965, 321402, 104864, 46824, 38284, 169795, 130223, 290921, 185964, 212315,
    196558, 153232, 299290, 73603, 290093, 55892, 107528, 250536, 115156, 86710, 111732, 74809,
    405882, 352663, 299663, 406491, 426854, 22640, 367886, 418949, 342075, 356401, 407400]
private theorem eq66 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 8, 5) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26680, 48814, 52543, 68249, 69931, 69703, 27151, 45351, 94472, 53641, 70484, 249565, 104516,
    186588, 69370, 150292, 150452, 150506, 27756, 199445, 10493, 115383, 186890, 288025, 104173,
    124437, 189444, 29250, 368556, 95488, 129989, 66989, 260858, 212315, 73603, 55955, 250536,
    388, 260840, 123245, 180334, 193873, 70626, 35484, 357333, 81828, 84371, 104864, 38284, 71884,
    371265, 169795, 130223, 31315, 55892, 320127, 229822, 344081, 313335, 376185, 86830, 111732,
    317973, 209906, 368957, 405886, 296384, 387755, 352663, 119278, 21487, 89820, 186233, 257336,
    367886, 418949, 356401, 216588, 290667, 399453, 92974]
private theorem eq67 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [53386, 52543, 48814, 48122, 68251, 49266, 69931, 27151, 157872, 94476, 123065, 69370, 27009,
    160766, 53645, 186588, 27163, 10493, 293786, 166956, 150506, 69703, 69988, 169462, 158949,
    150515, 80134, 61567, 298967, 317036, 29250, 129989, 109995, 1838, 260858, 188439, 337614,
    291610, 98140, 124437, 260840, 368556, 158195, 70961, 193873, 293900, 70626, 1965, 84371,
    321402, 321164, 46824, 38284, 72412, 73603, 290093, 55892, 250536, 110254, 376249, 86830,
    351770, 162437, 368957, 405886, 387755, 299663, 245311, 22640, 424390, 186233, 349426, 257336,
    426931, 76611, 204488, 319086, 269532]
private theorem eq68 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 8, 7) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,4,3) (1,0,1) R05.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,4,1) (1,0,1) R05.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,4,1) (1,0,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,4,3) (1,0,1) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,4,-1) (1,0,1) R05.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,4,-3) (1,0,1) R05.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,4,-3) (1,0,1) R05.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,4,-1) (1,0,1) R05.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 23 29 dirs23 dirs29 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo8.R05.PosY
