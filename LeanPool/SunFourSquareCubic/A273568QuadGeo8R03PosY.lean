/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.PosY
/-- Packed bitset 0 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask0 : Nat := sunMask% [
  "g12/474ccffcfcccccccccf64cd4ffffff5f7cc466eee6f6ccecffffff4ffcf44c6ed45f5df74cccc4446c",
  "c4444cffffffff744fc4f67fe6cccccc5ffcc4g24/474efff4fefffffffff64effffffff6f6eff446eff66",
  "ceff54ceffffffffc46effef6eff6efeffffffffc54eff45feff444fff667fffccceffff5efff66eg20/47",
  "6d5ff4fcd46f6e76f65c54ffffff4f6c564cfc54464e7c454c5675fd55446f54ffffffdfdd55ffffffc44c",
  "ff4efc7f444d54667ff6ccccdccfccdcf6ee774cfc55g12/d75d5ffffddd544c45f64c55ffffff4f6f5d44",
  "4c4d666eef444c474cfc45446c554f6c454ccf4d44fc454f4cff44fc75ffffff667f67cccccd4f6cc5f66e",
  "67444c45g12/57ff5ff7fff74cfd44fffddeffffff4ffd4444fd4446fdeccefdce4ffff466ff764ffd44cc",
  "fdcc44fdf4ccfdff44fd674cfd4cffffffccfdcc5ffdc4f6ff6744fd4g13/67cc4ff4fcc5fcfccdf64c55f",
  "fffff7f7d55644cc5664c6f644c4764fc45f47c576f4c456cecf564ec45744dfff4fd65fffffff67f67efc",
  "ccdef4cc5f66e67644c45g12/4fcd4fffffff6fce64ffcf54ffffff4fec444fedf46fcc6c5ffc466ffe664",
  "fecd64fcc444fec444fff645fddff4ffc6f4fcd446fff66cfcccc4fcccfffee675ffc55g19/4ffc4644f44",
  "f64f54g12/755f5fffffff666f6664ff44646f546f4f446ccf44746f4474cfffffffff644fc4f67f66efcf",
  "ce6f4fc4f6ef67645f45g12/574c6fffffffcfccecf64c75ffffff7f6c64fc4c66474c6cffffff44fc74c4",
  "ec746ffc644cdc64cf6c65444eff46fc6544ffe466ff66ddddfd5f4ffcffffff444c6dg12/5f5d5ffffdd7",
  "555d55f75d57ffffff5f7d555d5d5fdfddfd55fd5f55fdf5d57d575f5f555ddd55557f55555dff75fd77ff",
  "ffff777fffddddfd5f5ddfff7fff777ff7g12/476cfffcfcfcccecccf66cdcffffff4f6edf446cdcf66cec",
  "ccecce44feccf56cdd4ffccc4cecce446ccc446cff64fcedf46dcceeffefcfeccc6f6eeefe6eef6e6feg13",
  "/5f5f5ff5fdf57f5d55f7fd55ffffffdf7d55777f77575d7d555f5755fdf5557d557f7f777fff77557d55d",
  "dddff5ffd75555d55g12/df5fd5f77f77ddfdddg14/cccffffdcccdccccffccdcffffffffececcdcccccfc",
  "ceccfccceddfdddcdecdeffccfccdcfccddeccccffcffedfcfdcfcfcfefffeecdfcccdfccfcffeeefddffd",
  "g13/474c4ffcfccc444c44f64c54ffffff4f6e5446cc54464c6cf4fc4664fe4f446cd47f5d5d4cce44447f",
  "4f64cdff6ffe6f44fd4f777ff7cccdccfffcccf66ef7444cf5g13/7ddfff5fdf557dd75f7dd7fffffff5ff",
  "d75ffffff77ff7f55df7f55fdf555fd75ffddfdddddff55fd7575ddff55fd757fdd757fff77ddddfd5fddf",
  "5f7ff7775dd75g12/47fecff4fec644fe45ffffddffffff4fff44f6fe5446ff6f44fe6644fe6466fef65ff",
  "ec5ffffff46fe445cfeff66fe67ffffffeeffeeccfecc6ffecff6fe6f44ff75g156/dffcfffcfcfcccecfc",
  "ffecfcffffffdfecfcceecfddffdfdccecfeccfcfcccecfcffffffefeefeffffffccfcffeefeffceedffef",
  "fffeccecfcefecfcfeeeffccecfdg156/4f4c4ffcfcfc6c4c44fe4c74ffffff4f6c444c4c44cecfec4efe5",
  "fddfdf5fc6c544f4c44fffffffc6c444c4fff4cfc654dcd4c6f7f66cccecc4f4cf4fe6e675c6c45g12/4f5",
  "cfffeffcc5c5c44fe5cf4ffffff4ffcf44cff444f5c6c4c7c464cfc5f4c7c564ffc4f7fff77ccfccc6e7ef",
  "f4cff654c5d446e7fe6ccddcccf7cc6fe7e774c5c45g12/7ffefff6fef6766e76f66f76ffffff7f6e76776",
  "e76feeefe766ef67ffe76766e777f6e767eee76766e7ff77ffffeffff777f77767ff6feeefe7f7ef6fffff",
  "ffeeg15/cfeceffffdccffecfcg12/4f6c4cff6cff4f6c6cffffff6ffc4c6fecfc4f6d4c6fee7ecf6c4c4f",
  "ecff4ffc6dffffff6f7f6edfeccc4f6cccff6e6f4f6c4dg12/47ccfffdfdf54cccf6f6ccf4g11/74fcef44",
  "6ecfec4ccf777ffff44ecf54fccf4ffffff44ecfc44cffff4fcf544cdffeffffeccccfdg12/c4fcf5g12/c",
  "fdceff4fccc4cccfff7cc5cffffff5ffd5d44ccfc57dd7d44cc4e44fc5c44ee5ffffc4c4ccc4cccecccc4c",
  "cff46fc6d4cfd5c66ff6ecccccc4fcfcef6ee6g19/4f4f6ffcffe46e6f66fe4f74ffffff4fff744ecff44e",
  "ff6cfc4f765eff644c6f744f4fe44ccf6ccfeffccf4fff4dff654c4f647f7f77eeefee4f4feffe6fefff4f",
  "65g12/474c4ff4fec466eef6f64c55ffffff4f6c44c44c444ffc6fffffffc4fdf46f6ef6cf5c447ddd55cc",
  "eccc446fff44fc75444d4c667f66cceccc4f4cc4f66e77cccccg13/577d5ff5fdd5557d55f77d7fffffff5",
  "ffd5d777f77f77f7fff7d57d5fd55557f555f7d555dfd5d557d555d7fff77fff7557d5577ff77ddfdddff7",
  "fd5f77f77557df5g24/555f5ff77f5fffffff5f7f5f555fdf775f7fd75f5f7fff7f55ff5f7f7f7fffdf5f5",
  "57f5ff77fff55ff7f555f5f7fff7fffffff5f5fdfffffff575f5g13/474efffcfeff444e5ff64e5fffffff",
  "5fff5f444e5f57dfff4c4f5f54fe5f647e5f4f4e5fccce5fffffff444efff5ff7f445f7ff67f7fcceeff5f",
  "5fdff76e7f444e5f"]

/-- Packed bitset 1 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask1 : Nat := sunMask% [
  "g12/474ccffcfcccccccccf64cd4ffffff4f6cc4666ee6f64cecffffff4ffcf4446cd45f5dd54cccc4446c",
  "c4444cffffffff444fc4f67fe6cccccc4ffcc4g24/474efff4fefffffffff64effffffff6f6eff444eff46",
  "4eff444effffffff446eff6f6eff6eeeffffffff444eff44feff444fff667fffccceffff4efff66eg20/47",
  "4c5ff4fcd46f6e76f64c54ffffff4f6c5444fc54464c7c444c5655fd55446f54ffffff5ddd55ffffff444c",
  "ff44fc7f444d54667f76ccccdccfccdcf66e7744fc55g12/575d5ffffdd5444c45f64c55ffffff4f6f4544",
  "4c45666e6f444c4744fc45446c554f4c454ccf4544fc454f4cff44fc65ffffff667f67cccccd4f4cc5f66e",
  "67444c45g12/57ff5ff7fff744fd44fffddcffffff4ffd4444fd4446fd6cccfdce4ffdf466ff764ffd44cc",
  "fdcc44fdf4ccfdff44fd6544fd44ffffffccfdcc4ffdc4f6ff6744fd45g12/674c4ff4fcc5ecfccdf64c55",
  "ffffff7f7d55644c45664c6f644c4764fc45f46c556f4c456cccf5646c45644cfff4fc65fffffff67f67ef",
  "cccd6f4cc5f66e67644c45g12/4fcc4fffffff4fcc44ffcf54ffffff4fec444fccf44fcc6c4ffc466ffe66",
  "4fec544fcc444fcc444fef445fddff4ffc6f4fcd446fff66cfcccc4fcccfffee674ffc45g19/4ffc4644f4",
  "4f64f54g12/755f5fffffff666f6664ff44646f546f4f446ccf44646f44644fffffffff644f44f67f66efc",
  "fcc6f4fc4f66f67644f45g12/474c6fffffffcfccecf64c74ffffff4f6c64f44c64464c6cffffff44fc644",
  "46c744ffc644ccc644f6c65444cff44fc6544fd6466ff66ddddfd4f4ff4ffffff444c65g12/575d5ffffdd",
  "5555d55f75d55ffffff5f7d55555d5fdfddfd55fd5f55fdf5557d555f5f555ddd55557d55555dff55fd75f",
  "fffff777fffddddfd5f5ddff77fff777ff7g12/476cfffcfcfcccecccf66cdcffffff4f6ccf446cccf66ce",
  "cccecce44fcccf46cdc4ffccc4ceccc446ccc446cff44fcedf46dcceeffefcfeccc6f6eeef66eef666feg1",
  "3/575f5ff5fdf55f5d55f7fd55ffffff5f7d55777f77575d7d555f5755fdf5557d557f7f777fff77557d55",
  "ddddff5ffd75555d55g12/5f5dd5f77f77ddfdddg14/cccffdfccccdccccffccdcffffffffeccccdcccccf",
  "cceccfccceddfdddcdecdcffccfccdcccccdeccccffcffcdfcfdcdcfcfefffeecdfccccfccfcffeeefdddf",
  "ddg12/474c4ffcfccc444c44f64c54ffffff4f6c44444c44464c6cf4fc4644fc4f446c545f5d554ccc4444",
  "6f4f444cff6ffe6f44fd4f777ff7ccccccfffcccf66ef7444cf5g13/7dd7ff5fdf555dd75f7dd7fffffff5",
  "ffd75ffffff77ff7f55dd7f55fdf555fd75ffddfdddddff55fd7555ddff55fd755fdd7577ff77ddddfd5fd",
  "df5f7ff7755dd75g12/47fe4ff4fec444fe44ffffddffffff4fff44f4fe4446ff6f44fe4644fe4466fef64",
  "ffe45ffffff44fe4444feff66fe67ffffffeeffeeccfecc4ffecff6fe6f44fe45g156/cffcfffcfcfcccec",
  "fcfeecfcffffffcfecfcccecfcdffdfdccecfeccfcfcccecfcffffffeeeefeffffffccfcffeefeffccedff",
  "eefffeccecfccfecfcfeeeffccecfdg156/4f4c4ffcfcf44c4c44fe4c54ffffff4f6c444c4c44cecfec4cf",
  "c4f5dfdf5fc6c544f4c44fffffffc6c444c4fff4cfc654c4d446f7f66cccccc4f4cf4fe6e674c4c45g12/4",
  "f5cfffcffc44c5c44fe5cf4ffffff4f7cf44cff444e5c6c4c5c464cfc4f4c7c544ffc4f7fff77ccfccc6e7",
  "eff4cff654c5d446e7f66ccdccc4f5cc4fe7e674c5c45g12/77fe7ff6fef6766e76f66e76ffffff7f6e767",
  "66e76feeefe766e767ffe76766e767f6e767eee76766e7ff77ffffeffff777f77767ff6feeefe7f6ef6fff",
  "ffffeeg15/cfeccffffcccffecfcg12/4f6c4cff6cff4f6c6cffffff4ffc4c4f6c5c4f6c4c6fee6e4f6c4c",
  "4f6cff4ffc6dffffff6f7f6ecfeccc4f6cccff6e6f4f6c4dg12/47ccfff5fdf544ccf4f6ccf4g11/74fccf",
  "446ccfc44ccf677ffff44ecf44fccf4ffffff44ecf444cffff4fcf544cdffeefffeccccfdg12/44fcf5g12",
  "/cfcccff4fccc44ccfff6cc5cffffff5ffd5d44ccfc57dd7d44cc4e44fc4c44ec5ffffc4c4ccc4ccceccc4",
  "4ccff44fc6d44fd4c66ff6ecccccc4fcfccf6ee6g19/4f4f6ffcffe46e6f66fe4f74ffffff4fff644c4ff4",
  "4eff6cfc4f664cff644c6f744f4f644ccf64cfeffc4f4fff4cff654c4f647f7f77eeefee4f4feffe6f67ff",
  "4f65g12/474c4ff4fcc4666ef6f64c54ffffff4f6c44444c444ffc6fffffff44fcf46f6e764f4c445ddd55",
  "cceccc444fff44fc65444d44667f66cccccc4f4cc4f66e67cccccdg12/577d5ff5fdd5557d55f77d5fffff",
  "ff5f7d55777f77777f7fff7d5755fd55557d555f7d555dfd55557d55557fff77ff77557d55777f77ddfddd",
  "ff7fd5f77f77557df5g24/555f5ff75f5fffffff5f7f5f555f5f575f7f555f5f7fff7f557f5f7f7f7ffddf",
  "5f557f5f777fff55ff7f555f5f777f7fffffff5f5fdfffffff555f5g13/474efff4feff444e5ff64e5ffff",
  "fff5f7f5f444e5f575f7f444f5f44fe5f446e5f4f4e5f4cce5fffffff444efff4fe7f444f5ff67f7fcccef",
  "f5f5fdff66e7f444e5f"]

/-- Packed bitset 2 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask2 : Nat := sunMask% [
  "g14/dfdffffcfffffdddg56/cccffffffeg14/dffdffffffffccceffffecg31/6fefffffffff74eg10/6ff",
  "ffefefff7ffffffcg17/7g29/5g10/ecefffffffff66g25/dffeffdffffffff65g14/6fffff5f77g29/dfd",
  "g21/5ffcf77g14/cg11/7g14/dg17/dcg28/ccg17/efffefffffffeg11/dg16/ddfdfffdfdfeefffffdffd",
  "g27/dfdfffdg11/dfcf7fff5f7ffffffffceg25/7fffefffffffffd7ffefdfdfffffffffdfdfffff4f6ff6",
  "ff7ff5g161/dg11/7g22/dg11/e66g15/eeffffd5fffff66fffffffffd7ffffdfcffff7g10/dffffff7fff",
  "ff55g19/effefffff5ffe6g17/5g11/6f67g16/efffffffff7f6g14/efffdffff7fffefcfffffedffff7g2",
  "0/7df7g10/dfdf75dg10/7dfdff5d77f77g25/7fffff7fff7f77g10/77f7g21/dfffffff77f7dg15/ddfff",
  "fddff7fd55ff7dg10/7g37/7fffff7fffff7g10/d77g15/dfdg13/77ff7g14/edfffffdfffffdddg14/6ff",
  "ffffdfcffffffffefeeg21/dcg21/6dfeffffffffedecffffefffffefff7g22/7fffffffff5f7g15/5ff7f",
  "f7f7ffffff7g28/77ff7g11/5ff7g20/5f77ffffffffdg160/5fffffdffffffff7g15/dffdf5dg28/7ffff",
  "f5g42/dff7ffff7fffdg14/ddfff7fffffffdf5f7g23/7ffffffff7g22/dfff7fff7g11/5ffdffdffff7ff",
  "ffdfdfffffff7fffff7df75g16/dfffffdfffff75g21/e54g10/66g15/eeg10/e66g27/efcfffeefffff6f",
  "fffff5g159/cfffefcfffffdfdfffcg11/dfdfeedg10/effeg21/eg21/eeg18/cfcfeeg169/dffffdg22/7",
  "fffffdddg11/dg15/7g35/7fffffdg17/7g22/effcfffffddfeg15/cg16/ceg16/eg11/eg12/dfefffcg10",
  "/ccg37/7fffff7ff77f77g11/7ff7f7ff77ffffffff7g17/7f7fffffffff7g16/77ffff7g15/7g26/edfff",
  "ffdg34/7g23/7fffffeg18/dfdffffffff7g12/dfcff6ffffffffdg15/eg13/7f6feg13/7fffef6f7fffff",
  "ffeg17/efffffffff7fefeg11/5f6g11/efefdg13/7fff5g14/deg15/7deg15/6cffdffffffffeefeg20/c",
  "ecg17/7ffffffdffff7ffececcffffeff6ef6g35/77fe4g16/efff5ffffffff4f7g15/7feffecg19/75fef",
  "ffdffff7ffeffeg11/efff5ff5g22/cff7fff7ff4g47/7f7fffdfffffffeg12/5f75ffdf77f7fffefccfff",
  "ff4feffffffffdg16/dg11/d5g23/77f7fffffffd5g17/7ffffffff7ff77g15/dfdfffffffffdfdfffff5g",
  "11/dg25/7ff7ff7g12/7ffff75ffff7ffffff5f7g21/dffff7ff7g14/7dg29/5f7g16/efffefefff7fffff",
  "f6eg28/4g23/dg22/7fffff77ffffeeefffffffff77fffffffff"]

/-- Packed bitset 3 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask3 : Nat := sunMask% [
  "g86/cfcg21/dffdffffffffcfcfffffecg43/74eg10/6ffffffeg58/5g11/cg10/66g56/efffffdff7g29/",
  "dg23/5ffcg17/cg11/7g208/eeg40/7g24/6f6ff6ff7g176/7g22/dg11/e66g22/5fffff66fffffffffd7g",
  "29/7ffffff5g28/7ffe7g29/6ff7g26/7f6g18/dffffffffefcfffffedffff7g20/7ff7g15/7g11/7dfdff",
  "fdffff7g31/7fff7f77g10/77f7g21/dfffffff77ffdg28/7fff7g55/7fffff7g11/77g17/dg13/77ff7g1",
  "4/eg29/6ffffffffdg34/dg21/7g11/efecffffefffffffff7g50/dg83/dg11/dg160/7g33/dg37/5g45/7",
  "ffff7g18/ddg13/7f7g59/7fff7g11/5ffdffdg19/7fffff7fff5g28/77g21/efcg10/66g27/e66g29/cg1",
  "0/effffff5g159/eg17/eg13/dfeeg11/eg47/eg18/efdfeeg469/77f7g15/7g176/7g50/cffeg24/eg13/",
  "7f6g19/efefffffffffeg27/7fffeg11/5f7g15/dg17/5g14/deg15/7feg28/eeg22/cfcg17/7g14/ecfcf",
  "ffffeff6eg37/77fe4g16/efffdffffffff6f7g15/7ffffecg19/75fefffdfffffffeg18/5ff5g32/dg61/",
  "eg27/efeefffffeg27/dg12/7g35/5g48/dg11/dfffff5g11/dg31/7g12/7fffffdg11/7g23/dffff7g18/",
  "dg29/5g35/eeg28/cg23/dg22/7g12/eg10/7g10/"]

/-- Packed bitset 4 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask4 : Nat := sunMask% [
  "g14/dfdg10/dddg80/dffdffffffffccffffffecg43/74g11/6g17/cg17/7g29/5g10/ecg52/7dg14/efff",
  "ff5ff7g29/dg23/5ffdg17/cg183/dfdfffdg13/cf7fff7g10/ceg25/7fffefffffffffd7ffffffdffffff",
  "fffdfffffffff6ff6fffffdg161/dg47/66g22/5fffff66fffffffffd7ffffffcg29/dg28/dfffeg17/7g1",
  "1/6g29/7f6g14/efffdffffffffefffffffedg39/dfdff7g11/7ffdffff7fff7g31/7fff7f77g35/dg11/d",
  "g15/ddg10/dffff7dg10/7g43/7fffff7g11/77g15/dg34/edg11/dddg14/6g43/dg21/7ffeffffffffede",
  "g11/eg36/dg17/dg83/dg11/dg160/5g33/dg37/5g69/ddg11/dfdf7g59/7g18/dffdg19/7fffffffffdg1",
  "6/dg12/dg21/e74g10/66g27/e66g27/efffffeefffffeffffffdg159/cg11/dfdfffcg13/dfeeg11/effe",
  "g43/eg19/cfcfeg170/dg155/dffeg32/eeg28/eg12/dfffffcg10/eg50/7g15/7f7ff77g146/7g23/7g50",
  "/eg27/eg15/6feg17/ef6g37/7fefeg11/7g13/efeg19/dg15/eg17/eg15/eeffdffffffffeffeg40/7fff",
  "fffdfffffffececffffffffeffeg38/e4g16/efff5ffffffff6f7g20/ecg19/75fefffdfffffffeg21/dg3",
  "2/4g47/7g26/7ff5g11/efcffffff6feg25/dg11/ddg34/ddg48/dfffffffffdfffffffdg11/dg31/7g12/",
  "7ffff75g35/dffff7g114/5g23/dg46/7g10/"]

/-- Packed bitset 5 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask5 : Nat := sunMask% [
  "g15/eeg15/dcg16/eefeg32/cdccfffffffffdg10/efefffffffffcfccg32/eeg15/64eg15/cfefff7g42/",
  "6ffff5fffffe6g10/ecfffff7ffff66eg36/77f77g11/6e76fcfeddf77g17/eg11/dd55fffffffffcg10/7",
  "f77ff7ffffdffddfffffffefefffdfdf5g31/ecdg15/ccdfdfffffffcfdg10/eg10/ccffdfffffffffdg22",
  "/dffdfffffffeeffffddffdg28/7ffffddg10/d55fffdfdf7fffffeffceg15/dcffffffff7fffffefdfff7",
  "fd7ffeffeg12/dfffff7f6fff7f7fdg174/7g22/dg12/46g15/cccfffd5fffff66fffffffffc7g17/dg11/",
  "77fffff5g28/77f67g16/ddfdffffffff66f67g25/77f6ff5g11/7fff7ff7f7fffefcg11/67ff5ff5g14/d",
  "g16/75dg10/7d75ffddfff77g31/77ff7f77ff7ffff7fd77f7fff7g14/7g10/57ffdg28/77f77g13/ddfdf",
  "fdffffffff5ff5g11/dfff7f55fdff55ffff77fffffff7ff77g13/dfffdg13/7fff7g14/eg29/6ffffdfff",
  "dfffffffeefdeffffffffefdfffffccfcffcefffffffceg10/77g11/efecg14/7g31/77f7fddg10/d55g13",
  "/57f7g11/dfff7f77ffff77f77f77fdfdfffffd75ff7f7g15/7ff7f77f77fdfdfdg14/ceeg15/ccdg14/dc",
  "ccfffffffffccceffffffffefdffffcfcffcfccg13/dfcfdffffeffffffffdffccg49/7ffdg11/ddffdffd",
  "g22/dfffdf5dfddf55fffffff5g36/7ff7f57ff7g14/dg14/7g25/7fffff7g18/ddfdfdfdfff7ff77fffdf",
  "ffffff5ffff77ffff7g14/7fff7f5fdf5g28/7g22/edcfffffffdfe66g16/d5fffffffffe66fdfffffffeg",
  "19/cfffffffffe6ffdfff5g159/eg17/cg11/dfdfeeg10/cecg10/eg22/cfcfffefeffffeg10/dfffdffff",
  "fffeeg197/7fdffddfdg11/dg16/ddg20/dg12/7ffffddfffff7fffff7fffff7g32/7ff7g14/7ffffffff7",
  "g31/77ffffffff7fffffff77ff7f77g14/7fffff7f77g34/77f77g11/7f77g32/7f77ffffffff7f7ff77g2",
  "9/7ff7g26/eeg35/dg28/7dfcffeffeff7eg28/effeffffffff6eg22/deg15/edg17/defcfffffffffcg19",
  "/eg19/efcg16/dffdg15/dfdg14/dfeg14/7cg13/5g14/7dg11/efdfffffcffecfcg17/7ffeg11/ecfcfff",
  "fffff6eg23/dg13/77fe4g13/7ffedffdfffffffe4f77g14/5fe5fccfedffffffff6ffffdff75feffefff7",
  "f7ffeffeg11/effffff5g29/7f77g16/efffdg20/efffff7f45ffff77ffffeff46ffff6ff75ffffffff7ff",
  "fffeffdff7ff7ff6f7g35/7g27/7fffff7f5g15/7dd5fdfdddf77f77fd7g11/7ff7fffffffdfffdfffff7f",
  "77f77f57df5g31/77g11/7f7ffddffff77ffff77f7g15/7f7fffdffff7ff7g17/7g15/7g11/5g34/7g29/d",
  "dg17/dffffddg10/5fffff7fffff7g11/dg11/7g10/"]

/-- Packed bitset 6 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask6 : Nat := sunMask% [
  "g158/eg17/eg16/dfffff7g42/6g10/e7g23/6g53/6ffffdfffdf7g32/d5g20/7ff7ff7g16/efffffdfff5",
  "g32/dg16/ddffdg85/dfffdg46/7g18/eg46/eg18/7g184/7g22/dg13/6g15/ccefffddfffff77ffffffff",
  "fdg30/77fffff5g158/dg17/ddg11/dffffddg53/dg33/dfffdg28/77g22/dffffffff7ff5g11/dfff7fd5",
  "ffff55g49/7fff7g14/eg29/6ffffdfffdg11/effffffffefdfffffceffffceffffffffeg10/77g61/77ff",
  "fddg10/ddg14/5ff7g15/7ff7ffff77f77f77g11/dff7f7g18/7f77f77fdfdg16/cg17/cg16/dccg10/ddg",
  "17/cfefffffcg13/dfdfdg70/dg11/dffffffdg22/dfffffddffff55g49/dg33/7g25/7g27/dfffdffffff",
  "77g22/7g14/7fff7f5fdf5g51/edcfffffffdg21/5g51/eeffdfff5g159/eg17/cg11/dfffeeg10/cg35/e",
  "feg10/eg22/eeg217/dg17/dg20/dg212/7g15/7f7g33/7g11/7f7ff77g203/dg48/cg41/dg35/dfdg14/d",
  "g17/cg28/7dg11/eg34/eg23/6g38/77ffdg13/7fffdffdffffffff7f7g15/5ffdfffffdg17/dg65/7g52/",
  "c5g13/6g108/7f5g15/7dd5fffdddf77f7fff7g11/7ff7g17/7f77f77f5fdf5g55/77ffff7ff7g26/7ff7g",
  "17/7g175/"]

/-- Packed bitset 7 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask7 : Nat := sunMask% [
  "g158/eeg15/66eg15/cfffff7g47/5fffffe6g23/6eg36/7ff77g11/7f77fdffddf77g31/5g21/7f7fff7g",
  "22/dfdf5g190/77g16/eeg40/7g24/7g184/7g22/dg13/6g15/ccdffffdffffff7fffffffffc7g29/77fff",
  "ff5g158/dg17/ddg16/ddg120/77ff7g14/dfdffdffffffff5ff5g11/dfffffd5ffff55g13/7ff77g31/7f",
  "ff7g14/eg29/6ffffdfffdg11/eg10/dffffffcffffceg19/77g62/7f7g15/5g13/d7g17/7ff7fffff7f77",
  "ff7g14/7g20/7ff7ff7fdg18/eeg34/eeg13/eg15/efeg21/eg69/7g14/ddfffffdg28/ddffff55g47/7f5",
  "g33/7g25/7g25/dfdg11/7g11/5g10/7g18/7f5fdf5g52/dcfffffffdg20/d5g11/7g40/effdfff5g177/d",
  "g27/dfdg540/7fff7g11/7f7g33/7g11/7g209/dg35/dffdfffffffffcg41/cg35/dfdg14/dfeg14/7cg28",
  "/7dg19/cfffffeg20/eg62/77fe5g13/7ffedffdfffffffe5f77g14/5fe5fffffdg13/dff75g28/eg36/7g",
  "52/d5fffff7g13/6ff75g28/7g63/7fffff7fdg15/7dd5ffffddg20/7g20/7ff7ff7fffdf5g44/7f7ffddg",
  "10/77g28/7g20/7g175/"]

/-- Packed bitset 8 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask8 : Nat := sunMask% [
  "g15/eg16/ddg52/cfcg33/cfcg50/74eg15/efffff7g54/7g11/cg10/66eg39/77g11/6ff6fffffdf77g29",
  "/dg23/7g32/7g172/7g35/eeg40/7g24/7g184/7g22/dg12/46g15/cefffff5fffff66fffffffffd7g29/7",
  "7fffff5g28/7fff7g17/dg11/7ff7g26/7f7g23/7fffffdg11/77ff5ff5g32/7dg10/7dfdfffdffff7g31/",
  "7fff7f7ffffffff7ff77f7g30/7g31/77ff7g31/5g23/7fffff7ffffffff7ff77g17/dg13/7fff7g14/eg2",
  "9/6ffffffffdffffffffeffeg16/efffffdg21/7g11/efecg14/7g32/7g17/5g14/7g29/7ff7g14/7g20/7",
  "ff7ffffffffdg175/7g15/dffdffdg26/dfffffdf5g45/7ffff7g18/dg14/7g25/7g24/dg10/7ff77g11/5",
  "g10/7g14/7fff7f7fff5g28/7g23/dcg40/66g29/cg10/effffff5g159/eg17/cg11/dfdfeeg11/eg70/ee",
  "g469/77f77g11/7ff7g32/7g11/7g38/7g26/eeg106/effeffffffffeeg23/eg35/efefffffffffeg61/dg",
  "17/dg14/dg16/7g53/ecfcg17/7g14/ecfcffffffff6g38/77fe4g16/efffdffffffff4f7g15/5feffecg1",
  "9/75feffffffff7ffeffeg11/effffff7g94/eg12/dg14/effdg46/7g35/5g23/dg36/dfffff7g11/dg31/",
  "7g12/7g10/7ffffff7g23/dffff7ff7g45/5g65/dg23/dg16/7fffff7g23/7g10/"]

/-- Packed bitset 9 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask9 : Nat := sunMask% [
  "g12/dfecefffffffddddddfe4cf6fffffffffce4feeefeg24/5f5ff75ccfccffffff5f5cffffffff7c4fcc",
  "feffe6dccfcd5fffd5g24/efeeg15/64effffffffef6efffceeff7g29/7g11/c5ffff45feff4e4fff6e7ff",
  "fffcfffff5fffff6eg20/cfedg12/77f67ef7ffffffff6c56fffedd7f7fff5f7dd775fdd5g16/5fffffffc",
  "47fff4efc7f667f7ef67ff6fdffdddffdddfffeff5dfd75g172/7ffffffeg10/77fefffe7fffffffffeeg1",
  "7/7g18/76ff777eff7eg12/7ffff7ffffff7g17/efecfffffffffdfdfdf6fcf7ffffffff7d55g12/effcdf",
  "64fc5fffffff7f7fd56eeff564fc75757dfff4fdf5fffffffe7f77ffefdffffdddffffff757d75g12/cfcd",
  "efffffffffdf7dffcffeffffffefec4fffedfcffffff5fff466ffe66ffffffdfdddd4fef444fff645fdfff",
  "4ffc7f6fef6effffffcfcfcg11/775ffd75g25/ddf5df77ff7g13/dffdfffffffff7ff667ffe6g12/7fff7",
  "7747f44f4dfffffffff75ffddff7f66efcfcf7f5fd5ffef677d5f75g12/dfefefffffffdffdffff6df7fff",
  "fffff7d7ffcedee7f7fffffffffccfdfeg12/6eff66df7d6f667fff67ff7764ffee66fff6ffffff5f7ffff",
  "fffff7f7f7g13/dg12/ddf55ff5g11/7f55fddfdfffffffdfff5f55fff5ffffff5fffd55ddf5555ff5555d",
  "fff77ff77g12/dddffd5fffdfff7fff77fff7g12/efecffffffffddfdddf77dffffffffef6fdffdfdfdfff",
  "fffcffcdff4fefdffffff5ffdddfdffdf447ccd557g10/57dfffeffefdfefed7fffffff6eef7f7g15/dfdg",
  "11/dff5f7fff7ffffffff7ff5ffffff7f7fff5f5fff55fff5ffffff7f7ff7ffffff557ff5g12/5f5ffdg12",
  "/df5ff5ff7ff7ddfffdg14/eeg34/eeeefffffffffeeeg20/efeg16/eg12/eeg14/eeeg19/dffdg15/77df",
  "7g10/55ffddfd7f7fffffffff75ffdfffffff7f5dfdfddf55557f5f75ddffffffffddffdf777ff7dddffdf",
  "ffdfdff7ff755fdg16/ddg10/dd75f7g13/d75ffffff7fffff7fdffff5fdf5ffffffffddfdddffff55ff75",
  "7fddff55fd757fdd7d7fff77g18/75fd75g25/dff5g24/c7fffffffff665cff6cffffff5fffd5ffffff5ff",
  "f445cg17/effefdcfffcffffdfffffefdffff5g156/dffcffffffffdffdfdfffcfeffffffffeffefeecfdf",
  "fffffeffcfeecfffcg14/efffffffffcdfcffeefeffcefdffeffffecceffcfffffdffeeg164/efffeg12/7",
  "fefefeffffffeffeeefeffeeffffff6ffe7g13/7ffff7fffffffeffee6effff6efe77ffffeeffff67g11/7",
  "ffff677fff77g12/dffdffffffffdffd55ff7ff7fffffffffdf5ffffff7f7fff5f7ddf5dfd5g13/7fff77d",
  "dfdfd7f7fff5dff755dfd5d7ffff7dfffdddf7fd7ff7f775d7d75g29/7f6fff6g17/effffff7ffef67ffff",
  "7ffffff7fffff7efff77efefff7g33/7g24/cfeceg25/ef6cccffffff7g14/c4fffffffff7fff6fff7ecff",
  "c4f6ffeg14/efff6edfefccffffffffeeg20/cfceffffffffdfdffffecefeg14/cefcffffffeffeg26/eef",
  "ffcffdffffffeffcfcg10/ecg15/dffffdg12/dfdceg14/7eeg11/d5ffeeeffffffffdfdf5fcffc7g11/df",
  "cccfcfccfccfc4dcffefff7fccfd5ffeff6fcccfcfdfffdffffe6g35/77fe4ff6g10/74fecffcffffffff5",
  "f76g14/5ff5cccf6ccffffccf5fffddff75cc5f6dffff77eeefeedf5fffff7fefffff75g32/ddg11/dfdfd",
  "ddddg27/dddffdfdfcdffcdcdffffcdfcfdcdcdcfffffffcfefeddfddddffeffffdddg14/dffdffffffffd",
  "ffd5fff7g12/dfdffffffff7fffff7f5fddfff5ffffff5f7dd5ddff5dffffff5d7fff77ffff777f7f77ff7",
  "7ddfffdff7fd5ff7f77dffdfdg24/dddg17/7f7ffddfffffffffdf7fff7fff7fffffff7fffffffdf7f55ff",
  "7ff77fffddffff555f7f7fff7fffffff5fdfffffffff575f7g25/dfdfffff7g16/dg10/dfffffd7g10/df5",
  "fffdddfffffffffd55ffff7ffffd5fffff77fffdfffffdf5fffff7fffffffff"]

/-- Packed bitset 10 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask10 : Nat := sunMask% [
  "g12/dfecefffffffddddddfe4cf6fffffffffce4feeefeg24/5f5ff75ccfccffffff5f5cffffffff7c4fcc",
  "feffe6dccfcd5fffd5g24/efeeg15/64effffffffef6efffceeff7g29/7g11/c5ffff45feff4e4fff6e7ff",
  "fffcfffff5fffff6eg20/cfedg12/77f67ef7ffffffff6c56fffedd7f7fff5f7dd775fdd5g16/5fffffffc",
  "47fff4efc7f667f7ef67ff6fdffdddffdddfffeff5dfd75g172/7ffffffeg10/77fefffe7fffffffffeeg1",
  "7/7ffffff7g11/76ff777eff7eg12/7ffff7ffffff7g17/efecfffffffffdfdfdf6fcf7ffffffff7d55g12",
  "/effcdf64fc5fffffff7f7fd56eeff564fc75757dfff4fdf5fffffffe7f77ffefdffffdddffffff757d75g",
  "12/cfcdefffffffffdf7dffcffeffffffefec4fffedfcffffff5fff466ffe66ffffffdfdddd4fef444fff6",
  "45fdfff4ffc7f6fef6effffffcfcfcg11/775ffd75g25/ddf5df77ff7g13/dffdfffffffff7ff667ffe6g1",
  "2/7fff77747f44f4dfffffffff75ffddff7f66efcfcf7f5fd5ffef677d5f75g12/dfefefffffffdffdffff",
  "6df7ffffffff7d7ffcedee7f7fffffffffccfdfeg12/6eff66df7d6f667fff67ff7764ffee66fff6ffffff",
  "5f7fffffffff7f7f7g13/dg12/ddf55ff5g11/7f55fddfdfffffff5fff5f55fff5ffffff5fffd55ddf5555",
  "ff5555dfff77ff77g12/dddffd5fffdfff7fff77fff7g12/efecffffffffddfdddf77dffffffffef6fdffd",
  "fdfdffffffcffcdff4fefdffffff5ffdddfdffdf447ccd557g10/57dfffeffefdfefed7fffffff6eef7f7g",
  "15/dfdg11/dff5f7fff7ffffffff7ff5ffffff7f7fff5f5fff55fff5ffffff7f7ff7ffffff557ff5g12/5f",
  "5ffdg12/df5ff5ff7ff7ddfffdg14/eeg34/eeeefffffffffeeeg20/efeg16/eg12/eeg14/eeeg19/dffdg",
  "15/77df7g10/55ffddfd7f7fffffffff75ffdfffffff7f5dfdfddf55557f5f75ddffffffffddffdf777ff7",
  "dddffdfffdfdff7ff755fdg16/ddg10/dd75f7g13/d75ffffff7fffff7fdffff5fdf5ffffffffddfdddfff",
  "f55ff757fddff55fd757fdd7d7fff77g18/75fd75g25/dff5g24/c7fffff7fff665cff6cffffff5fffd5ff",
  "ffff5fff445cg17/effefdcfffc7fffdfffffef5ffff5g156/dffcffffffffdffdfdfffcfeffffffffeffe",
  "feecfdffffffeffcfeecfffcg14/efffffffffcdfcffeefeffcefdffeffffecceffcfffffdffeeg164/eff",
  "feg12/7fefefeffffffeffeeefeffeeffffff6ffe7g13/7ffff7fffffffeffee6effff6efe77ffffeeffff",
  "67ffffff7ffff7ffff677fff77g12/dffdffffffffdffd55ff7ff7fffffffffdf5ffffff7f7fff5f7ddf5d",
  "fd5g13/7fff77ddfdfd7f7fff5dff755dfd5d7ffff7dfffdddf7fd7ff7f775d7d75g29/7f6fff6g17/efff",
  "fff7ffef67ffff7ffffff7fffff7efff77efefff7g28/7ffff7g24/cfeceg25/ef6cccffffff7g14/c4fff",
  "ffff7f7fff6fff7ecffc4f6ffeg14/6fff6edfefccffffffffeeg20/cfceffffffffdfdffffecefeg14/ce",
  "fcffffffeffeg26/eefffcffdffffffeffcfcg10/ecg15/dffffdg12/dfdceg14/7eeg11/d5ffeeeffffff",
  "ffdfdf5fcffc7g11/dfcccfcfccfccfc4dcffefff7fccfd5ffeff6fcccfcfdfffdffffe6g35/77fe4ff6g1",
  "0/74fecffcffffffff5f76g14/5ff5cccf6ccffffccf5fffddff75cc5f6dffff77eeefeedf5fffff7fefff",
  "ff75g32/ddg11/dfdfdddddg27/dddffdfdfcdffcdcdffffcdfcfdcdcdcfffffffcfefeddfddddffeffffd",
  "ddg14/dffdffffffffdffd5fff7g12/dfdffffffff7fffff7f5fddfff5ffffff5f7dd55dff5dffffff5d7f",
  "ff77ffff777f7f77ff77ddfffdff7fd5ff7f77dffdfdg24/dddg17/7f7ffddfffffffffdf7fff7fff7ffff",
  "fff7fffffffdf7f55ff7ff77fffddffff555f7f7fff7fffffff5fdfffffffff575f7g25/dfdfffff7g16/d",
  "g10/dfffffd7g10/df5fffdddfffffffffd55ffff7ffffd5fffff77fffdfffffdf5fffff7fffffffff"]

/-- Packed bitset 11 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask11 : Nat := sunMask% [
  "g15/ceg11/ddfffeg16/eefeg32/cfcg24/cffffefffcfcffffffdg43/64eg15/eeg59/4g11/cg11/6eg22",
  "/eg16/67g11/6ff6fffffdff7g10/7fff5g38/7g20/dg11/5g172/7g35/eeg37/7fffffeg21/7g184/7dg1",
  "5/cfffffdg12/46ffff7g10/dffffff4fffff66fffffffffdg30/77fffff5g28/5fff7g29/7ff7fffff7g2",
  "0/7f6g18/dff7fefffefcg11/77ff5ff5g32/7g11/7dfffffdffff7g12/dg18/7fff7f7ffffffff7fff7f7",
  "g30/7g31/5fff7g14/dg19/7fff5g16/7fffff77fffffff7fff7g17/dg13/7fff7g28/ddg14/6ffffffffd",
  "g10/dffffffdg16/dg21/7g11/effdg14/7g32/dg17/dg23/dg59/dg11/dg211/7ffdfffffffffdfffffdf",
  "5g50/7g18/dg13/75f7g30/dg17/dg10/7fff7g11/5ffdffdg25/7fff5g28/7g24/cg10/66fffffdg22/66",
  "g29/cg10/effffff5g159/cg13/dfffcg15/eecg13/efffffcg59/dffeg326/7ff7g14/7ffffffff7g13/7",
  "g17/7g18/7g23/7ff7f77ff7ff7g31/7g99/7g26/eeg53/eg10/7g12/eg28/effeffffffffeeg23/eg15/e",
  "feg17/efefffffffffeg31/eg25/eg21/dg15/eeg14/7eeg30/7ffffeg15/ecfcg29/effecfcg10/eg36/7",
  "7fe4g16/efffdffffffff7f77g14/5ffffecg20/5fefffdfffffffeg21/5g32/ddg47/dffffdfffffffeg1",
  "0/dfdffcg11/effdfffdfdg27/dg12/5g27/7fffff7f5g15/7fffffff5g21/7g14/dfffff5g11/dg44/7ff",
  "fffdg11/7g23/dffff7g18/dg29/5g89/dg16/7g40/"]

/-- Packed bitset 12 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask12 : Nat := sunMask% [
  "g15/ceg15/ccg16/eefeg35/cg20/efefffffffffcfcdg32/eeg15/66eg15/cg53/5fffffe6g11/cg11/6e",
  "g23/dg15/7g21/dg13/5fff5g49/dfffdg13/dfdf5g208/eeg40/7ffeg21/7g27/eg47/cfffcg12/7g12/e",
  "fffffffffcfdg10/7g22/d7dg17/dg48/d6ffffeg10/dddfffff4fffff6fffffffffcg18/cg12/7fffff5g",
  "28/7ff77g16/dffdfffffffff7ff7f7fff7g17/7ff7g16/7ffffff7f6fffefcg11/67fd5ff5g14/efeg15/",
  "eg17/effeg13/dg35/7ff7ff6ffeg59/77ff7g16/dffdg11/5g17/d5fffff5fffff7fffffff7ff77g13/df",
  "ffdg13/7fff7g14/eg34/dfffdg13/4fffdg11/dg25/77fffffffeffffffdg14/7g32/7f7g30/7ffff5fff",
  "5ffffffff7ff7g26/7g17/7fffff7ff7fdg18/eeg34/eeg11/eg41/eg69/7g18/dffdg13/5ffdfffffffff",
  "dffdfffff5g32/dffdg11/7f5g18/ddg12/77g37/7fff7ffffffffddfdg11/7g10/75ffff7fffff7g20/5f",
  "df5g28/7g24/cg10/66fdfffdg10/d5g11/7g25/dfffcg10/effffff5g159/dg17/dg19/dfffffffffdfff",
  "dg53/dfffdg335/7ff7g23/7g32/7g16/77g20/7fffff7f7fff7ff7g29/7g101/7g170/ceg15/ecg17/cff",
  "cfffffffffeg41/effffeg10/ecg20/dg16/eg14/7g32/5g17/dg26/effffffff6ffcffdg47/77fe5g16/e",
  "dffdffffffff5f77g14/5ff5fffffdg13/dff75g10/7ffeffefff7fffffffeg89/ddg23/dg17/dg33/dg40",
  "/7fffff7fdg15/7dd5fffffdg20/7g10/dfffdfffff7ff7ff7fffdfdg49/ddg11/7g49/7fffff7g21/5g14",
  "7/"]

/-- Packed bitset 13 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask13 : Nat := sunMask% [
  "g15/cffffffffdfdffffeccg15/eeeg26/5f5fff5g23/7c6g11/cfff5g48/6eeg15/cefff7g29/7g18/7fe",
  "fffe7g11/eg11/6eg23/dg15/7g28/5ffdf777g34/5g23/dg11/dffff7g193/efffeg48/7ffff77fff7g18",
  "/7g168/efcdefffffffffdfffffcg17/effeg10/5f6fff6effffffdfdddf4fffffcfffeeffffff4ffeff6f",
  "eg11/cfeg11/7fdffdg30/dff7g17/dffdfffffffff7ff767fff7g12/7ffff7fcffcg14/dffffff7f67ffe",
  "fdfffffffffef67g20/efefffffffdfffffffeg16/ceffe7g11/cdfffeg22/6fffffff67ffff64ffeg13/5",
  "g43/dfdfffdg16/ddfdfffffffdfff5f55fff7ffffff5fffd7ffffff5dfff7ffffff77fff7g13/ddfff7ff",
  "fffff7ffff7fff7g12/eg11/dfffdg31/dfffdffcg23/c7fdg31/7g13/7g17/dg16/7g22/7f7fff5f5fff7",
  "5fff7ffffff7f7ff7ffffffdg17/5f5g15/df5fffff7ff7ddg215/7ffdfffffffffddg12/dg17/dfffffff",
  "ffdg16/7fdg16/dg11/dg27/7fffff7fdg17/dfffffffff5dff77g11/7ffdf7ffffff7g19/5fff7g28/dg2",
  "4/eg10/665dff7fffffff5fffd7ffffff5fff46g22/effcfffeffffdfffffefdffff7g159/cg17/cg15/ee",
  "g12/cfeedfffeg36/eeffffeffffefdg12/eeg201/effeeffffff7ffe7g13/7g12/effeeffffff6efef7ff",
  "ffeg23/67fffff7g56/7g71/7fffff7f7g38/eg21/efffffffffef67ffff7ffffff7fffff7fffff7efeg37",
  "/7g24/efeg39/7g15/7fffffffff7fff6ffffefffe7g19/effffeffeffeffffffffeeg22/ceffffffffdff",
  "fffffceg16/cg12/eg26/eg17/cfcg27/dg20/ceg14/7feg30/7g44/dfd7fffff6ffdg13/eg39/edg16/ed",
  "g11/7f7g15/5fffdfffffcg11/ddffffdd5f7fffff7ffeefffdf5g174/dg40/7fffff7fdg13/7f7ff7g35/",
  "7fdffffff7fd7ff7ff7dffdg26/dfdg22/ddfffffffffdf7fff7g11/7g11/5dff7g13/555fffffff7g19/d",
  "f5g147/"]

/-- Packed bitset 14 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask14 : Nat := sunMask% [
  "g24/dffffffeg17/eg28/dfffffdg30/effffdeffffdg48/6g17/effff7g29/7g17/7g72/7fff7g17/dfff",
  "fff5ffff777fff5g30/5g23/dffffdffffffdffff5g179/eg66/77fff7g23/7g43/6fff7g24/efffff66ff",
  "7g13/6ffff7fffff7fffffff6fff7fffffffeg23/7g16/efffeg12/dg23/cg10/667fff77g12/effff6fff",
  "f64ffffff6fffffeffffeg22/77ffff75g28/dg36/6ffffe6g19/eff4g18/dffffe6g10/d5ffff77g22/ef",
  "ffffffdg10/7g16/ef7g29/6ffff7ffff6fffffff67fff77g17/5g15/7g29/dg37/57fff5ffffff5fffff7",
  "ffff7ffff55ffffff77fff7g12/dffffdg13/7fff7g12/eg11/dfffddg30/cfffdffefffdg19/effddg24/",
  "dffffd7g88/dg71/dg211/7ffdg37/dfffdff7ffffdg18/7g33/df7g22/7fffff7g10/dg12/dg10/5fffff",
  "f5ffff5fffffd7ffff7g19/7ff75g53/c7fffffffff66deffecffffff5g15/44g19/effefdefffcffffdff",
  "fffefdffff5g168/dffffdfffffeg13/eg10/effffeeffffcg30/eeffffefffffeg16/dg216/7g17/7g23/",
  "7g65/dfffdffffff7g24/5fffff5fff5g13/7ffff7fffffdg11/d5fff5dfffff7dfffffdfffd7ffff77dff",
  "ff5g31/6fff6g17/effffff7ffff77g11/7fffff7ffffffeg39/7g24/eg71/effffeg35/eg42/dffffffeg",
  "28/eg30/efffdg12/eg29/dffffdg16/eg14/7g32/7g19/effffffeg10/efffffffff7ffeffefeeffeg11/",
  "eg38/efff6g13/efffcg10/77g18/dffffeg12/dffff5cffffdffffffeefffedg15/75g172/dg42/7g31/7",
  "ffff7g16/dffffd7g11/dg24/dg41/7g11/7g29/5g29/dg149/"]

/-- Packed bitset 15 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask15 : Nat := sunMask% [
  "g12/cfcccfffffffdffdddfeeeg14/eeeeeefffcfcg18/dfddffcececg20/edfdcfeffefcecccfdfffccg4",
  "3/64eg10/6fffdefeff7ffeg26/7g23/5f4ffffeffffffcg10/67eg20/c76dg15/65df7g11/ecffffd4f5f",
  "ffffffff77fdf5g14/dg15/5fffff5f5ffdg12/cffdfcffffffcefff5g156/77ff7g37/7ffffeffffeefff",
  "ff7g13/effeffffffeffffff77ff77g18/7ffff6f6ff67f7ff7g14/7ee6g14/66eg10/7ff7ffffffeffeff",
  "7fff67eeg16/6eeeffffeef7fffffff7fff7fffffff6ffeffffeefeffeeff67ee7e66eeg13/4fff4g15/eg",
  "11/ecf5cfeffcffffff5ffd46g12/dfddffcfee4fffff64ffffff5ffd7fcfcfdcg21/e77dffef5g28/dfff",
  "cg29/6ffeffffccg19/e6f4g14/effdcffffffffeffeffdfcdffff7g19/576f6fffffffdffdffff6ff7fff",
  "fffff7dffffefef4f7g24/dff7fff6fff6f6fffffff77ff777fffffefffefffffff5f7fffffffffc76f7g1",
  "3/dffddg10/ddfff7dffffffffdf7df5dfffffdffdffffffff5ffdf5ffffff5fffffffff7fffff55ffffff",
  "77ff77g12/dffdfdg13/77ff7g12/4f6cffffffffdffdddff6effffffffef6eg23/edcffffff5ffdff5fff",
  "dfff7fddg11/dff6fdcffffffdfecfc7ffefffffeffef7g32/dg17/dg11/dg11/dg59/dg11/dg160/5g25/",
  "df7fffffffff7g11/77ffdfffffff7f5fffffff5ff77g21/77ffffdfdg10/77fffd7g18/dg14/df7g10/df",
  "fff5ffffff7fffff7fdg17/dfffdffffff7fff5ffffff57ff757fdffd7g18/7ff7ff7ff75g12/57ffcg12/",
  "dg23/c5fffffdfff66deffecffffff5g12/6ff44g19/effefdefffc7fffcff6ffefdfff75g156/dffcffff",
  "ffffdffffdffecg10/effefeeeffdffdffffeffefffffdg36/ceffffeg11/effcfcfefefffefefdg156/5f",
  "ffdg11/dffffff7ffffffdfffffdfffdfdfffff5g33/d7ffffff5ffff7ffffdg11/df5ffff7fffff7g30/d",
  "ffdddfe7ef7g12/ceffeccf7cfc5f7d4e4efcdfffffff5ffdff7fff7ffefcedg11/d5f7f5ceeffefcefdce",
  "df7cf7ff7f77ee7e77g12/7g18/7fff7g24/7ffff77g11/7fffff7ffffff7g23/7g10/7ffff7g24/cfeg27",
  "/df7ffdffffffeffffeffffffeg11/df7fffeg10/cg18/eg11/effffeffffffcfeffdg12/dffeffffffffd",
  "ffffff6fef7g12/cffefe6ffeffffffff7g11/5g12/6fefcfffffff7fff5eg11/eefeg14/c6fef5g12/dff",
  "ceg14/7feg11/dffceeefd5ffdfdffef6e4ffcg14/4ececffeecdcffffff57ff7ddfffdd66ffefcecdcd4f",
  "ffcff6fe6g38/e4ff7ffffffcffff4defffc6ffffcff6f7g15/5fff4fcf7g13/5fff75cecffd7fffffeeff",
  "fe4f5ffffe7fffff5f75g12/7ffd5g15/5cf7g11/7ffffffeg25/7dff7ffffffeeccfffffff7ffff76f4f5",
  "efeffffffefce7f5dd6f6ff77eeeecg13/5f7d5fffffffdffdddg26/7fffff7d5fdfffd7ffffff5f7fff5f",
  "ff5g14/7ffff5f7ffdffffffdffdfdff7fd5g11/dg24/dffffff7g10/df7fffdfdfff7fffffdf5fff7g19/",
  "dffff7g16/5g29/df5g35/4eg14/eecedfffdfff7f6f5f76fedg15/df7g14/7ff7feffffff6g10/7f5fdff",
  "77e7feffedf"]

/-- Packed bitset 16 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask16 : Nat := sunMask% [
  "g12/cfcccfffffffdffdddfeeeg14/eeeeeefffcfcg18/dfddffcececg20/edfdcfeffefcecccfdfffccg4",
  "3/64eg10/6fffdefeff7ffeg22/7fff7g23/5f4ffffeffffffcg10/67eg20/476dg15/65df7g11/ecffffd",
  "4f5fffffffff77fdf5g12/dfdg15/5fffff5f5ffdg12/cffdfcffffffcefff5g156/77ff7g37/7ffffefff",
  "feefffff7g13/effeffffff6ffffff77ff77g18/7ffff6f6ff67f7ff7g14/7ee6g14/66eg10/7ff7ffffff",
  "effeff7fff67eeg16/6eeeffffeef7fffffff7ff77fffffff6ffeffffeefeffeeff67e67e66e67g12/4fff",
  "4g15/eg11/ecf5cfeffcffffff5ffd46g12/dfddff4fee4fffff64ffffff5ffd7fcfcfdcg21/e77dffef5g",
  "28/dfffcg17/dg11/6ffeffffccg19/e6f4g14/effdcffffffffeffeff5fcdffff7g19/576f6fffffffdff",
  "dffff6ff7ffffffff7df7ffefef4f7g24/dff7fff6fff6f6fffffff77ff775fffff6fffefffffff5f7ffff",
  "fffffc76f7g13/dffddg10/ddfff7df7ffffffdf7df5dfffffdffdffffffff5ffdf5ffffff5fffffffff7f",
  "ff7f55ffffff77ff77g12/dffdfdg13/77ff7g12/4f6cffffffffdffdddff6effffffffef6eg23/edcffff",
  "ff5ffdff5fffdfff7fddg11/dff6fdcffffffdfecfc7ffefffffeffef7g32/dg17/dg11/dg11/dg59/dg11",
  "/dg156/57ff5g25/df7fffffffff5g11/77ffdfffffff7f5fffffff5ff77g21/77ffffdfdg10/77fffd7g1",
  "8/dg14/df7g10/dffff5ffffff7fffff5fdf7g15/dfffdffffff7fff5ffffff57ff757fdf7d7g18/7ff7ff",
  "7ff75g12/57ffcfffffffdffffdg23/c5fffff5fff66deffecffffff5g12/6ff44g19/effefdefffc7fffc",
  "ff6ff6fdfff75g156/dffcffffffffdffffdffecg10/effefeeeffdffdffdfeffedffffdg36/ceffffeg11",
  "/effcfcfefefffefefdg156/5fffdg11/dffffff7ffffffdfffffdfffdfdfffff5g33/d7ffffff5ffff7ff",
  "ffdg11/df5ffff7fffff7fffff7g24/dffdddfe7ef7g12/ceffec4f7cfc5f7d464efcdfffffff5ffdff7ff",
  "f7ffefcedg11/d5f7f5ceeffefcefdcedf7cf7ff7f77ee7e77g12/7g18/7fff7g24/7ffff77g11/7fffff7",
  "ffffff7ff7g20/7g10/7ffff7g24/cfeg27/df7ffdffffffeffffeffffffeg11/df7fffeg10/cg18/eg11/",
  "effffeffffffcf6ffdg12/dffeffffffffdffffff6fef7g11/7cffefe6ffeffffffff77g10/5g12/6fefcf",
  "ffffff7fff56g11/eefeg14/c6fef5g12/dfdceg14/7feffffffffdffdffcecefd5fddfd7fef6e4ffcg14/",
  "4ece4ffeecdcffffff57ff7ddfffdd66ffefcecdcd4fffcff6fe6g38/e4ff7ffffffcffff4defffc4ffffc",
  "ff6f7g15/5fff4fcf7g13/5fff75cecffd7fffffeefffe4f5ffffe7fffff5f75g12/7ffd5g15/5cf7fffff",
  "fff7ff7ffffffeg25/7dff7ffffffeeccfffffff7ffff76f4f5ef6ffffffefce7f5dd6f6ff77eeeecg13/5",
  "f7d5fffffffdffdddg26/7fffff7d57d7ffd7ffffff5f7fff5fff5g14/7ffff5f7ffdffffffdffdfdff7fd",
  "5g11/dg24/dffffff7g10/df7fffdfdfff7fffffdf5fff7g19/dffff7g16/5g29/d75g35/4eg14/eecedff",
  "fdfff7f6f5f76fedg15/df7g14/7ff7feffffff6g10/7f5fdff77e7feffe5f"]

/-- Packed bitset 17 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask17 : Nat := sunMask% [
  "g16/dg11/ddg22/eg60/cg16/ccg43/7g17/effff7g53/7g48/7g17/7fff7g17/d6g53/7ffffdg12/effff",
  "cg11/7g198/7ffffeffffeeg29/eg10/7g26/6ff6ff7ff7g157/6fff5g36/cffffff7fff46g22/5fffff66",
  "g10/7feffffcg22/7ffffff5g28/dg65/6g35/cfffff7g42/7g18/7g33/7fffff7g13/7g17/7g12/7ff7g1",
  "7/dg71/7fffff7g11/77g31/7fff7g12/6g15/ddg58/dg359/5g71/5ff7g41/7fffff7g33/df7g22/7ffff",
  "f7g30/7fff7g17/dg19/7ff7ff7fff5g12/7fffdg12/dg23/cg10/66g28/66g30/7fffcfffffeffffff5g4",
  "44/7fffdg109/7g45/dffeg22/effffeg34/eg12/dfffffcffffffeeffeg50/7fff7g120/eg41/eg120/6f",
  "ff7g17/e6g36/7fffeg11/7g12/eeg17/7fff5g53/dg10/7eg22/cffffffeg10/7dfffffdffffffefffeg1",
  "1/6g38/eg17/effffefffffffff7g41/7ffeg11/effff6g15/7g36/7g71/77g15/effffff6f6ff7g23/dg1",
  "1/dg84/dg16/dg44/7g59/7g16/7g84/eg10/7fff5g23/7g17/7feg17/7fffdff7ff7fffffdf"]

/-- Packed bitset 18 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask18 : Nat := sunMask% [
  "g14/ceffffffffdffdddfffeg16/eeg28/dfffffcecg21/dffcffffffdfcfcfdfffccg43/74eg10/6ffffe",
  "feff7g53/5f5g11/cg35/7g16/67ff7g11/efffffd7f7g45/5fffff5f7ffdg12/cffffcffffffdffff7g19",
  "8/7fffffffffeeg29/effffff77g22/7ffff6f6ff6ff7g164/7g28/cg14/7ffd46g15/dffffff5fffff66f",
  "fffff7ffdffeffffeg22/7ffffff5g28/dg33/6ffeg26/7f6g18/dffffffffefffffffcdffff7g20/77f7f",
  "ffffffdffdffff7ff7ffffffff7dffffffff7f7g31/7fff7f7fffffff77fff77g17/5g12/77f7g29/dfff7",
  "fffffffffdf7ff5g30/5fffffffff7fffff7fffffff77fff7g17/dg13/7fff7g14/6cffffffffdffdddg14",
  "/6eg32/5ffdffffffdg21/7fffffffffdfeffc7ffeg10/7g32/dg17/dg83/dg11/dg160/7g25/dg37/5fff",
  "ffff5ff77g41/7fffd7g18/dg14/df7g10/dffff5ffffff7fffff7fdg17/dg10/7fff7ffffff5ffff5ffdf",
  "fd7g18/7ff7ff7ff75g29/dg23/cg10/66g12/5g15/66g24/defffc7fffcffeffefdffff5g159/cg13/dff",
  "fcg15/eeeg10/effeg42/ceg16/effffcfeg214/7g41/7g23/7g41/dffddffeg28/dffdceg27/eeg12/dff",
  "fffcffffffcfffcedg48/7fff7g24/7ffff7g12/7g36/7g10/7ffff7g26/eg27/dffffdg32/7g78/efffff",
  "fffdffffff6fef7g15/efe7g36/7fffefffffff7fff5eg12/eg16/d7fff5g15/eg15/7feg28/ef7g21/cec",
  "ffffefffffffff7ffffdg11/cecfcfcfffcff6ff6g38/e4ff7g13/efffdffffffff6f7g15/7fffffcg15/5",
  "ffff5cecffd7ffffffeffff4ffffffe7fffffff75g32/dg61/eg15/cg11/efeeffffdeg27/dg11/ddg35/5",
  "g23/5g19/7ffffdg11/dffffd5g11/dg24/dffffff7g12/7fffffdfffffffffdf7g23/dffff7g16/5g29/d",
  "f5g35/6eg15/efeffffffff7g25/dg16/7ffffeffffff7g10/7ffffff77fffffffff"]

/-- Packed bitset 19 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask19 : Nat := sunMask% [
  "g24/dffffffeg17/eg28/dfffffdeg29/efffffeffffdg48/6g16/deffff7g29/7g30/eg40/e7g17/6fff7",
  "g12/cffffd6g11/77fff5g30/dfffff5ffffdg12/dffffdffffffdefff5g198/7ffffeffffeg30/eg35/7f",
  "6ff67g19/7ff6g14/6g22/efffff7fff67eeg16/6efffffffff7g19/effefffffeg13/e6ffeg13/efff6g3",
  "1/effffcffffff7fff66g18/efff6fffff64g12/effffeg22/77fffff5g28/dg41/cg20/eff4g35/dfffff",
  "7g19/77ff6g18/7g16/ef6g29/7fff6fffff6g13/7fffffefffefffffff5g11/efff7g29/dg19/dg17/5ff",
  "ff5ffffff5fffffffff7fffff57g24/dffffdg17/7g12/6g11/dfffddg40/ddffffff5fffffffffdfffffd",
  "dg11/dg12/dffffd7g359/7g11/77ffdfffffff7fffffffff5ff7g22/77ffffdg12/7fffff7g33/df7g22/",
  "7fffff7g23/dffffff7fff5ffffffdffffd7ffffd7g18/7ff7g60/c7fffffdfff66deffecffffff5g15/44",
  "g19/effefdefffcffffdffeffefdffff5g444/7g47/7g107/dfffdffeg22/effffedfff4e4effdg13/7fff",
  "7ffeffedg11/dffff5deeffefceffeedfffffffff7ffeg16/7g18/7fff7g30/7g11/7fffff7ffffff7g23/",
  "7g15/7g24/eg41/effffeg24/eg53/cffffdg24/dffffff6fff7g12/cfffff7g11/7g11/7g12/6g15/dg30",
  "/c6fff5g16/eg47/6g19/efffeg29/efefffeg11/6g38/eg16/deffff7fffffffff7g19/4fff7g13/dg11/",
  "7fffffeeffffdffffffeffffffff7g157/7g15/ddg36/dffff7ffffffdfffff5fff5g31/dffffdffffd7g1",
  "1/dg24/dg29/7g11/7g24/7g16/5g29/dg53/eeffdg11/5ff6ffdg17/7g19/effffff6g14/dff7ff7fffff",
  "ff"]

/-- Packed bitset 20 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask20 : Nat := sunMask% [
  "g31/eg17/eg71/eg53/7g17/eg107/7g17/6fff7g17/dg77/dg11/7g157/7ff7g42/effffeffffff7g13/e",
  "ffeffffffeg37/6ff6ff7ff7g14/7g17/6g32/67feg17/eg44/eff6ffe7g22/7g36/eg10/66g22/6fffff6",
  "6g17/eg22/77fffff7g28/dg41/dg20/eff4g35/cfffff7g42/7g52/7fffff7g47/7g17/dg11/dg42/5g22",
  "/5g48/7g28/ddg40/ddg16/dfffffddg403/7ffdg17/5ff7g41/7g39/df7g59/7fff5g17/dg19/7ff7g23/",
  "dg12/dg23/cg10/66feffecg19/6ff44g25/effffffffcff6ffefffff77g467/7g59/7g76/dffeg21/dfff",
  "ffeffff4efeffdg17/7g18/dfffffdfffffffeffeg50/7fff7g55/7g39/7g187/6fff7g55/6g47/7fff7g6",
  "4/6g23/effffffcg11/dfffffdg10/eg11/6g38/eg17/eg14/7g23/7g32/eg11/effffffff7g161/dg11/d",
  "dg40/dg17/dg24/dg16/dg206/eg14/5ff6ffdg17/7g41/dff7ff7fffffff"]

/-- Packed bitset 21 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask21 : Nat := sunMask% [
  "780c52f51ff1d8fc88ffffffda9f89d00c0f5ff40079f408f004f050f41ff4160f504f04520f40f844845f",
  "ff00511711500400500530722723ffffffdf0f00504f80df0409ffffff480650ff06f0eaaebfffffff531f",
  "11e2663fffffffe9f610f00f1050f611fffffff20f34fffffff08f944ff7106f2632410710440e3f623633",
  "ff373f640710f00f904f46314226f05d5ff1f555f9d9ddd9ffffff73ff53f7777f5ff551797d51f95f5551",
  "75f9555551515f55fffffff955dd5ffd55ffffffddfdddffffff7b7f73ff7773f55551597fd55f5f5155f5",
  "f5fd5f51fddff9fbffbffffffff35f11f95f1fffff11f9ff51f15f11f77f73f5ff19f15ff5f35f11f15f95",
  "ffff33f15f11f9ffb9fffffff37f33ffff33f7df11f15f91ff5f11f15ff96af672ff26f2fbfeaaffffffea",
  "afaaef2f6f6ff7227b3733fe26f66aa6327e3622ffafee6a2f22fa26f66ff7266a262a6a67226f3632ea26",
  "2bff37f36e26266a2fa2ffffff6a26f248045ff404ffeaaebfffffffcfff1fc0247f6ff41f68243ff0241f",
  "f464dfddfc9f604f1f465f5ff266bf4ffd1f40241f51151f4805bfefaebfff373f4f841fc89f9fffffff44",
  "44ff5d75d5f4e4ffccecccffffff466fc4f464cf4ff4cc6f64cff464c4ff64d4547fc4446fc4466fc4f464",
  "c44ff5c4447fc44464c444ecf4g12/4464c4ffffff5f75d5ffffff4e6f55f4fff5fcefcdffffff57ff55c4",
  "7f4f5ffff5fffffff46f45f4ef55f47f45666fe7fffffff56fc55fff57447fc555ff55446f75666ff7ff7f",
  "77446f4fffffff4f6f45446ff5fc0c7ff40cf6c88dacffffffca8faccf0c2fffffff6a2e2ef00c345f2c34",
  "541e24515f35c20f24f4fca44ffd24f40c24622e2e420c36622e27ff7ff7440c24411ff4ffffff411ff44c",
  "f65cf676f7cceeccfffffff64f45c4464fffffffeceedcf44644f46655545644444ffc464fc4f44fc4cff7",
  "54464644ffffff667676666667ff777745464c44fff44f474744c6f4480f50f48ff8e8af88g12/c20f0f4f",
  "ff80682f14f00f10dcaf9a5f1f80440ff4f64f44f00ff44fff00444f44500f40ffffff733f3bff3f33555f",
  "f5480f805f1f11400ff0480450ffffffc88c88ffffff6f8f80e00c0f4ff5f46b2662f00401622632541f00",
  "c45fc4531f11f00684cff5814014004044004c0430622623ff773fffffff511f934f04414024f3ccccfcfc",
  "ccfcdcccfcffffffcecffcedcfffcffcfcfffffffcecfedcfcfcdfdcfdcccfffcecffefcccfcfffdfcfcef",
  "fcffffffccccfceeeeffffffffddddfdcceffcdfddfdeeeefe48f650f6f6f2c9ff9affffffdbff99c6fc3f",
  "4ff4196ff410f0f43064f454ffffff41ff9442fff0f5f4d5cff51044fc1062f632c0f4b06ff637ffffbb46",
  "f41048fff04ff45340f4ff591555f515f1d99d9bfffffff31f11ff373ffff511f9351fffffff513d515d15",
  "197f3f37531f11f115fd5ff5115115317f373359153173b733fff733571515ffffff5f15f1f115f148f4dd",
  "fff5f7g12/6aff8fd9f59ffff4856afc95f8f485ffffff5cf48548ff856afff7f8fff5fff59549f48559f5",
  "954ff4b5fffffffff7b7ddfd9d48ff85cff48548fcf5g144/481454f626f6c88c8cg12/c8140fffffff793",
  "515f00f04412514dcfc8c401ff642ff04f824856ff72f62262644f444e226366226a7ffffff4c0404400f8",
  "44f86f562fff65915f3ff37f3fbbffbffffff5b1ff1ff15ff5ff7f17935f5ffffff5f37f9g12/5b9ff1f95",
  "5f55ff5f1d99df95915f15915f17b37f3ff37f35d15f15d5ff55f15f1d915f16d455cfc4ff0d99ffbfffff",
  "f6a6f66f8044f4ffc586a64c0ff366a5bb5555f1445f88f444f0ff0f816c6cffdc8c8cdccfaa662480470e",
  "aafebff3f734c0440c80fc04f05414804f0fa2672ff37f3fbaebaffffffff2f32fe363fffff32fe667efff",
  "ffffe6676fe36f2fa2ff7fb2f32fffffffff732ffa636fa2e3ffa2632ffffffff3733ff3732fa2fb2ff263",
  "7fa26f25d35f1f434f2g12/423f10ea362f6ff62f693400f13400ccbc9876b622513ff5573f31f834867ff",
  "72f4c7444547c44c134b06236f3ff373f443405443f90ffffff4234f04f045fff04f0cf8e88ffffff4f0ff",
  "0cf040fcff4006f2e80ffffff6f26325f1400ff0f864f8fffff66e64ff500cf450f4f0f00ff1531fffffff",
  "fb7334f05004fffcf4f04016f26f2c8ecd8feccf8cacc88ffffffcacff8c8cc8fcffc89e8fdf8f8cd88d8e",
  "c98dfdc89d8df8ccacf88faefaecfff8fcfec88d9ddd9c8ccbfeaeeabffffffcecc88ccffcddfcc89d8fcf",
  "95c445cfc04f9c89c88ffffff42cf10c0062fffffff68fc01ffffff402418571f154f0f0466af22f00484c",
  "ffdaa444444f444446f26b3722723ff373344074c400f904ff421f004f04c04f0f40ff0g12/470f00c4040",
  "fffffffff3511f4141067f633541400440ff4464f00f446c44fff10440480cf0400440431ffffffff37336",
  "62622444f80cf8c89fffffff8ff51f4fff5g12/46fff1d1ff1f4fff0168ff01g12/74ff0162fff74fff21f",
  "0ff854fff0350ff0150ff1150ff316ffff3fffff345fff140ff814fff05ffffff5804d0f404f0d88c88fff",
  "fff566fcfd104cf5ff590f9bd99f805827326f6f41f80d98f8c560f89f00484dffd80500480500486fffff",
  "f7f26f3ff3fb3551480544fc45f0481501cf0ffaffaf5ffffdb8f88ffffff535f15ffffff5fff41792f00f",
  "15f11f96f10551f00510fc4dbff8ff52f845fff12518f0fd10f00ddcffc732fa3ff3f37550f00510f805f0",
  "f03510ff0f8f4f0ff1dffcbfcfaffffff464ff4c004ff4ff4f068fff0f024f04125f075f6f0400fff464ff",
  "1f004f4cffdf8cffcf044f4f0c004f06226f3ff37f34404ff400ff07f26f3c88cf8"]

/-- Packed bitset 22 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask22 : Nat := sunMask% [
  "580450f515f1d8fc88ffffffda8f88d0040f5ff40078f400f004f050f41f54140f500f04520f00f004845f",
  "f500511511500400500430722623ffffff5f0f00500f805f0401ffffff480650ff06f0eaaebfffffff531f",
  "11e2263fffffff68f610f0061040f610fffffff00f14fffffff006944ff7106f263240061040063f622633",
  "ff373f440610f00f904f06114006f0595551f555f1d9ddd9ffffff535f51f3777f5ff551797551f1555151",
  "7551555551515f55fffffff155d55ff551ffffffddddddffffff737773ff7773555551515fd15f55515555",
  "f5f95f51fddff9fbffbbfffffff35f11f15f1fffff11f97f11f15f11f37f33f55f11f15ff5f35f11f15f95",
  "ffff11f15f11f9df99fffffff37f33ff7f33f55f11f15f91ff5f11f15ff16af672fe26f2eaaeaaffffffea",
  "afaaea262f6ff6227b3733fa26f26a26327e3622eaafae6a2f22fa26a66ff7226a26226a26226a26326a26",
  "23ff37336e26226a2fa2ffffff6a26f248045ff404ffeaaebfffffff4fff1fc0041f4ff41f68241ff0041f",
  "f4645fdc9c9f400f1f464f5ff226bf4ff51f40041f51151f40043feaaebfff373f4f041fc88f9fffffff44",
  "44ff5d75d5f464ffccecccffffff466fc4c464cf4ff4c46c64cff464c4ff64d4547fc4446fc4466fc4f464",
  "c44ff5c4446fc44464c44464f4g12/4464c4ffffff5f75d5ffffff4c6f55f46ff5ccefcdffffff577f55c4",
  "6f4f4ffff5fffffff46f45f46f55547f45666f67fffffff46fc55fff55446f45557f55446f75666f67ff7f",
  "77446f4fffffff4f6f45446ff5f80c7ff40cf4c88cacffffffca8faccf0c2fffffff6a2e26f00c244f2c34",
  "541c24511f35420f24f0fca44ffd24f00c24622e26400c34622e27ff7f77440c24400fa4ffffff400cf44c",
  "f654f666f6ccceccfffffff64f44c4464fffffffeceeccf44644f46654545644444ff4464f44f446c44ff7",
  "44444644ffffff666676666667ff777744464444ffc44f46454446f4480f50f40ff0c88f88g12/c00f0f4f",
  "ff00682f00f00f00c8af985f1f00400ff4f64f44f00ff44fff00444f44400f00ffffff733f33ff3f33555f",
  "55400f805f1f11400ff0480450ffffffc88c88ffffff4f0f00c0040f4ff4f06a2622f00400622632541f00",
  "444f44531f11f004844ff500400400400400400430622623ff3733ffffff511f914f04014004f0ccccfcfc",
  "ccfcccccfcffffffcecffcccccffcffcfcfffffffcccfcccecfcdcdcfccccfffcecffcfcccfccffdfccccc",
  "fcffffffccccfceeeeffffffffddddfdcccffcdfddfdeeeefe48f450f6f6f2c8fc98ffffffdbff99c0f41f",
  "4ff4106ff410f0f41044f454ffffff40ff1442fff0f4f4d44ff51040f41062f63240f4306ff633ffffbb44",
  "f41040fff04ff41140f4ff591551f515f1d99d99ffffff531f11f3373f5ff51179351fffffff5135115515",
  "11733f37531f11f115955ff511511511733733511531733733ff3733551511ffffff5f15f15115f148f4d5",
  "fdf5f5g12/4aff8fd9f59ffff48568f485f8f485ffffff5cf48548ff856affa7f8fff5fff58548f48559f5",
  "954ff4b5fffffffff7b7ddfd9d48ff854ff48548f4f5g144/480454f626f6c88c8cg12/c0040fffffff793",
  "515f00f04402414dc9c8c400ff442ff04f004846ff72662262644f444622636622627ffffff440404400f8",
  "44f04f562f6f65915f1ff37f3fbbffbffffff5b1ff1d915ff5ff5f17935f1ffffff5935f1g12/5b1ff1f91",
  "5f55ff5f1d99df95915f15915f17b37f3ff37f35d15f15d5ff55f15f15915f14c4454fc0ff0d99dd9fffff",
  "f6a2f62c8044f4ff440682440fa26625935515c1440f80f444a0ff0f804c4cffdc8c88cc86a2662480470e",
  "aaeebff37734c0440480fc04f04414804f0fa2672ff37f3faaebafffffffa2f32fa263ffff632fe6676fff",
  "ffffe6676fe3632fa2f36fa2f32fffffffff732fa2632fa263ffa2632ffffffff3733fe2632fa2fb2ff263",
  "3fa26f2593551f434f0g12/423f00e2362f6ff62f683400f03400c8bc98763622513ff5533f11f034846ff",
  "72f4474444474444034306236f3ff373f443400403f80ffffff4034f04f045fff04f0cf8c88ffffff4f0ff",
  "0cf040f4ff4006f2400ffffff6f26325f1400ff0f044f0fffff66e64ff5004f040f4f0f005f1531fffffff",
  "f37334f04004fff8f4f04016f26f2c8ccd8fcccf8c8cc88ffffffcacff8c8cc8fcffc88e8ecf8f8cc88c8e",
  "c98dcdc88c8cf8ccacf88faeeaecffd8fcfcc88d9dd99c8ccbfeaeeabffffffcccc88cccfcccfcc89c8ccf",
  "84c4454f404f0c88c88ffffff420f00c0040fffffff68f400ffffff4024105515114f0f04622f22f00484c",
  "ffd88444444f444446f2632622623ff3733440400400f804ff401f004f04c0450f40ff0g12/460f00c4040",
  "fffffff7d3511f4040066f632541400440ff4460f00f444c44ff5004404004f0400440430ffffffff37336",
  "62622440f80cf8c89fffffff8ff51f4fff1g12/42fff1d1ff1f4fff0168ff01g12/54ff0162fff74fff01f",
  "0ff854fff0140ff0140ff0140ff316ffff3ffff3344fff140ff814fff01ffffff5804d0f404f0d88c88fff",
  "fff564fcfd0048f5ff480f9bd99f004807226b2541f80d88f8c520f80f004845ff580500480500480fffff",
  "f7f26a3ff37b3540480544fc45f04815004f0fbaffaf5ffffd98f88ffffff531f11ffffff5fff00792f00f",
  "11f11512f10551f00510f04dbff8ff10f845fff00510f0f510f00ddcffc732f23ff3f33550f00510f805f0",
  "f01510ff0f8f4f0f515ffc8fcf8ffffff464ff4c004ff4ff4f068fff0f004f04024f054f4f0400fff420ff",
  "0f004f4cffdf84ff4f040f4f04004f06226f3ff37f34404ff400ff06f26f3c88cf8"]

/-- Packed bitset 23 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask23 : Nat := sunMask% [
  "780452f51ff1d8fc88ffffffda9f89d0040f5ff40079f400f004f050f41ff4160f504f04520f40f044845f",
  "ff00511711500400500530722723ffffff5f0f00504f805f0401ffffff480650ff06f0eaaebfffffff531f",
  "11e2663fffffff69f610f00f1050f611fffffff20f34fffffff00f944ff7106f263241071044063f623633",
  "ff373f640710f00f904f46314226f0595ff1f555f1d9ddd9ffffff73ff53f7777f5ff551797551f15f5551",
  "75f1555551515f55fffffff155d55ff555ffffffddfdddffffff737f73ff7773f55551517fd55f5f5155f5",
  "f5f95f51fddff9fbffbffffffff35f11f15f1fffff11f9ff51f15f11f77f73f5ff11f15ff5f35f11f15f95",
  "ffff33f15f11f9ffb9fffffff37f33ffff33f75f11f15f91ff5f11f15ff16af672ff26f2fbfeaaffffffea",
  "afaaef2f6f6ff7227b3733fe26f66a26327e3622ffafee6a2f22fa26f66ff7266a26226a67226f36326a26",
  "23ff37f36e26266a2fa2ffffff6a26f248045ff404ffeaaebfffffff4fff1fc0247f6ff41f68243ff0241f",
  "f4645fddfc9f604f1f465f5ff266bf4ff51f40241f51151f40053fefaebfff373f4f041fc89f9fffffff44",
  "44ff5d75d5f464ffccecccffffff466fc4f464cf4ff4c46f64cff464c4ff64d4547fc4446fc4466fc4f464",
  "c44ff5c4447fc44464c44464f4g12/4464c4ffffff5f75d5ffffff4e6f55f4fff5fcefcdffffff57ff55c4",
  "7f4f5ffff5fffffff46f45f46f55f47f45666f67fffffff56fc55fff57447f45557f55446f75666ff7ff7f",
  "77446f4fffffff4f6f45446ff5f80c7ff40cf6c88dacffffffca8faccf0c2fffffff6a2e26f00c345f2c34",
  "541e24515f35420f24f4fca44ffd24f40c24622e26420c36622e27ff7ff7440c24411ff4ffffff411ff44c",
  "f654f676f7cceeccfffffff64f45c4464fffffffeceedcf44644f46655545644444ff4464f44f44fc44ff7",
  "54464644ffffff667676666667ff777745464444fff44f47474446f4480f50f40ff0e8af88g12/c20f0f4f",
  "ff00682f14f00f10dcaf9a5f1f00440ff4f64f44f00ff44fff00444f44500f40ffffff733f33ff3f33555f",
  "f5400f805f1f11400ff0480450ffffffc88c88ffffff6f0f00e0040f4ff5f46b2662f00401622632541f00",
  "445f44531f11f006844ff501401400404400440430622623ff7737ffffff511f934f04414024f3ccccfcfc",
  "ccfcdcccfcffffffcecffcedcfffcffcfcfffffffcecfedcfcfcdfdcfdcccfffcecffefcccfcfffdfcfcef",
  "fcffffffccccfceeeeffffffffddddfdcceffcdfddfdeeeefe48f650f6f6f2c9ff9affffffdbff99c6f43f",
  "4ff4116ff410f0f43064f454ffffff41ff1442fff0f5f4d54ff51044f41062f63240f4306ff637ffffbb46",
  "f41040fff04ff45340f4ff591555f515f1d99d9bfffffff31f11ff373ffff511f9351fffffff5135515515",
  "117f3f37531f11f115f55ff5115115317f3733511531733733fff733571515ffffff5f15f1f115f148f4d5",
  "fff5f7g12/6aff8fd9f59ffff4856af495f8f485ffffff5cf48548ff856afff7f8fff5fff59549f48559f5",
  "954ff4b5fffffffff7b7ddfd9d48ff854ff48548f4f5g144/481454f626f6c88c8cg12/c0140fffffff793",
  "515f00f04412514dcfc8c401ff642ff04f024856ff72762262644f444622636622627ffffff440404400f8",
  "44f06f562fff65915f3ff37f3fbbffbffffff5b1ff1ff15ff5ff7f17935f5ffffff5f37f1g12/5b1ff1f95",
  "5f55ff5f1d99df95915f15915f17b37f3ff37f35d15f15d5ff55f15f15915f16d4554fc4ff0d99ffbfffff",
  "f6a6f66f8044f4ff4506a6440ff36625b35555f1445f80f444f0ff0f816c6cffdc8c8cdccfa2662480470e",
  "aafebff37734c0440480fc04f05414804f0fa2672ff37f3fbaebaffffffff2f32fe363fffff32fe6676fff",
  "ffffe6676fe36f2fa2ff7fb2f32fffffffff732ff2636fa263ffa2632ffffffff3733ff3732fa2fb2ff263",
  "7fa26f25d35f1f434f2g12/423f10e2362f6ff62f693400f13400ccbc98763622513ff5573f31f034867ff",
  "72f4474445474444134306236f3ff373f443405443f90ffffff4234f04f045fff04f0cf8e88ffffff4f0ff",
  "0cf040f4ff4006f2600ffffff6f26325f1400ff0f064f0fffff66e64ff5004f450f4f0f00ff1531fffffff",
  "f37334f05004fffcf4f04016f26f2c8ecd8feccf8cacc88ffffffcacff8c8cc8fcffc89e8fdf8f8cd88d8e",
  "c98dfdc89d8df8ccacf88faefaecfff8fcfec88d9ddd9c8ccbfeaeeabffffffcecc88ccffcddfcc89d8fcf",
  "95c4454f404f1c89c88ffffff424f10c0062fffffff68f401ffffff402410571f154f0f04662f22f00484c",
  "ffdaa444444f444446f2633722723ff3733440744400f904ff421f004f04c04f0f40ff0g12/470f00c4040",
  "fffffff7f3511f4141067f633541400440ff4464f00f446c44fff104404004f0400440431ffffffff37336",
  "62622444f80cf8c89fffffff8ff51f4fff5g12/46fff1d1ff1f4fff0168ff01g12/74ff0162fff74fff21f",
  "0ff854fff0350ff0150ff1150ff316ffff3fffff345fff140ff814fff05ffffff5804d0f404f0d88c88fff",
  "fff566fcfd104cf5ff590f9bd99f005827326f6f41f80d98f8c560f81f004845ff580500480500486fffff",
  "f7f26f3ff3fb3551480544fc45f04815014f0ffaffaf5ffffdb8f88ffffff535f15ffffff5fff41792f00f",
  "15f11f16f10551f00510f44dbff8ff52f845fff12510f0f510f00ddcffc732f23ff3f37550f00510f805f0",
  "f03510ff0f8f4f0ff15ffcbfcfaffffff464ff4c004ff4ff4f068fff0f024f04125f075f6f0400fff464ff",
  "1f004f4cffdf84ff4f044f4f04004f06226f3ff37f34404ff400ff07f26f3c88cf8"]

/-- Packed bitset 24 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask24 : Nat := sunMask% [
  "g149/cfffffffffeg10/7ffffeeeg21/7g11/64ffcffffffffeffeg13/76ffff54ffffe7fffff7g10/7fff",
  "fff6eg10/5ff5fffffdg16/77g13/d7df7fffffff7fffffdfdddf55fd5ffffffffdffdfffd55g20/7f7fff",
  "7g19/55fdfdffff5ff7ffdg17/7f77fddg22/7fffff5ff7ff5fff7ff5f7ff77fffffff77ffff77g14/7f77",
  "ffff7ffffffff7ffffff7f77f5ffffffff76g19/efffeffffeg11/7g14/efefeg10/6ffefeg15/eff76fff",
  "f7ffeffeg18/7g56/6g23/4fffff5fffff6g17/7fffff4g48/dfffffefcfffffffeffeefcfccg26/cfff4f",
  "effeffffffffefcecfffdccfffff7fffffffffcg29/df5g152/efffffeffeffffeeffffffffefeeffdg11/",
  "efeeg19/ddfffffcfecg10/ecfffffffeeffeffcffffeffeg26/dg12/7ff7fffffdffffffff7f77fdg11/d",
  "g11/77ffff57f55ffffffff7fddf77ff5ffff55ff7g10/77f77f77f77g25/7ffffffefdcffeffffffffcg1",
  "6/dffffffffc6f56g14/7ff4f5ffffff6f4df7fff4ffff44f77f77f66f76fffffff77g20/7ffffddg10/d5",
  "g11/dg11/7fffddfffffffff7f77g13/5ff7dffffddffffdff77ff7fffff7f77f77f77f77ff7f75ff7f77g",
  "13/7fff7ff7d55f5fdg10/ccfefffefcfffffffeeffefdcg29/ddfffdg11/efcfefffffeg13/cccfdffeg2",
  "4/dfdg10/5dfffff7g34/5ffffffff7g11/5ffd5fffffdf7fff5ffff55g46/5ffdffffffff77fffdf5g43/",
  "7g14/77fffffffffdfdfffdffffff77ffff77fffd75g10/7g18/5f5fdffffffddfffff7g16/effdffdg26/",
  "dfedffdfffdg33/ef5g27/ed5fdg150/7ff5ff7ff7g19/dfdfffffffffd7dg10/7ffffdfdfdfd7ffffffff",
  "dff7g23/7ff7ff7g20/7fffff5g154/5cfffffdg13/eff7eg13/efecg16/e5dfdfffefffffffefeeefffdc",
  "cfffffffefe7efcfefdg10/7g16/d5dffffffff7ff7fffff7g14/7ff7g26/7ffffffff7ff7fffff7f7g11/",
  "77ffffffff7f7fffff7g11/7g15/7f7fffffffff7ffffffeg15/e7f7ffffeeffffffffd7e4g21/7fffff7f",
  "7ffe7eefffff6fff7f7ff67e7fff7g22/7g162/effcffccfcg13/eeffeg13/cfdfeg14/dcdffcffecffcfc",
  "cfeeg22/dccffffefeg22/ccdfffdffff4f7fff5fffffffeffffffffeef7ffdcfeffffffffdg11/7fffff7",
  "7fffffcfdfffef6ff6ffefffffeffffffff66f7fff6ffff66f7g33/5ff5ff5ff5g16/77fddfdfffffffff7",
  "d57fffffff7fffff7ff77fffff7ff7fddf75ff5ffffddg10/77f5dff5g28/ddg10/d5fffff5g13/efff7g1",
  "3/cff47g28/7ff6ffe5fffff7fffffff6ff77f4ff75g28/5fffffffff7ff7ff6cf5fffffdffffffff6ffff",
  "fecdg26/57fd5ffffffffefffff6cf7fffdddf77ff7fe6ef7ffffffff6ff7ff7g10/7fff7ff7ed5f7g30/7",
  "f7g27/7ffff77f7ffddg11/7fffffff7ff7ff7g23/7ffffffff7g160/"]

/-- Packed bitset 25 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask25 : Nat := sunMask% [
  "g176/eg22/7g27/eg19/ddffffeg24/6g53/7ff7fffffff7g32/d5g20/7fffff7g20/7fdg36/dg106/dg38",
  "/eg11/7g18/eg10/7g54/7g86/5fffff7g23/dg56/cg15/ccg30/6g15/cecfffddg16/dg31/7g166/eeg14",
  "/dg41/cg13/ecg14/dffffeffeg26/dg32/7g32/7ff5fffffffff7fdfff7ff5ffff55g19/77f77g25/7g21",
  "/dg26/7f7g15/7g11/7f5ffffffdffffddg19/77g50/dg16/dfffffffff7f7g14/5g14/dfff7ff7fffff7f",
  "77f77g11/dff7f7g21/7f77g23/cg44/ddg17/cfefffffeg13/dddfdg82/dg41/55g49/dg59/7g27/dfffd",
  "ffffff77g22/7g18/7f5fdg63/dfeg71/ef7fdg191/dfdg15/dfdg252/7g17/dg17/5g38/dg14/7g17/7g6",
  "3/7g19/7g11/77g44/7f7g35/7g15/7f5g29/7fff7fffffff7fff7f7g255/dcdg39/ddg35/dg34/dg28/77",
  "g46/eg62/7fffdg13/7g17/77g14/5ffdfffffdg13/dfffdg79/dffcg35/e5fffff7g17/dg28/7g24/dg44",
  "/7fd7ffffffffefffff7cf7fffdddf77g17/6ff7g20/7ef7f7g60/7ffff7ff7g26/7ff7g193/"]

/-- Packed bitset 26 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask26 : Nat := sunMask% [
  "g170/7g41/7ffeg11/eg14/eg17/7g17/6g11/5g41/7ff7fffffff7fffffffdfff77g11/dffffffdd7g20/",
  "7fffff7g19/d7ffffffff5fffffdg22/ddg22/7g24/7ffffffff7fffff7g14/7ff7g13/7g11/5g29/efffe",
  "ffffeg28/efeg13/eg17/efff6g29/7g86/dg29/dg48/dfffffefeg13/dfccg35/eg16/ddg16/dg29/dg16",
  "3/effffeeg10/eeg14/efeeg26/cg13/eefffffffeeffeffdfffffffeg26/dg12/7ff7g14/7g28/77fffff",
  "7ff7ffffffff7ffff7ffffffffd7g19/77ff7g25/7ffffffffdg57/7ff7ffffffff7ffffffff7g17/7ffff",
  "ffff7g20/7ffffdg41/dfffffffff7g31/dfff7ff7fffff7fffffff7fff7g11/7g13/7ffffff7dd7g14/cf",
  "fefffffefffffffefffefdcg29/dg18/efefffffeg13/ddfffffeg186/dg71/dfffffdfffffff7g41/7f5f",
  "dffffffdffffff7g16/effdffdg104/dg211/dg228/dg82/ddg14/dg31/ddfffffffff7ffffffff7g14/7g",
  "29/7g77/7g35/7g17/7g23/7fffff7fffff7g16/7g29/7g162/efffffccg15/eg17/efffeg14/dffffeffe",
  "fffeffffeg24/ddffffeg25/cffffdffff7fffff7g16/efffffdg23/7ffffff7g34/6g54/7g22/ddfdg39/",
  "7fdff75fffffffdg14/ddg31/dg11/dg20/eg20/eg32/6ffe7fffff7fffffffeg48/7fffff7ff7g21/ddg4",
  "5/7df7fffddg24/7g13/7ffffff7fd7f7g30/7g100/7g160/"]

/-- Packed bitset 27 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask27 : Nat := sunMask% [
  "g149/efffffffffeg10/7ffffeeeg33/66ffeg31/76ffffeg24/6eg10/5g41/7g18/dfff55fdg17/dg21/7",
  "fffff7g19/dg176/efffeg33/efeg10/eg54/7g56/eg23/efffffdg29/cg48/dfffffefeg13/cfcg31/7fe",
  "ffeg17/cg16/cg29/dg154/efffffeffeffffeeffffffffefeeg14/efeeg19/ddfffffdfeeg10/eeg14/df",
  "fffeffeg26/dg12/7ff7g14/7ff7g32/7ff7ffffffff7ffff77fffffffd7g13/77ff7f77ff7g25/7ffffff",
  "efdg38/eeg17/7ffffdffffff7fcg11/eg21/7g25/dg11/d7g38/7g31/dfff7ff7fffff7g14/7ff7fffff7",
  "g20/7dd7g14/ccfefffefefffffffeeffefdg30/ddfffdg36/ccffffeg24/dg19/7g55/5ffdffffffff7ff",
  "f7ffffdg47/dg12/7g75/dg13/7g41/7f5fdffffffdffffff7g16/effdg35/dg39/7g28/dffdg215/dg225",
  "/eg19/efffeg13/efeeg16/eg24/dg14/cfeg30/dfffffffff7ff7fffff7g14/7ff7g35/7ffffffff7g59/",
  "7g34/e7ffffffeg34/7fffff7fffff7g23/7g191/ccg52/dffffcffefffffeeg25/dccffffefeg22/ccfff",
  "fdffff6fffff7fffffffeffffffffeeffffdeg29/7fffffffdfffffeff7ffffffffeg57/5fffff5g22/ddg",
  "11/7g29/7fdff75fffffffdg14/5dg31/dg11/d7g19/eg17/effe7g31/7fff7fffff7g13/cg42/7ff7ff7d",
  "f7g21/dg46/7ff7ffffdg45/7fd7g32/7g40/ddg219/"]

/-- Packed bitset 28 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask28 : Nat := sunMask% [
  "g159/eg10/7ffffeeeg33/6g35/5fffffe7g23/6eg36/7g15/7ff7g13/dfddff5ffd7g16/57g20/7f7g23/",
  "77fdfdg171/efffeg16/7g14/efffeg10/7g29/7ffeffeg18/7g56/7g29/7fffff7g78/efeg15/eg31/7ff",
  "ffeg10/dffffffdg16/cg198/eeffffffffefeeg14/efeeg19/dffffffdg13/eeg19/effeg26/dg30/7f77",
  "g31/5ff5fffffffff7fdfff7ff7ffff57g13/7ff77g31/7g21/eg26/6f7g18/ef5ffffff7f5g11/ceg19/7",
  "7g62/7g14/7f77g13/5g14/dfff7ff7fffff7g16/7fff7f77g20/7f77fdg19/efeffffffffeffeg32/ddff",
  "fdg13/dg23/cffffeg79/dg20/5ffd7g16/57g49/dg75/7fffffffffdg13/7fffffffffd77g10/7g18/7f5",
  "fdg30/eg32/dfffffdg71/dg181/dg27/dfdfffdg248/7g17/dg17/5ffdg35/dg14/7g17/7g33/7ff7g44/",
  "7f7g11/77g16/7g27/7f7g33/7g47/7fffff7g232/efffeg32/defffdffffffdg30/cg35/dg27/eefffffe",
  "g28/7g14/7g32/eg62/77ffdg13/77g16/77ffffffff7fffff5ff7g19/dfff7g61/eg20/47g35/7fffff7g",
  "13/6ff77g28/7g69/7fd7g14/7ff7ffffdg21/7ff7g20/7ff7g32/7g35/7g17/7g37/7g169/"]

/-- Packed bitset 29 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask29 : Nat := sunMask% [
  "g146/effag19/77ffffeeg26/bfffffffe6ffefffffff6effeg13/7f7fffffffffeffffff77g16/67fbff7",
  "7ffff5g22/bg17/b7g17/75fffd5fdg10/5g28/7fffff77fffffffff9ffdfffffdffff7g162/aafffffffe",
  "effeffefeffffffffb77g16/77f3ffeffeff7ffffaf7fffffffffbfffffaf7e3g26/7fe6fffffffb77g10/",
  "cg23/eg11/eg23/eg11/eg47/dg11/dg12/4fffffeceg13/cfccg30/7feffeg64/5dg153/effffeeffefff",
  "faefffffffaffaeg13/befeeg14/dffffddfbffecfeeg19/eefeeg10/eg14/9dg10/ddg11/77f7g13/e7fe",
  "fffeefffffffffeeefeg14/77f6fffffff66fe6ffeg10/7f7g15/66ef7g20/efcff7f7ffff4fd3ffcfffff",
  "fffeg13/eff9ffffffffaeffefffffffdfffbff5ff2fddfffff6fe6fa4ff6fffffffdfffffaefe2fffffff",
  "f7fffffffbbfffffff95f86ffdf9bffdfffffefdg10/e9eg14/ef8fffffffff76eeg17/effffcff7ffd7fe",
  "66a6g13/6e6e6g10/e7g13/77fbfff74c7ffffffffeffefccffefffefefffffffeeffefdcg22/dffffffdf",
  "fffdg11/eeefeg26/eeg19/effdg155/7g13/bg17/bg20/9fffffffdffff7g10/9fdg11/5fffff7g17/7g1",
  "7/7fff175ffffffdffffff7g16/effdffdg12/7g19/dfffffffff7g13/dg35/dfff7ffffdffdg150/7fd7f",
  "f7ff7ffff9g17/bfffffffff77f7g19/d7ffff7fff7fdg13/7f7f7f7g27/77ff7fff7f7ffffffffdff3g11",
  "/bfffffffb7ffbffddg10/77g13/bg17/7fbf7f7fffffffffdfbg14/7ff7fff7fbfffffffd5ff7ff55ffff",
  "75fffffffefdfff3fffffbfffffffafffefdfddffffffffef6effffffffbfffffff4f7fffffefffffff8f6",
  "f6fffffffffdfffff6eg29/cefff5d7f9fdffff7ff7fffff7ffffbfffffffff7fbg36/7ffffffff7g43/bf",
  "ffffffff7fffff7ff7g31/77ffffefefffffffffb7g10/dg12/7ffff77fffff74ag10/5fff7feeg26/77g1",
  "0/37g149/effafeccg15/bffffffeeaffffffffafffefffffffbfffbffddfffcdf8ffeefeefbefbg14/bff",
  "fbffffffffeeg15/dffcffffc8ffffdg148/5ffffd5g19/bg15/77g17/7ffffdffff77fdff55g18/7g27/d",
  "ffbfffdfdg12/7g19/7g17/efff3g29/7f4fff7fffffff7fff3f6fff7g44/7ff3fd55f3ffff9bg13/ddddf",
  "fffffffbfffbg31/155b7fffffff3f5f3f7f7f7g25/55fdfff5597ff7ffffffffbfdffffffff9bfffffff7",
  "g29/dfffbfffff3fd5fdffffffff5fff7fffffff5fffffffff7ffffffff7ff7ffffbffffffff75fffff5fd",
  "fff5g147/"]

/-- Packed bitset 30 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask30 : Nat := sunMask% [
  "g170/7g41/6ffeffffffffeffeg32/7g17/6g11/7g22/bg17/b7g71/7g10/bg185/efffeffffeg30/bg13/",
  "eg20/e7g28/eeg20/dg35/eg23/eg11/eg72/dfffffefeg13/cfccg32/effeg64/dg159/eeffeg16/eeg32",
  "/dffffddfffffdg23/efeeg10/eg14/bg11/dg12/7ff7g13/e7fffffeefffffffffeeefeg14/7ff6ffffff",
  "ff7fffffeg28/7eff7g25/7ffffff6fffffcffffffffeg44/5ff6fddfffff7ffffffff6g14/efe6g29/7ff",
  "ffdg11/dg11/beg14/ef8fffffffff7eeeg17/effffcfffffdffe6ea6g13/7eee7g10/e7g13/7ffbfff7cc",
  "7g13/ccffefffffefffffffefffefddg29/dffffdg42/eg20/eg158/7g52/bg12/7g10/9fdg57/5fffffff",
  "fdffffff7g16/effdffdg12/7g19/dg68/dffdg215/dg11/dg96/dg102/dfffffdfffffffffdfffbfffffb",
  "fffffffefffeg13/efeeffffffffbfffffffcg15/cfefeg15/eeg29/eefffddfffffffff7g23/7g47/7g59",
  "/7g35/7g17/7g23/7fffff7fffff7fbg14/7g29/7g11/7g150/effffeccg15/bg17/afffeg11/bffddfffc",
  "ffaffffffffbffbg27/eg19/effffc8ffffdg148/5ffffd5g19/bg15/7g29/7fdff55g55/dg50/eg35/4ff",
  "f7g13/7fff7g44/7ffffd5ff7fffffbg14/dddg45/5db7fffffffbfffbf7fff7g25/7ffffff7f97g23/bg4",
  "1/bfffff7fddg14/7g29/7ffffbg169/"]

/-- Packed bitset 31 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask31 : Nat := sunMask% [
  "g170/7g41/6ffeffffffffeffeg53/bff7fffff7g22/bg17/b7g17/7g53/7g196/eeffeffefeg44/eg20/e",
  "7g28/eeg187/cffeg32/effeg224/eeffeg13/affeeg32/dffffdfffffedffeg20/efeeg10/eg14/9g12/d",
  "g14/7g20/eefffffffffeeefeg17/6fffffffefff6ffeg10/7g18/eef7g20/effff7ffffff6fffffcg53/5",
  "ff6fddg29/efeeg25/dffe6ffffffffdfffffeg41/7eeg26/7g23/7efeg11/eg14/7ffbg15/effffccffeg",
  "13/efffefddg29/dffffdg12/effeg47/eg158/7g65/7g12/dg73/7g16/effdg15/7g19/dfffffffff7g53",
  "/7fffffffdg215/dg11/dg66/dg29/dg26/bg35/bg23/bfffffffdfffffffdfffffdfffffffffdfffbg13/",
  "eg17/efeeffffffffbfffffffcg15/cg20/eg29/eg15/7g23/7g47/7g95/7ffffefeg10/7g23/7ffff77ff",
  "fff7dag17/eg26/7g11/77g437/5ffffd5g35/7g23/dffff77g112/efffbg31/4fff7g11/bf7fff7g193/d",
  "g57/7fddg10/5fff7fffffff7fffffffff7g11/7g26/dg147/"]

/-- Packed bitset 32 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask32 : Nat := sunMask% [
  "g146/effeg20/7g41/6ffeffffffffeffeg33/7g17/7ffff7fffff5g41/7g17/75ffff5fdg10/5g34/7g19",
  "/dffff7g178/efefffffffff77g16/77ffffeffeff7ffffef7g18/eg29/eeffffffff77g155/4g21/cfccg",
  "35/eg64/5dg162/eg13/effeeg43/effeeg20/efeeg10/eg14/ddg11/dg139/dfffffffff6g28/eg23/dff",
  "ffff7g13/effe6g10/dffffffefeg27/7feg57/76g27/7g23/7e7g27/77g17/effefffffeg13/efffefdcg",
  "22/dffffffdg47/eeg19/effdg155/7g60/dffff7g12/dg11/5fffff7g17/7g17/7fffffdffffffdg26/df",
  "fdg101/dffdg150/7fdg40/7g22/7ffff7fffffdg13/7fff7f7g27/77ffffff7g10/dg23/7fffffddg59/d",
  "g16/7ffffff7g10/7g11/75g27/efffffdffdffffffffef6g17/4g15/cf7g11/dfffff7eg29/cffff7dfff",
  "ffffff7g23/7g47/7g95/7ffffefeg34/7ffff77fffff75eg10/5ffffffeg26/77g10/77g437/5g41/77g1",
  "7/7ffffdffff77fdg22/7g34/dfdg350/dg12/5g10/7g11/dg18/7g23/dfffffdg147/"]

/-- Packed bitset 33 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask33 : Nat := sunMask% [
  "g149/eg20/7ffffeeg34/e6ffeffffffffeffeg13/7g42/7fffff5g41/7g17/7dfffd5fdg45/7g10/dffdf",
  "ffffdg183/efeg44/eg20/e7g29/7g165/cg21/cfccg30/7feffeg64/dg160/effeg16/eeg14/efeeg19/d",
  "dffffedfeeg20/efeeg10/eg14/dg11/ddg11/7ff7g14/7g35/7ff7fffffff77ff7g31/77ff7g25/7fffff",
  "f6fffffcg34/eeg17/5ffffddfffff7feg21/efeg75/eg11/7efeg17/efffffff7fff7fe6ef7g13/7eff7g",
  "11/7g13/7ffffff7cf7g14/cffeg13/efffefdcg29/dffffdg42/eeg178/7g65/7g10/dfdg57/dfdffffff",
  "dffffff7g16/effdffdg12/7g19/dfffffffff7g49/dfff7ffffdffdg150/7fd7ff7ff7g32/7ff7g19/d7g",
  "10/dg51/7fffff7g38/ddg107/dg13/7g13/eg17/efeeg16/cg15/cfef7g16/eg29/dfffffd7fdfdffff7f",
  "f7fffff7g14/7g38/7ffffffff7g59/7g35/7ffffefeg34/7ffff77fffff7ceg14/7ffeg26/7g168/ccg52",
  "/dffffcffeffeffeeffeg29/eeg15/dffdffffccffffdg148/5fffff5g35/7g28/77fdg50/dffffffffdg1",
  "2/7g37/efff7g31/cg15/7f7fff7g44/7ff7ff7df7g20/dddg45/7ff7g11/7f7fff7g25/5ffdfff7dd7ff7",
  "g68/7fddfdffffffff7fff7g17/7ffffffff7ff7g13/7g12/dg147/"]

/-- Packed bitset 34 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask34 : Nat := sunMask% [
  "ffeffeg22/cffcffffffffc6fffeeg15/76fffffffffefffefdg11/d77ffff6fe6ffffffff7fe7g13/dffd",
  "ffffecfffffffff6ff6fff6f6g14/7ffffefeg13/7g20/6ffeg11/7g13/7f7fff66eg11/7g16/6ef7f776g",
  "30/dg10/5g23/5ffffffdg56/dffdfffffdffdf5g151/7g26/eg11/77f7fffffffeeffeff77f7ffeffefe7",
  "fefff77f7ffffffff7ffffe67e7fff6f6fe6g29/76g155/4g21/cfcfffffdceg16/defffff7ffffcff6ffe",
  "g20/6f7f6f4fcf6g27/ddfffffffff6ffffffff7g19/dfffffffff7g20/7ff7ff6g11/7g10/dfffff7fff7",
  "f5fff7f77ff7ff7ff7g19/d7fffffeffffffffeg13/ecfeeg13/eefeeffffffffeg11/dffff6ffe6fffff7",
  "fffffffddff7f6efeeffdffff6efe7fffff7fffffffddg10/5dg12/7f7g14/5fd7fddg22/dffdfff57f7ff",
  "ffffff7ff7f5dg11/57fffffffff777f7ff7ff7g20/dfdff5d7ffff6g28/eefffffffcffe6g10/cefdfff7",
  "fffffefffffffefff7g10/d7ffffe6feg45/7df7g26/effffff5f7ff76f6fffffffeeffeffffffff7ffff7",
  "fff7f777f7g13/667f6fc64f6fffff7g13/dffffff6cf7fffeffffeffefffffeg13/edffefddffffffcg15",
  "/dfffeffdcffffcg35/cdfefeeeg22/ddg13/7fff6f6g21/efffff6fffffff7fffffffcffdeg10/defffff",
  "ffff5f7fffffffdfdf7g15/eg23/cg10/7ff7fff7f7g27/5d7g13/dffdffffdffff7g10/57dg10/75f7ff7",
  "7f7fd75f7f7fff7fff7f7g19/57dffffffdffffff7g19/dffffffffdffffff7g22/cffffff7g29/7g19/df",
  "fffffffdffdg150/5fd7fffff7g20/dg12/7f7g10/dfffffffff5ffff7ffdffdg13/7f7f7f7g27/ddfffff",
  "dff7ffffffffddfffff7f7g14/7ff7ffddg10/77g28/dffffdfdf7fffffffffdffff77f7fdf5ffff7ff7ff",
  "f7g22/55ffffddfffffff7g13/efff7fccefffffcdffee6g16/d4g10/dff7fdf7f7ffffffffddfffee7e7f",
  "ccdg24/dfffdfd7fddcffff7ff7fffff7g14/6ff7fefffffffff7fe6g20/7ffefffff7g22/e7ffffeg12/7",
  "g17/6ff7ff7ffffffff7fffef6g14/7fd7fefeffffffeffffff7g10/defffef6ff7ffff77ff7fd7dg11/df",
  "7f67fe6fffdg21/dg11/77dg150/dg27/cfffffffcg14/eefdfffdfffffdfcg32/ccffffeeg23/dfcffdg1",
  "50/5g23/7ffffcdg11/7g23/dffff67fdff557g17/7eff5f7g10/77fffffffffdffffffdfcg153/dfd7fff",
  "5f7g19/dddfffff7g28/dffff7ffdff777f7fffffffdfff7f777f7g17/7fffffffddfdfff5dd7ff5fffffe",
  "ffeg20/5g13/e7ffefeefffffffdeffefffff6ff4feefffffff7fff7fffffffddffff76ff6fdcffeff6ff7",
  "ff7ff7ffffffffdfffff5fefffdg147/"]

/-- Packed bitset 35 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask35 : Nat := sunMask% [
  "g31/dfffffffff7g49/df7g19/7g35/efff6feg14/7ffffefeg34/6ffeg31/76eg11/7g17/effff77g41/5",
  "g23/5ffffffdg59/dfffffdffff7g178/eg12/7g27/effeffff7g23/6g35/7g155/4g21/cfefffffdg25/7",
  "ffffeff7g31/cg29/ddfffffffff6ffffffff7g29/7g23/7ff6g22/dg11/5fffff77ff7ff7g22/d7g14/eg",
  "13/eefeeg14/efeeg25/effeeg26/dffffeffeg15/dg10/ddg12/7f7g14/7ff7fdg30/77f7ffffffff7ff7",
  "g15/7fffffffff777f7ff7ff7g25/5f7ffffeg28/eg11/eeg17/7g28/dg57/7g26/effffff7f7ff76feg20",
  "/7ffff7fff7f777f7g20/7ff7fffff7g20/7ef7ffffffffeffeg19/efffefdg30/dg41/cffefeeeg22/dg1",
  "55/7ff7g33/5f7g21/dffff7g12/dg11/5f7ffffffff75f7fffffffff7g22/7dffffffdffffff7g19/dg15",
  "/7g29/7g29/7g28/dffdg150/7fd7fffff7g33/7f7g20/7ffff7ffdg60/7g38/ddg40/dg18/dfffffffffd",
  "fdg35/dg13/7g13/efff7fdfffffffdfffef6g17/4g17/7f7fffffffffdfffffffffcfdg24/dfffffd7fdf",
  "dffff7ff7fffff7g14/7ff7g14/7g20/7ffffffff7g59/7ff7g15/eg16/7ffffefeg34/7ffff77fffff7dg",
  "11/dg226/cg29/dfffffdfcg32/dcfffffeg25/cg153/5g28/eg12/7g28/67fdg26/5g30/dfcg156/7fff5",
  "f7g19/dddfffff7g40/77f7g11/7g32/dfdfff5dd7ff7fffffeffeg20/7g14/7g23/7ff5feefffffff7fff",
  "7fffffffdg11/dcffeff6ff7g14/dg11/dg147/"]

/-- Packed bitset 36 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask36 : Nat := sunMask% [
  "fffffeg25/cg31/eg13/eg13/dfffffffffeg25/dg18/effefff6feg14/7ffffefeg34/6ffeg25/7f7g17/",
  "7g17/effff7g42/5g30/dg56/dffdg10/7g178/eg11/77g16/77ffffeffeff7g23/77eg40/7g155/4g21/c",
  "fcfffffdg30/cg64/dg10/6g65/6g22/dg17/77fffff7g23/7g14/eg13/edfeeg14/efeeg28/eeg13/ddff",
  "fffefeeffffffffefeg14/ddg10/dg32/dg117/6g28/eg11/eeg10/dffffff7g13/eg23/eg82/5fffff6g5",
  "1/7f7g49/eg19/efffefdg23/dg53/efeg178/7g36/dg23/dffff7g12/dg11/dffff7g42/dffffffdg26/d",
  "g95/dg11/dg150/5fdg40/7g22/5fffffffdffdg13/7fff7f7g27/ddfffffdg11/dg23/7fffffddg45/dfd",
  "g28/7ffffff7g22/75g27/efffffdfffffffdfffefeg17/4g15/dg13/dfffff7eg38/dfdffff7g23/7g17/",
  "7g29/7g23/7g35/7g35/7ffffefeg34/7fffff7g18/dffffffeg38/77g437/5g41/7g23/dfffff7fdg22/7",
  "g34/dg323/dg28/dg12/5g22/ddfffff7g11/7fffff7g17/5g153/"]

/-- Packed bitset 37 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask37 : Nat := sunMask% [
  "g146/6ffefff6feg14/7ffffefeg34/6ffeg32/6g35/76g30/dg10/5g30/dg56/dffdffffffffdg180/eg1",
  "1/77fffffffffefffeffffffffeffeff7g32/eff7g30/6g155/6g21/cfefffffdcg29/dfffffeg58/dg10/",
  "7g65/7g22/dg17/77fffff7g23/7g14/eg14/cg17/efeeg28/eeg13/ddg11/dffffeefeg14/dg11/7g30/d",
  "fdffddg29/dg29/dg41/dffffddfffff6g28/eg11/eeg10/cg12/efffffffeg106/7fffff6fffffffffeg7",
  "1/dg13/efffffffeg19/efffefdg23/dg51/efeg43/6g23/efffffeg106/7g36/ddg22/dg17/dg22/7g36/",
  "dffffffdg26/dg38/dg68/dg150/5fdg27/dg12/7g22/5fffffffdffdg13/7g33/ddg17/dg29/dg41/dfff",
  "fdg30/7g29/5g28/efffffcfffffffcdffefeg17/cg15/dg13/dg45/dfcffff7g23/7g17/7g29/7g41/7g1",
  "7/7fffff7g12/eg16/7ffffffeg29/effff7fffff7g18/dg46/7dg150/dg27/efffffffcg27/dfdg33/cff",
  "fffeg23/dfeffdg150/5g28/eg12/7g29/7fdg39/77g172/dfdffff5g23/dfffff7g28/dg59/dg11/7ffff",
  "feffeg20/dg13/efffefeefffffffdfffefffffeff5ffeg19/ddg11/cffeff6fffff7g11/dfffff5feg151",
  "/"]

/-- Packed bitset 38 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask38 : Nat := sunMask% [
  "fffffeg25/eg31/eg71/eg10/6ffefff6feg14/7ffffefeg34/6ffeg31/76g29/6efff776g41/5g30/dg59",
  "/dffffffffdg180/eg40/effeg30/efeg31/6g155/6g21/cfefffffddg32/6ffeg26/4g31/dg39/dg36/7g",
  "22/dg24/7g23/7fffffeffffffffeg13/ecfeg44/6ffeeg13/ddg11/dffffeefeg15/dg41/dfdffddg29/d",
  "g17/dg11/dg41/dffffddfffffeg28/effffffffdg14/dg12/eg114/7g33/7g29/cfffeg27/efffffeffff",
  "fffeg19/efffefdfffffffdg15/dfffffffeg43/efefeg41/efeg21/eg36/dg10/dg11/dg41/cg47/ddg22",
  "/dg17/dg59/dffffffdg26/dg38/eg68/dg150/7fdg63/7ffff7ffdg16/7g82/dg41/dg28/dg36/5fffffd",
  "g22/efffffccffffffddg21/dcg28/ddfffffffffeeg29/dffffddcffff7g23/7g47/7g59/7fffff7g12/e",
  "feg14/7ffffefeg29/efeff7ffff77g18/dg45/77dg178/efffffffdg27/dfdg32/dcfffffeg23/dg155/5",
  "g28/cg41/67fdfffdg22/7g12/7g17/dfeg153/dfdffff5g23/dfffff7g28/dfffffffdg51/dg11/7fffff",
  "effeg49/dfffffffffeff6feeg19/dg11/deffeff6fffff7g171/"]

/-- Packed bitset 39 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask39 : Nat := sunMask% [
  "ffcfdeff5ff7fffcefffffffdfdfcff4ccg15/eeefe55fddfff5fdf544f465e5f47ffffff5fff66g12/546",
  "d76767fe7g12/5f5fd7ffcedfffffff4f7ff6ff6ef6effeffffffffdf7ff7f6eeg15/eeffe55g11/66ff6g",
  "11/74ffff7g12/d56eg26/4f6ef7f77ff7fffffffffdfffffdg12/7ff7g20/dff7ffff5ffd5f55ffdg13/5",
  "fff7g37/dfffdf5fff5ffdfdg146/7fff76ffeff7g20/eg17/eefeffff7ffffeeeffffff7eff66g12/7efe",
  "ffffffff7ffefefefe6ffffff7ffffff7ffff7g156/5f7fd7fffdffeffceeffffffceffeff4eeg15/eefce",
  "ffffffff7fd7446fce577fcff77dd7cfffefcefffeffffff5fecf6g24/5f7df7ffffff6f6ff7g22/5ff5g2",
  "0/dff5ff5fff7fe7666ff7g12/7fff77fcg17/77ff7ff7f77g12/6fef47fd7ff7ffcfffffcff6ffffeefff",
  "fffffcfeedfcg17/cffe5fff7fffffff55df77f6df66g24/56cf7f66efe7fffff7ffffff5fdff7ffffffff",
  "dfff5fffffff7ff7g14/5f57dddg17/dfdff57f5fdf5f57ffffff775fd7f7dfd7ffff775f7ff7ffffff777",
  "f77777f77g12/7fffffdf5ffff5dff7cfef5fffffffefffeg14/6g20/dfddffdfdfffdf447ffff77f5ff7f",
  "fffefff6ffc7g15/777g15/7g12/dffffffff56g18/efcfcff7cg16/eeecf777f7fdf5ffec45ff6575f57f",
  "77ff7efffefde7ef6ffffff5f4e766f6f67ff7f7fffffffdf5fdf4f4e47fdffffdfdfffffccfefffcfefff",
  "ffffecffefdg17/eeefeddfdffdfdcffcdcfffcedffeg26/ccfeeeeeg14/dfffffdfddffffffff6fff7eff",
  "fef6effffeg12/dffcg17/efe75ff5fffffff65ffde47fffef7fdf7dfff774dfff6g12/effeg20/6ffc5ff",
  "7fdffff5f77ff5df7fffdg38/557d7f5f5dffff7f77777f7fffddffdfffff5d7df7ffffff5d5d7777ff77f",
  "ffff7g12/5f5dfff57df7g11/7g13/effcfddg20/dfffffffdfffc75cffe77ffff7fffff7fffff75ffff7g",
  "34/dfdfffdffdfff7g144/5f7f57fffffffffdg14/dffdg20/5d7dfffffdff757fff77ff5fff7fdf7fff7g",
  "14/77f777f7g15/7f7fd7fffff7fffff7g144/6f4ffeff4ff6g12/ee6f66fcccg18/eedfffff5fdc5fffff",
  "ff4fdff6ff5fd7cfffeeccfdfeffffff5c4c76ffefeg13/df5fdf4f5f47fd5df7ff7ff7ff7ff7g14/7f77g",
  "26/7f7ffffff7ff7fffff7f7g11/77g16/77g20/7ff7ff7f77ff7ff75f7ff7fffcfeg12/ce7f56fefeg18/",
  "ceddfddf7ffee65f7ff7577f77ff7ddf7fff6f5c7cf6g11/eg18/df7ff7fffffffffdg154/ccfeg12/ceff",
  "fedcccg15/ecfcedffddfdfdeefdcdfcfcedfceffffffcfffefeffffeffffffddccffefeeeg28/dffffff5",
  "ffffefffffceffffffffeff5ff5feg21/5fd5fffff5ffffffff6ff6ff7fddfffffeg20/7ff7fffff7g11/d",
  "ffffc6fffffffcf4fffff4g17/6f6fd4dg16/edffff7ff7fff5f4ffffffff65f5ff75fdfdfff7fee7fffff",
  "ffffd5ff7fffffffff7f7fffffffdf5fffcfcfcg151/7ffff7ff7df7fffdg14/ddddg22/7fffff5fd7fddf",
  "ffdfdfdfff7ff7fffff7g29/7ffffff5f5fd75f5dd7ff5df7ffeffeg10/eeffffffdf5g23/dffffd7f7f5f",
  "7ff755cfe6dfffeffffff75fff765dg10/ddcffe776ff7ff7f77ffffff5f5ff7ffffffff5ff7g144/"]

/-- Packed bitset 40 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask40 : Nat := sunMask% [
  "ffffffff5ffffffeeg11/eff5ccg21/7g11/7ff57ffdfcg11/66g13/7ff77ff7feg18/7g20/eefffffeg10",
  "/7ffff6eeg21/7g47/5g30/6eg17/dg18/7ff7g23/7fffffffd5ff5ffdg17/7g47/7ffdfdg210/eeg10/6g",
  "32/effeg18/7g171/efeg10/effdfeg31/7ffffefffffeffffddfffffeg16/cg66/7ff7g30/7fe7f7fff7g",
  "16/77fdg17/7ffffff7f7g17/67fd7g11/cff6ffffeeffffffffefeeg37/5ff77ffdf6eg28/7ff6ffeg27/",
  "dg11/7ff7g14/7f77g32/7f5fffffffff7fdff7ffd7ffff77g13/7ff77g26/7ffff7g71/4ffffff7f5ff7f",
  "fffffff6ffd7g16/77g95/7ffffffff7ffffdff77ff7g22/7fff7f7g21/7f77fdg12/eefefffefefffffff",
  "feffeg47/eg27/effffeg44/7g21/dg33/5ffdffffffff7fdffffff77g46/7ff7fdg11/df7g43/7g15/7ff",
  "fffffffdg11/df7fffffffffd77g31/5fdg13/7g16/effdg32/cffdg27/7g43/dg181/dg29/dfffdg228/6",
  "g16/e6f66g33/e7g18/7g19/efe77g26/7f67ff7g14/7g14/7ff7g26/7g17/7f7g29/7g27/7f77ff7g12/e",
  "g15/e7ffffffeg40/7fffff7g10/d7g203/ceg15/efffeg32/defffdffffffdg28/dfeffffeg49/eg14/7g",
  "23/7ffffffff5g11/6ff7ffdfffffeg20/7ff7g39/4g19/6ffcdg29/7f7fffffffff7fdfff5fdfffff7g14",
  "/dff7g11/7g17/eg159/7df7g50/7fd7g14/7ff7g47/7ff7ff7ff7g29/7g35/7g25/7ffdg26/7g21/5g147",
  "/"]

/-- Packed bitset 41 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask41 : Nat := sunMask% [
  "g31/ddg34/55fdfffdg28/77ff7ff7ff7g14/5fd7g17/effeefefffeg10/7ff7feeeg33/66ffeg11/7g19/",
  "76g29/6effff7g12/dg53/dfff7ffdg59/dfffffdg156/6g26/eg30/efefffffffeffeg28/eg25/7g165/d",
  "fffffeeeg13/cfeg31/7f6ffeff7g31/cg29/dg10/6g28/dg30/7ff7f76g22/dg17/7fff7ff7ff7g17/7fd",
  "7fffffefffffeffeffffeeffffffffefeeg37/ddffffedfeeg26/dffffeffeg15/dg11/dg11/7ff7g14/7f",
  "f7fdg30/7ff7fffffff77fd7f7g23/77ff7f77ff7g20/7ffff7ffffffeg64/dffffff7fdg14/dg57/7g20/",
  "efffffeg32/eff7ffef7fff7f77ff7g20/7ff7fffff7g14/7fffff7ef7g14/ccfefffefefffffffefffefd",
  "g30/ddfffdg36/cdffffeg23/ddg19/7g21/dg33/5ffdffffffff7fdf7g51/ddfffffffff7ff7ff7ff7g56",
  "/7g12/dg11/df7fffffffd7df7g11/7g14/7ffff57dg13/7g19/dg35/dfffffffff7g58/dffdg215/dg222",
  "/dffeffcff6g13/eeff6g33/cg19/7fffffffffdfffffffffcfcg24/dfffdfd7fdddffff7ff7ff7ff7g14/",
  "7ff7g35/7ffffffff7g53/7fffff7ff7g15/eg16/7ffffffeg34/7ffff77fffff7dfffffffffdfdg34/7g1",
  "67/ccg21/eccg28/defffcffeffedfceg25/dccffffeeeg28/dg18/effffffffeg47/effeff7g66/5fffff",
  "5g22/cdg40/67fdff75g22/5g24/7fffffdfcg156/7ff7df7g20/ddg40/dfffff7ff7g35/7ffffffff5fdf",
  "ff5dd7ff7g29/7g35/7ff7f5dg14/7fffffffdg11/ddfffff7ff7fffff7ffffffff5g11/dg147/"]

/-- Packed bitset 42 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask42 : Nat := sunMask% [
  "fffffefffffffffeg12/eff6eg34/66fe6g31/76ff6f77feg22/eg10/7ff6ffeef6fffeg15/6eeg49/7g19",
  "/77eg28/6ef7ff7g12/dfffffdg15/7g35/7ffdg59/dfffffdg156/6g26/eg40/effeg28/efefeffffffff",
  "f7g183/deg14/4feg33/6ffcff7ffcg28/cg29/dg39/5g35/76ff7g19/dg24/7ff7g14/eff7ff7g11/effe",
  "ffffeeffffffffcfeg38/7fff7f6ffe6g26/dffff6efeffffff7ffffffffdg26/7g14/5fd7fddg25/dfffd",
  "g10/75fd7g14/7g10/77ff7ff7g23/dfffffdg34/6g23/dffdffffffff4ffffff7fdg72/7g20/efffffeg3",
  "4/47ff6f7fff7ff7ff7g20/6ff6ffffffff7g17/6ef7g14/ecfffffcfeg11/efdg23/dfffffffcffffefff",
  "fffffeg26/edfeffeeg41/ef6fffffeg15/cg24/dffffffff7ffdefffffffffdf7g11/7g15/eg23/cdg12/",
  "7fffff7g43/dfffffffdg17/dg13/7fffffffdfdf7g11/7g21/dg13/7g19/dg35/cffe7fffff7g58/dg153",
  "/7fd7g49/dg11/57ffff7ffdfff7g56/7g158/eg16/efff7feeg30/eg19/7g19/eeef7ffefeg24/7ffffff",
  "ff7ff7fffff7g14/7ff7g44/7g32/7g26/7ff7ff7ffffffff7fffefeg19/efeg29/efeff7ff7f77ff7ff7g",
  "12/df7g45/dg154/eg23/eg25/dfffdffffddfdg32/dcfffffeg42/efffffeeffffffffefffff7feg39/6f",
  "feg69/5g28/cg41/67fdfff5g22/5g12/7g17/dfcg156/7fffdf7g20/dg34/ddfffffffdfff7ff7g35/7ff",
  "ffffffdfdfff5dd7ff5ffffffffeg10/eeffffffff7g28/dg11/5efe6g11/7fffffffdg11/deffef77ffff",
  "f7ff7g168/"]

/-- Packed bitset 43 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask43 : Nat := sunMask% [
  "g15/eg12/eff6eeg15/eeefeg12/77fff77f7fffffffff7ffff6g12/76fff7767feg39/eeffeffeg15/6ee",
  "g15/effff77g28/7g18/5feg26/6f6eg17/dfffffdg15/7g20/dff7ffff5ffdff77ffdg55/dfffdf7g206/",
  "efeg18/7g17/7g11/7ffefffeffeffffff7g180/effceeffffffceffeff4eeg15/eeffeg10/df6effee57f",
  "fdffffddfcfffffcffffeffffff5ffeg26/7g42/5g30/7ff767fff7g12/7ffff7fcg24/7ff7g12/6feff7f",
  "f7ff7ffffffffeff6ffffeeffffffffcfefffcg17/cffe7g11/77fff7f7g28/77ffff66efeffffff7fffff",
  "fdfdg26/7g14/5fd7ffdg17/dfdfffffffdf5fdffffffff77fdfffffdfffffff5f7ff7ffffff77fff7g35/",
  "7g12/eg18/6g28/dfffdf64ffffff7fdg14/c7g77/dffff7dg21/777fffdf5ffff5fff757ffffff7ff7fff",
  "fffff7g15/7f7fffff7fffffffffdfdfff7f7ff7g14/eefffffefeg11/eg20/eefefffffffffeg46/eg42/",
  "ef6effffeg15/cg17/efe7g11/77ffdf77fffffffdf7fffff76ffff6g12/eg23/6ffffffffdg13/7fffdg3",
  "8/77ffffffddfffffff777ffffffddffffffff5ffdf7g11/7g11/7g12/7ffffffffdf7g11/7g19/dg32/quadGeo8R03PosY_c7",
  "5cffe77g16/75ffff7g34/dg12/7g211/dffffffffdg53/dg165/eg15/ee6fe6feeg19/eeffffff7ffefff",
  "fffff7fffffff7ff7ffffffeefffeffffff7efef7ffefeg19/7f7ff7fffff7g56/7g17/7g59/7fffff7g12",
  "/efeg19/efeg19/effffff7ffef67ffff7777fffff7fff7fffff7e7ef7g200/eeg14/cffffffdceg16/cg1",
  "2/effddg16/eg17/ddfeffefeg49/eg14/7g23/7ffffffffdffffffff7ffffffffdg26/7g42/eg17/6feff",
  "cg17/edg23/7fdfff5fdfdfffffeg11/ddg22/dfdfffefffeg160/df7g44/7g19/dfff7ff7g35/7ffffffd",
  "fffdfff7ff7ff7df7g24/df7g33/5f7fff77g22/5dg16/777fffff7fffffffffdg161/"]

/-- Packed bitset 44 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask44 : Nat := sunMask% [
  "g144/2026f22420f22020f2f8f8ff2061f264e4f66f6cf62a22f2666cfeffffffafbffa666ff67674f62f2",
  "2f6ffffff2f60f2ffffffa020ffffffffaafaffaf20f2ffffff666cf6f222f226f36f30f14620f146f4f5f",
  "f00f14611f5f702f15633f37702f14e22f77effffff44ffcf94f146g13/8f156ffffffaafbeeg12/40f146",
  "9fffdf46ff46f4fff64052f248680260000ffff11f4f4f426084f242400272f222faaaae405002cfd88aff",
  "ffff5010836f00f6ffffff6f2632g13/444f662326344c446dfdfdf420c02f0f1fa322002132f0f776446f",
  "2f00f937f5332a4f21a600a32222332201a123046g12/12f0021fa0f6ffffff1a2f1affffff56f4c656644",
  "67f6f67522842dfbf9b9abcfff2f0fa0420f20fa012240012f4f21f84c1530484fa06401f26f23606023a0",
  "490d68fbb9affffff1410120f2016ffffff0c0f12ffffff0c20124644562622730f005affffff171ff7f44",
  "4fe11151f00a60f20250ff0ff0f00444f0086ffaacc8ff3262f02048f001c8fff9d8f444f4f12f44f0f040",
  "fffffff0f44ffffffff40040f66666faaaeef000f4fffffff571d1ff084ff6f4cf7646cf7g12/754fff75d",
  "df7fe4cf76f6ef7666cff645cf7efdcff654ff7ffffff6f4cffffffffecfdffffffff755df7e66ff77f6ef",
  "7764cf7ffdfff6e4cf7fc4cf7140016226236200006f8f00ff040671f94f6824a062262260201fe0098f69",
  "f999f676f66f232664f4446ffffff0c0056ffffff40880f6446462226678988ce9f9fff0f0c0ff80ff65f5",
  "5f7666446f44446f5f44f4c54464cc4f6ffffff7777f757555ff45446cfdcce44cf46f454464fc44ffffff",
  "f4c44f6ffffff4444564c4446ffffff454446ffffffcecccef444f6040f4b88af8a200f0af0ff0f0fff4a2",
  "faffaf24f4a222f2a060f0a801f0acf9f8a444ffe1f1f0e8f0f1eg18/000f0a544f4eaaafeb555f5f9f9fb",
  "bfffffff0cffe0002f2002ff23f1bf3f8faff20c2ff2186ff0242f22232f21333fb2232f2fffffff45ff65",
  "4f6f60f02f7fffffff80affffffff1402f25557f76666f70f02f29f9ffb020ef2f802f2402026612f27706",
  "0a6f0f02ff0606648f4f642602662222662222f403066cfb8ae446ff65032f66f2226fffffff8283ffffff",
  "fc02126446476e2226750a176dfffbf422c66f028feffffff66280622f026f2f40ff6cf4f2f84f6224f062",
  "af22622000e665f46ffffff76cf4f32100f6f4466ffffff2b0016ffffffaa888eefccce62226f6644f6fff",
  "ffff21c0ff2f4f6f00106333333f00002ffffff44464622b6f2fac98affffff02000b0011028f989afffff",
  "f1111130f000fffffff0c0f12fffffff000024444562a62e32202429f9f9b131d1ff000f2ff46475c6647f",
  "c56cfffffff4c4647cdceff4e46ff6e6f774e464fffffffcffecf6c4f475d76474f4647ffffff4c46fffff",
  "fff4c464f4df6f76e66674c464fdfffdf4e4e47fd46f7ff622fcfe88f6f44fffff00f0f404f0fc4ff0fc00",
  "f2f622f2f400f0f784f8fd88f4fcf4f1f540f6f444fffffff1f559fffffffff410f4f444fffffff8fc8ff9",
  "fdf9f0f4c4fffc8ff13131380aa02240202f3f23fffffff0ff6f2024602226222020f0a08120fcffa8a545",
  "f4614f2cf8f0206ffffff080212g12/644646aaeaebc44646ffdfdf020e43f002f2cddcce6464466ffe46f",
  "5f44f4454c64cc4f6564c466666664644fe4454f6cfdccef54f4fdddddf6f4446ffffff6c4456ffffff446",
  "4664544f6666fe74c4c46g14/44f60d48f2086f82f84042f8f00f08406258c5f2cac89afaeaba0ec00a185",
  "1028fd88afe6f661a50121f5117ffffff09401fffffff2e6322fcccce2a62e30840429fdf9b0a4c02f850f",
  "2f00412f03402f00402f0f40ff04446f084f2f24f02f66666f2040bf01403ff9cfafccfcef83412fff406f",
  "fffffff8412fffffff0f422f6f446f6266ff00442ff9f9bf31d13f00cf2100922222a22fffffffaf8af014",
  "86222aef282482a226a22820f2a201822efbaaa6f6ff6101a223f2b2fffffff5c4cf6ffffffcf88ab464c6",
  "6666e6f4508729f9ffb371d33f008f2000402002002200042f0f00fffffff1595f30242026222f2a2000a0",
  "210028fd88a447f56fabaaf0f0416ffffff080012ffffff040002ffffffaaaaeb4000ca9fdf9b022c02f88",
  "cfa11b3138deaabf38203f1f2ff01ef4323e6f303d203b3b333038f0b0192838ffaab5ddf5fffffff2fa22",
  "7ffffff3f8213ffffff01820345c6fff3a267g12/139f13f18af3f2f22afaf22ff2f22af2f22ffafaeaf2f",
  "6fafffffff2f23af2f22af3f2fafffabafffffff2f2aafff22efffffffef67efffffff2f26af7f77ff2f26",
  "bf3f27affffbbffff2af2f2fa14008f326f2ffffffff0f00f10406f3084ff1a400f322a2f12040f3f3f3ff",
  "fffff544f4ff4745f1f000fffffff58001fffffff11f11f54444f32227f10024f9fdf9f120f0fffffff040",
  "0024464462f02f2fcf44f64444f0594f2ffffffa6232286000a1410128f998a444fffffffff0f0f06fffff",
  "f0c2112ffffff040002c744f62622638500f3bf9ffb060f06fc88fe1080421f2002300f42f0f00ff040421",
  "885f29ac88a3332221f0f0a123002ffffff544f4610f002ff4006ffffff98ff9ag18/3f226711115f9f9f9",
  "b1f0c42f200f22a22faffffff322222ffff0f00604f22f6f20a600222262202280a88b88aafbaaa446f46f",
  "4f446af2f27ffffff082056ffffff4464464474f6222663ffffff9fbfbf022c0ff1f1f3g144/"]

/-- Packed bitset 45 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask45 : Nat := sunMask% [
  "g144/2020f22020f22020f2f0f0ff2060f264e4f66664f62222f26664feffffffafbffa646ff67474f62f2",
  "0f6ffffff2f20f2ffffff2020ffffffffaaaafb2f20f2ffffff666cf6f222f222f36600f14620f146f0f1f",
  "f00f14611f5f702f14633f37702f14e22f366ffffff44ff4610f146g13/8f156ffffffaafbeeg12/00f146",
  "9fffdf46fd46f0fff64000f240200260000ffff11f4f4f424084f242400262f222eaaaaa401002cf988aff",
  "ffff5010024f00f6ffffff6a2232g13/444f6622263444446dfdfdf420c02f0f0f2122002122f0f766446f",
  "2f00f137f5312a4f212600232222212200a123002g12/1230021f20f6ffffff1a2f12ffffff56644656644",
  "67666671220429fbf9b9aacfaf2f0f20400f20f2012240012f4f01f0440520484f206401f26f23206001a0",
  "410128f989affffff1410120f0016ffffff0c0f12ffffff0400124444562622730f0052ffffff171df3f44",
  "4f611151f00240f20040ff0ff0f00444f0084ff8acc8ff2262f02040f00140fff9c8f444f4f10f40f0f040",
  "fffffff0f04ffffffff00040f66666faaaeef000f4fffffff131d1ff004ff6f4cf7646cf7g12/644cf775d",
  "df7664cf7666ef7664cff645cf7efdcff644ff7ffffff6f4cf7ffffffecccffffffff755df7666ef7666ef",
  "7644cf7ffdfff664cf7f44cf7000006222226200006f0f00ff040460f84f60240062222260200fe0010f69",
  "f999f666f663232264f4446ffffff080016ffffff0000064444462222678888ce9f9f9f0f0c06f00ff6555",
  "557446446644446f4f44f44444644c4f6ffffff77777757555ff45446cfdcce444f465454464f4446fffff",
  "f4c4456ffffff444446444446ffffff444446ffffffcecccef444f6000f0a88af8a200f0af0ff0f0fff4a2",
  "faffaf24f0a222f2a020f0a001f0a8f9f8a444ffe1f1f0a0f0f0eg18/000f0a444f4eaaafeb555f5f9f9f9",
  "bfffffff00ffa0002f2002ff23f13f3f8faff0042ff0086ff0242f22222f21313fb2232f2fffffff44ff65",
  "456f60f02f6fffffff802ffffffff0002f25557f76666f70f02f29f9ffb020ef2f002f2402026402f26602",
  "026f0f02ff0606640a4f642602662222662222e403026cfb8ae446f665030f66f2226fffffff82036fffff",
  "f402026446466622267402066dfbfbf422c26f020f6ffffff22200622f006f2f00ff24f462f84f6224f062",
  "2f22622000e665f46ffffff664f463210066f4446ffffff2a0016ffffffaa888eeeccce2222676644f6fff",
  "ffff20c06f2f0f6f00002333333f00002ffffff44444622a6f2fac88affffff02000a0010028f988afffff",
  "f1111130f0006ffffff080f12fffffff000024444462222630000429f9f9b131d13f000f2fc46474c66476",
  "c4647ffffff4c4647ccceff4e46f76e66674e464fffffffcfdecf4c4f475c56474f4647ffffff4c4657fff",
  "fff4c46474cf6f76e66674c4647dfdfdf4e4e47fc46f7ff622f8fe88f6f44fffff00f0f404f0fc4ff0f400",
  "f2f622f0f400f0f500f8fd88f4f4f4f1f500f4f444fffffff1f511fffffffff400f4f444fffffff8fc8cf9",
  "fdf9f0f4c0fffc8ff111313002202200202f2f22fffffff0ff6f2024202222222020f0a00120f8f9a8a444",
  "f4610f20f0f0206ffffff080212g12/444646aaaaeb444646dfdfdf020e02f002f2ccccce4464466ff446f",
  "4f44f44444644c4f64644466666664644fe4454f6cfdccef44f46dddddf4f4446ffffff4c4456ffffff444",
  "4464444f6666667444446g14/44f60840f2086f02f84002f8f00f08404208c4f28ac88aaaeaaa0a400a085",
  "0028fd88a6e6f661850021f5117ffffff08401fffffff2a6222ccccce2a62630840429fdf9b0a4c02f840f",
  "2f00402f02402f00402f0f40ff04442f084f2f24f02f66666f2040af01402ff9cfafccfcef01402fff406f",
  "fffffff0412fffffff0f402f4f446f22663f00442ff9f9bf31d13f004f2000822222a22fffffff8f8af004",
  "86222aef2024822222a22020f2a001822afbaaa666f661018222f2a26ffffff4c4c76ffffff8f88aa444c6",
  "6666e670008629f9fbb131d33f008f2000002002002200002f0f00fffffff1195f30240022222f202000a0",
  "010028f988a444f46babaaa0f0006ffffff080012ffffff000002ffffffaaaaeb0000429f9f9b020c02f88",
  "8fa11931389aa8bf18203f1f2ff01cf4323a6f303c20333b333038f0b0192038f9a8b55df57ffffff2fa22",
  "7ffffff098213ffffff01820345c6f7f3a263g12/139f13f182f3f2f22af2f22af2f22af2f22ffafaeaf2f",
  "6fafffffff2f22af2f22af2f2fafffaaafffffff2f22afff22efffffffef67efffffff2f22af7f77ff2f26",
  "bf2f26affffbbfffe2af2f2fa10000f322f2ffffffff0f00f10404f1084ff12400f32222f12000f33333ff",
  "fffff544f4f54544f1f000fffffff18001fffffff11f11f54444f32226f10004f9f9f9f120c0fffffff040",
  "0024464462f00f2f4f44f4444460484f2ffffff26222206000a0410028f988a444ff6ffffff0f0f06fffff",
  "f0c0012ffffff0400024444f62622630400f29f9f9b060c02fc88fa1000021f2002300f02f0f00ff040421",
  "084f29ac88a3222221f0f0a101002ffffff544f4610f002ff0006ffffff98ff9ag18/3f22631111539f9f9",
  "b1f0c02f000f22222f2ffffff222222ffff0f00604f22a6f202600222222202200a88b88aafbaaa446f465",
  "474462f2f26ffffff082012ffffff4464464464f6222263ffffff9fbf9b022c0ff131f3g144/"]

/-- Packed bitset 46 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask46 : Nat := sunMask% [
  "g144/2026f22420f22020f2f8f8ff2061f264e4f66f64f62222f26664feffffffafbffa666ff67674f62f2",
  "2f6ffffff2f60f2ffffff2020ffffffffaafaff2f20f2ffffff666cf6f222f226f36f30f14620f146f4f5f",
  "f00f14611f5f702f15633f37702f14e22f77effffff44ff4f14f146g13/8f156ffffffaafbeeg12/40f146",
  "9fffdf46ff46f4fff64052f240600260000ffff11f4f4f426084f242400272f222faaaae405002cfd88aff",
  "ffff5010036f00f6ffffff6f2632g13/444f6623263444446dfdfdf420c02f0f1fa322002132f0f776446f",
  "2f00f137f5332a4f212600a32222332201a123046g12/12f0021f20f6ffffff1a2f1affffff56f44656644",
  "67f6f67522042dfbf9b9abcfff2f0fa0420f20f2012240012f4f21f0441530484f206401f26f23606023a0",
  "410568fbb9affffff1410120f2016ffffff0c0f12ffffff0420124644562622730f005affffff171ff7f44",
  "4fe11151f00260f20250ff0ff0f00444f0086ffaacc8ff3262f02040f00140fff9d8f444f4f12f44f0f040",
  "fffffff0f44ffffffff40040f66666faaaeef000f4fffffff571d1ff004ff6f4cf7646cf7g12/754ff775d",
  "df7f64cf76f6ef7666cff645cf7efdcff654ff7ffffff6f4cffffffffecfdffffffff755df7666ff77f6ef",
  "7764cf7ffdfff664cf7f44cf7140016226236200006f0f00ff040671f94f60242062262260201fe0010f69",
  "f999f676f66f232664f4446ffffff0c0056ffffff40000f6446462226678988ce9f9fff0f0c0ff00ff65f5",
  "5f7666446f44446f5f44f44544644c4f6ffffff7777f757555ff45446cfdcce444f46f454464f444ffffff",
  "f4c44f6ffffff444456444446ffffff454446ffffffcecccef444f6040f4b88af8a200f0af0ff0f0fff4a2",
  "faffaf24f4a222f2a060f0a001f0acf9f8a444ffe1f1f0e0f0f1eg18/000f0a544f4eaaafeb555f5f9f9fb",
  "bfffffff04ffe0002f2002ff23f13f3f8faff2042ff2186ff0242f22232f21333fb2232f2fffffff45ff65",
  "4f6f60f02f7fffffff802ffffffff1402f25557f76666f70f02f29f9ffb020ef2f002f2402026612f27706",
  "026f0f02ff0606640f4f642602662222662222f403066cfb8ae446ff65032f66f2226fffffff8203ffffff",
  "f402126446476622267502176dfffbf422c66f020feffffff66200622f026f2f40ff64f4f2f84f6224f062",
  "2f22622000e665f46ffffff764f4f32100f6f4466ffffff2b0016ffffffaa888eefccce62226f6644f6fff",
  "ffff21c0ff2f4f6f00106333333f00002ffffff44464622b6f2fac98affffff02000b0011028f989afffff",
  "f1111130f000fffffff0c0f12fffffff000024444562262632202429f9f9b131d1ff000f2ff46475c6647f",
  "c5647ffffff4c4647cdceff4e46ff6e6f774e464fffffffcffecf6c4f475d76474f4647ffffff4c46fffff",
  "fff4c464f4df6f76e66674c464fdfffdf4e4e47fd46f7ff622fcfe88f6f44fffff00f0f404f0fc4ff0f400",
  "f2f622f2f400f0f704f8fd88f4f4f4f1f540f6f444fffffff1f551fffffffff410f4f444fffffff8fc8ff9",
  "fdf9f0f4c4fffc8ff131313002202240202f3f23fffffff0ff6f2024602226222020f0a00120fcffa8a545",
  "f4614f24f0f0206ffffff080212g12/644646aaeaeb444646ffdfdf020e43f002f2cddcce6464466ff646f",
  "5f44f44544644c4f65644466666664644fe4454f6cfdccef54f4fdddddf6f4446ffffff6c4456ffffff446",
  "4664544f6666f67444446g14/44f60d40f2086f02f84042f8f00f08406258c5f2cac89afaeaba0e400a185",
  "1028fd88afe6f661a50121f5117ffffff09401fffffff2e6322fcccce2a62630840429fdf9b0a4c02f850f",
  "2f00412f03402f00402f0f40ff04446f084f2f24f02f66666f2040bf01403ff9cfafccfcef03412fff406f",
  "fffffff0412fffffff0f422f6f446f6266ff00442ff9f9bf31d13f004f2100922222a22fffffffaf8af014",
  "86222aef202482a226a22020f2a201822efbaaa6f6ff6101a223f2b2fffffff5c4c76ffffffcf88ab464c6",
  "6666e6f4508729f9ffb371d33f008f2000402002002200042f0f00fffffff1595f30242026222f222000a0",
  "210028fd88a447f56fabaaf0f0416ffffff080012ffffff040002ffffffaaaaeb40004a9fdf9b022c02f88",
  "cfa11b3138deaabf38203f1f2ff01ef4323e6f303d20333b333038f0b0192038ffaab55df5fffffff2fa22",
  "7ffffff3f8213ffffff01820345c6fff3a267g12/139f13f182f3f2f22af2f22ff2f22af2f22ffafaeaf2f",
  "6fafffffff2f23af2f22af3f2fafffabafffffff2f22afff22efffffffef67efffffff2f26af7f77ff2f26",
  "bf3f27affffbbffff2af2f2fa14000f326f2ffffffff0f00f10406f3084ff12400f32222f12040f3f3f3ff",
  "fffff544f4ff4745f1f000fffffff58001fffffff11f11f54444f32227f10024f9fdf9f120f0fffffff040",
  "0024464462f02f2f4f44f64444f0594f2ffffff26232206000a1410128f998a444fffffffff0f0f06fffff",
  "f0c2112ffffff0400024744f62622630500f3bf9ffb060f06fc88fe1000421f2002300f42f0f00ff040421",
  "085f29ac88a3332221f0f0a123002ffffff544f4610f002ff4006ffffff98ff9ag18/3f226711115f9f9f9",
  "b1f0c42f200f22222f2ffffff322222ffff0f00604f22f6f202600222262202200a88b88aafbaaa446f46f",
  "4f4462f2f27ffffff082056ffffff4464464474f6222663ffffff9fbfbf022c0ff1f1f3g144/"]

/-- Packed bitset 47 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask47 : Nat := sunMask% [
  "g144/6676ffffffffececg14/74e6ff7fecfffffffff6eg30/7ffffffff6f7fffffffffe776ffffffffeef",
  "fffef6fffffffffefecffff66g17/dfff7f7fffff7df55f5ff5ff5dffffffff7f7dff7f7ffffffff57ffdf",
  "d5ffdg43/dfffdfdfffdfdfffdg155/eeffffffffeeeefffeefffffff7ee6fe7f7efefffffffeeffe7efee",
  "eg12/7effeefff7ffffffff7f7fffffffff7ef6fe7f7fffff7ffffe6feefffffffffefffff6feg144/77f7",
  "ffffffffeeefeffeg10/54c6ffffcdcffffffff6c6cfffffffffddcf464fcf56ffcfff55dfffffffcfdcff",
  "ffffff4c6eff66eeffffffffcf5fcfffffffdfddfffff4g27/dffff75dfffff4g10/7ffff757fffffdffff",
  "76g11/dg10/cg11/55g11/6ffffe4fffffffffefcfffff5fff76f6fffffffffccfeefffffffdceef5fd6fe",
  "dfdfdffffffff6c7fe45fefeffffff67efeef6ffeeg12/dcd6ffffffff66eeff64cefee6efefcdcfcedfdf",
  "ffcffecffffffe7ff7fffffffffdfdfffff7fffd77df5dd5g15/7d7dff775dfdfdddf55dfdff55fdffff7d",
  "fffffff5d55ffffffff7577ff5d5ddfffffffdd5fdfffffffdfdddffff7ff6g11/eg11/cfffdf7fefffff6",
  "fdfffffffffefdfdfffdfdfffdf4f6fff7f7fdg25/cfeg11/efffdf7g22/7f7feffffffffdfffffffffecc",
  "7ff75c7ff5f47fefffffff7f7ff6677fefffffff45ffe54fffeff77fffffffffe5g10/447fe5f5fffe66ff",
  "fdfdfffdfdg15/7676eefffffffcecfefefeeffcfcee5cfffefff4fffffffff6e6ef45f5eedffcef456ffe",
  "547ffeg24/cf67fee66efee66fefddffffdfffffcfefefffecfeg12/effffef7feffffffff7ffefeffffdf",
  "fffffff7fefe67ffdeffffff77ffdf77fffffffdffffffff6ffffeg12/effcdef7ffffeffffefffffffffc",
  "dffffcfff7g11/dddfffffffffddfdf77ffffffdg15/55fddfdfdddfffffff55dfdfffdddfffffff5ddg11",
  "/dfff55dddfffffffffdfdfffdfdfffddffffddffff7feg25/ddcfff5f4g11/cfcfffffffdfffcf7c4fef5",
  "d7fcg13/5cg23/effefdd5fdfdfffdfdfcfcfff5fffff7fffffffffefcfffffffffdf5fdf5fcfff7fffdg1",
  "3/cfffdfffffff4fcfdfffffffff5fdg21/5fff4f4fdfffffffcfcfffdfffdfcfefdfffcfff777ffffffff",
  "feceeeef7f6ffffffff5ff6fe7f66eefffffff7efce5d77ffdffeef747ffed4ffcfff7fdfffffff6e7efeg",
  "12/647eceeeefefcc6feeffffdfcfeefffffffeg21/7ffdd55dffdd5ffff5ddg13/5d7dffdffddffd5fdfd",
  "ddfdfff55dfffffff7df5ffffffffdd77ff5d5fffffffffdddfdg15/55ff6f7ffefffffffefeeefefefffe",
  "66eefee7feffeefefffffffeefeefe77fefffeffffffff7effffff77ffffffff6f76ffffffff6e67fefeee",
  "eeg27/6fefe76fffffffffceceffeffefffeccffce4ffff6fcg10/6cffc7ccffffcfffcefcfff7g18/4fff",
  "ffffffcg11/effffff6fcfffffdffffddfffffff777ffeg13/efeffffffff7eeefedf4cfffffffff6cffe6",
  "cfcfefffefe7f7fff545fffff7fffffffff5c5cfeffffffefeeff775dffe66fffcd5fffdfdfffffddffff4",
  "cfe6fffefffffffefffeefff6efffffff7ff7ffffffeeg12/6ff6eefffefffffffeffffeffff7ffffffffe",
  "ff6feg18/efffefefffeeffffffeffeeffffefeg14/cefffffeffcdefcfffeefffffecfffffffffcfcfdff",
  "ecffffeefdddfdg21/dfffffffffcdeeffcdceffffefeg13/dfdfdfffcefff6f6effffffffefeeff6f6eff",
  "efeeff6f6g15/6f6eff7f7g15/6ffeffff7fffffffffef6g11/7fff7fffffeffeg17/effff7fff67g16/6f",
  "fefff6feff4g17/ecg22/47fdfff5fdfffffffdc5fffffffffd5fffff4cfcffeefffdcffcfdfdfffdfcfeg",
  "151/77f7g15/7g10/5fdfffdfddg14/5775ffffffffdfdffffdffffff77ffffffffddg28/dd5fffdfdfffd",
  "fddffff55ffeffefeg10/eeffffefdd77ffffffffdf64effffffff7g16/456feeg18/cdf4feg12/457ffee",
  "77feg13/cfeceffff5g146/"]

/-- Packed bitset 48 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask48 : Nat := sunMask% [
  "g156/edg17/6g17/eg40/6g11/e7g16/eg54/7g20/dff7g10/57ffdfd7g46/dfffdfdfffdg188/eg17/eff",
  "fefeffeeg12/7g17/7g11/7ffffe7g12/effeeg17/eg156/efffeg14/5g32/ef4fffdf57ffdfffffdfffff",
  "ffcg11/4fffff67g10/efffcg50/5g35/7g23/cg65/dffeeg10/eg20/efffedffffeffffffe7fffef7g17/",
  "cg10/e7ffffe4ffffefffefddffffdfffffffffeffffffeg13/dg14/dffdg20/dfffffdfffffff57fffff7",
  "ffdfffffdfffffff5dg10/77g16/ddffdg31/eg11/cfffdg25/dfffdfdfffdf6fffffffffdg43/dg54/7g2",
  "2/77g11/5ffff57g29/7ffff5g11/dfffffdg34/eg11/efdg35/dfffeg35/eg13/dg21/eg12/eg41/6fffd",
  "fffffff77ffdf77g16/6g17/efffdfffffffeg51/dg25/55ffdfffffdfffffff77ffffffffdfffffff5g17",
  "/75ffdg332/dffeg35/ee5dffffdfffef74fffef7ffdg31/64ffcfffffffccffeeffffdg12/eg161/effff",
  "fffeffeefeg17/effeeg18/7g17/eg11/6efffeffffeg59/dg23/dffdffdffffffffdg35/dg20/dfffffdg",
  "44/eg21/efffffefffffe7fffff77g17/eg64/efffeeg36/6fffeeg30/eg23/efffefffffeeg17/eg24/cg",
  "29/dg11/dg35/cfffffcg51/eg38/7g17/7g17/eg17/7ffffffffeg17/eg38/cg17/eg26/dfffffdffffff",
  "fdcg10/ddfffffdffdffffffffeffffdg227/dg53/ddffffdg41/dg41/67g22/cdg16/45ffffefffeg17/e",
  "g151/"]

/-- Packed bitset 49 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask49 : Nat := sunMask% [
  "g144/667fffffffffeffeg15/6e6g16/eg51/ef7g27/efefffff76g17/dg12/dff7f7ff7ff5dg11/dg14/7",
  "ffdg59/dg162/eg26/eg17/effefefefeg13/efffeg14/7g14/eff7fffff7g24/6feg144/77g14/eg14/4f",
  "6fffffdcg10/eg11/dcfe6ffdf76ffeg13/eg11/6fffff66g25/dg39/5g35/77g22/dg24/7g15/efffffff",
  "7ffff6g14/eeffffffffcfeg21/effefffffefffffff7fffff6ffeeg13/cg10/efefffe6eg17/dg14/eg26",
  "/7fdffdd7g16/dfdfffffdfffdfdff7ffdff77fdg13/7f77ffffffff7f7fff7f7g23/dfffffffff6g11/eg",
  "19/efffffffdfffffffffefdfffffdfffffdfef6fffff7fdg68/7fffeg18/efcffff5cfff7ff7feg12/eef",
  "ffefffffff45ffe76g30/4ffeffffffff7g11/dg30/cfeg11/efdfffffffcg11/efffdfdfffffefffdffff",
  "fffffeg29/eeffeg31/eg12/effffeg15/effffffdg13/effffefffffff7ffdf77fffffffdffffffff7g17",
  "/eg26/cfffffffff7g24/dfdg26/dfddfffdddfffffff77ffffffddffffffff7g13/dfff77g24/ddfffffd",
  "ffff7g28/ddfff7g13/cg13/cffcdfff7f7g59/cg153/777g64/57ffff7ffdg31/77g180/7g22/effeffee",
  "7fffffeg23/effffffff7g17/eg11/6f6fffffefeg28/6fffe7g12/cg10/efdffce4g21/cfcdffffcfffce",
  "fffff7g18/6g36/dffffdffffffff77g31/eg19/eeffcfefffefeff7fff777g18/efeffffffeg32/dffff7",
  "dg170/efffffffefffffffcfffffffffcfcfffffcfffffffffdfdg31/efefffefeg23/dg10/6g13/eeg11/",
  "eff7feg39/6ffeg14/efeg42/effffffffe7g23/7ffffdg18/dg22/e7fdfffdg10/e7g41/cfeg151/77g37",
  "/dg28/dg59/dg11/7dfffffffeg20/7g12/5eg26/56ffeg19/df7g14/777fffff7g17/efeffff5g146/"]

/-- Packed bitset 50 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask50 : Nat := sunMask% [
  "g174/7ff7g47/7g22/7g35/77g17/dfff7g10/57f5fffff5dg25/d7ffdfd7ffdg49/dfffdfdg188/7g47/7",
  "g28/7g11/7g18/7g147/7g29/5f7fffffdg23/dffffffff57fffffff7ffffffffdg11/5dffff77g22/dg36",
  "/dffff75ffffffdg23/dg17/dg10/dg11/ddg11/7fffff7g17/7g28/dffffdfffffffffdg13/dg12/7ffff",
  "f7g17/dg17/dg16/dfffffdg26/dfffffffffdffdf5dd5g16/dfdffffddfffdddfd7ffdff77fdffff7ffff",
  "ffff5f77fffffffffdffff5dfddfffffffff7fffffffffdfddfffff7g40/7fdg11/dfdfffffffffdfdf7ff",
  "fff7fdg25/dg55/dg11/dfff7ff7ffffd7g28/5fff5fffffff77g22/5g11/7fffffffffdfdg30/dfffffff",
  "ffdfdfffdfffffff5g15/dfdfffffffffdg73/dg21/7g149/dffdf7g27/dfffffdfffffff57g16/5g17/77",
  "g323/77g16/7g10/7g21/dg14/57ffff7ffdg15/7g15/75g12/7fffffffdg51/7g29/7g11/7g27/7f7g29/",
  "7g36/7g38/7g17/7ff7ffffffff7g38/7g17/dg11/dfffdf7g21/dfffffffdfffdffffff7g18/7ffffffff",
  "fdg18/7g23/7g27/7fffffff7g18/dg10/7fffdfffffff7g11/7g15/777fffff7fffffffffdffffffffdff",
  "ff7dg32/7ff7g47/7g11/7g74/dg15/dfffffffffdfffdfffdfffffffdfdfdg31/ddffffdfdg23/dg155/7",
  "g47/dg23/7fffff5g21/ddfffffddfdg15/dfffdfdg191/ddg28/dg11/77g40/7g17/7dg70/7g22/dg24/7",
  "g24/5g146/"]

/-- Packed bitset 51 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask51 : Nat := sunMask% [
  "g234/7g83/d7g34/d7ffdfd5g52/dfffdg476/7g40/77g28/7dffff77g59/dfffff7g22/7g12/7g23/dg11",
  "/dg53/dg40/5dg11/7fffff7g17/dg10/7fffff77fffff7g10/dg185/dfffdg25/dfffdfffffdfdfffff7f",
  "ffdg92/dfffff7g22/7g12/5ffff55g29/dg11/7g10/dg84/5fffff5g41/7g82/7g12/7ffff77g41/7g53/",
  "dffdff7g22/5fffdfffffdfffffff55ffdfffffdfffffff5dg16/77g20/dg187/dg23/dfffdfffffffdfff",
  "dg11/dg25/5fffdg13/dg30/dg16/dg23/5g12/dffffd5ffdg31/75ffdg17/dg247/7g11/7g54/dg14/dg2",
  "6/dg14/dg32/dg94/7g17/55g16/ddg16/77fffff7g10/dg71/7g113/ddg28/dg11/ddg34/ddffffdg261/",
  "dfffffffddg10/ddfffffdffdg409/ddg16/55fffff7g172/"]

/-- Packed bitset 52 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask52 : Nat := sunMask% [
  "g144/666ff6fff6f6g12/7f7fff66e6ffffffff6ffff6fffffeg11/eef6ff6g30/ef6g15/effefeffffff6",
  "76ff7f676f677fffffff5dffffffff7ffff7dffdf57f5ff5ff5df77fffffffdg14/dfffdg52/dffffffdf5",
  "ffffffdg150/7ff6g13/eg12/e6fffffffeff77f7fffffefefefeg15/6feg13/e6g14/6fe7ff7g11/6g13/",
  "ef6feg144/55fffffff6dffffffff6g11/4f6ffeffdcg10/cfffefccffffdcfffffff5ff4eg13/effeffff",
  "ffff4fffff66g10/ceg10/57fdffffffff6f7ffffffcf7g12/7dffff75ffffff7g12/cg11/effff7ff7fff",
  "ffffffdfffffffffdg10/7g13/7ff7fffcf7ffffff6f7cf7fd7df7f6effffffff6g13/ccfefdfffffdfdfd",
  "7e6efe6fffffeffffffdfdfdffffff7ffffe6ffdfffffffffeefff6ffffffcfcfffecdfc7fffff7fffffeg",
  "13/efff6fffffffffecg11/effeffcecdccg17/ddffefccfdfddcecfffdefffeeeffdfffffffffcecffeff",
  "ffffcfeffeccdccfffffffcdfcfeffffffcfcdeffcdcff666fefffffdg19/6fefffff7fcf766fefffffdfd",
  "cffcfdfffcfcf6fffffffeg25/5f7g15/ddg17/6ffff667ff6fffff7fffffffeffff6ccfff75d7ff4fd6f6",
  "677ef6ffffffeefefeffffffffdfff5ff7f7g24/5f4ff6fffffff777f7ffffffffdg10/cdefe44fffeg13/",
  "6fffffdffff6df5fffff5fffffffeffffffddfdfedfffffdfffff7ffffeg24/cffffec4fdfffff7ffddf5g",
  "29/ef6fffffff7g13/eff6ffffe6ffff6ffffffeffffeg12/7ff6g14/7ff7f7g12/effffffff7ffeff6g11",
  "/eg10/6ff7fffff7g14/6fc76ffefffffdcg16/ddfdffcdfffffff5ffdfffffdffffffff4f6ff7ffffffff",
  "6ff74fffd7ff7ff7fffff7ffffffff7dfffffcffff4fc7ffffd7g18/cdcfff6f5fff7f7ff7ffffcfffffff",
  "dfffcfef5fd75f7fdg25/5f5g15/ddg12/4ffffdg148/775fd7ffffd7g18/7g11/7777f7g10/dfffffffff",
  "5ff7fff7dg15/77f7g12/75dg10/df7ffffdfff77fff7ffffffeffffefffff6g12/6efff6ffefff7f7fffe",
  "eeffeffffffeffffefffffeff6g21/eefffeffffff6fffff6f7ff7fffffffefff7g14/7ff6fdffffffffe7",
  "fffffffeffff4cffe7fcf7ffcffcdffefefffffefffffdffdffcffffffff5ff5dffffdffffffff6ff6ffff",
  "ffff6ffff7fcfccg19/5ffff7fcfdfff75ff7g13/6ffffff6fdff6c6fffffffff666fffffffffefedfffde",
  "ffffcfffff76g16/c6g13/7fffffff777fffff7ffffdfdff75ff7f67ef7f5ffe6fffeeg19/6ffeffdf7fff",
  "77fff7ffffeeeffcfffffeeeff7ff75f7ff7g14/7ef6ffffffcfffff477fe7f77ffffdg11/7fdf7fd7dg14",
  "6/dfffdfffffeg13/4fffef67efffffdfcff7g10/cfffcfdfffffdfdfdg21/efffffffffcfcfff45dg21/7",
  "7dffff5dg147/5c5fffffffeffffffffeffef7f7fff7ee6ff5ff6dffe6feffffcg22/74dfffddffffffff7",
  "eg24/7g11/dfff5f4feg151/57dff7fff5d7fffffff7g13/5ffdfdddg11/dg13/dfdfff5ff5d7g41/7dff5",
  "ffffdfff5ffff7ff5dffffeffeg19/dg18/6fe6fffdfffdfcfefffeeeff6ff6g19/d66f6ffffffffeff6ff",
  "7ef7f777f7g13/76feff5f5f7g144/"]

/-- Packed bitset 53 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask53 : Nat := sunMask% [
  "g144/666ff6fff6f6g12/7f7ff766e6ffffffff6ffff6fffffeg11/eef6ff6g30/ef6g15/effefeffffff6",
  "76ff7f676f677fffffff5dffffffff7ffff5dffdf57f5ff5ff5df77fffffffdg14/dfffdg52/5ffffffdf5",
  "7fffff5g150/7ff6g13/eg12/e6fffffffeff77f7fffffefefefeg15/6f6g13/e6g14/6fe7ff7g11/6g13/",
  "ef6feg144/55fffffff6dffffffff6g11/4f6ffeffdcg10/cfffefccffffdcfffffff5ff4eg13/cffeffff",
  "ffff4fffff66g10/ceg10/57fdffffffff6f7ffffffcf7g12/7dffff75ffffff7g12/cg11/effff7ff7fff",
  "ffffffdfffffffffdg10/7g13/7ff7fffcf7ffffff6f7cf7fd7df7f6effffffff6g13/ccfefdfffffdfdfd",
  "7e6efe6fffffeffffffdfdfdffffff7ffffe6ffdfffffffffeefff6ffffffcfcfffe4dfc7f7fff7fffffeg",
  "13/efff6fffffffffecg11/effeffcecdccg17/ddffefccfdfddcecfffdefffeeeffdfffffffffcecffeff",
  "ffffcfeffeccdccfffffffcdfcfeffffffcfcdeffcdcff666fefffffdg19/6fefffff7fcf766fefffffdfd",
  "cffcfdfffcfcf6fffdfffeg25/5f7g15/ddg17/6ffff667ff6fffff7fffffffeffff6ccfff75d7ff4f56f6",
  "6776f6ffffffeefefeffffffffdfff5ff7f7g24/5f4ff6fffffff777f7ffffffffdg10/cdefe44fffeg13/",
  "6fffffdffff4df5fffff5fffffffeffffffddfdfedfffffdfffff7ffffeg24/cffffe44fdfff7f7ffddf5g",
  "29/ef6fffffff7g13/6ff6ffff66ffff6ffffffeffffeg12/7ff6g14/7ff7f7g12/effffff7f7ffeff6fff",
  "ffffff7feg10/6ff7fffff7g14/6fc76ffefffffdcg16/ddfdffcdfffffff5ffdf7fffdffffffff4f6ff7f",
  "fffffff6ff74fffd7ff7ff7fffff7ffffffff7dfffffcffff4fc7ffffd7g18/cdcfff4f5fff7f7ff7ffffc",
  "fffffffdfffcfef5fd75f7fdg25/5f5g15/ddg12/4ffffdg148/775fd7ffffd7g18/7ff7ffffffff7777f7",
  "g10/dfffffffff5ff7fff7dg15/77f7g12/755g10/df7ffffdfff77fff7ffffffeffffefffff6g12/6efff",
  "6ffefff7f7fffeeeffeffffffeffffefffffeff6g21/eefffeffffff6fffff6f7ff7fffffffefff7g14/7f",
  "f6fdfff7ffffe7fffffffeffff4cffe7fcf7ffcffcdffefefffffeffdffdffdffcffffffff5ff5dffffdff",
  "ffffff6ff6ffffffff6ffff7fcfccg19/5ffff7fcfdfff75ff7g13/6ffffff6fdff6c6fffffffff666f7ff",
  "fffffefedfffdeffffcfffff76g16/c6f7g11/7fffffff777fffff7ffffdfdff75ff7f67ef7f57fe6fffee",
  "g19/67feffdf7fff77fff7ffffeeeffcfffffeeeff7ff75f7ff7g12/7f7ef6ffffffcfffff477fe7f77fff",
  "fdg11/7fdf7f57df7g144/5fffdfffffeffffffff7ffff4fffef67efffffdfcff7g10/cfffcfdfffffdfdf",
  "dg21/efffffffffcfcfff45dg21/77dffff5dg147/5c5fffffffeffffffffeffef7f7fff7ee6ff5ff6dffe",
  "6feffffcg22/74dfffddffffffff7eg24/7g11/dfff5f4feg151/57dff7fff5d7fffffff7g13/5ffdfdddg",
  "11/dg13/dfdfff5ff5d7g38/7ff7dff5ffffdfff5ffff7ff55ffffeffeg19/d7g17/6fe6fffdfffdfcfeff",
  "feeeff6ff6g19/d66f6ffffffff6ff6ff7ef7f777f7g13/76feff5f5f7g144/"]

/-- Packed bitset 54 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask54 : Nat := sunMask% [
  "g144/6e6ffefff6feg18/e6f6g32/ef6ffeg30/ef7g15/effffeffffffefefffff76fefffffffff5g14/7f",
  "ffdff7f7ff7ff5g30/dg59/dg189/eg22/efffeg32/7g14/efe7g14/eg15/6feg144/7ffffffff6g21/4f6",
  "fffffdcg17/cffffdcg11/eg25/6fffff66g10/eg14/dg32/7ffffff5g36/7g22/dg10/7g13/7g15/effff",
  "fff7fffffeffffffffeg14/cg13/dg35/eeg24/efdfffeeffeg30/eg28/dffdddg24/dfffdddfffffdg21/",
  "dg28/dg12/ddfffffdffffeg27/efefffffffcg23/cg84/eg18/7g11/7ff6feg12/eefffeg12/7g29/7fff",
  "feg33/efffefffeg24/edfffffffdg15/dfffeg17/eg29/eeeg11/dg31/efeg21/eg20/effffeg12/7g17/",
  "7g17/eg11/eg14/eg36/dg10/ddg17/dffffddfffffff7ffffffffdffffffff7g17/7g32/dffff6g28/ddf",
  "ff7g27/cfef5fff7f7g46/dg12/cg153/7f7g65/7fffffffdg31/77g11/dg58/7g71/7f7g29/7g27/6effe",
  "ffcf7fffffcdg22/cffffffff7g29/efffffffffeg28/dffff7g23/6fdffef6g24/dffffeffffefffff7g1",
  "8/7g36/dfffffffff7ffffffffefffeg20/effeg20/effffffffefeff7fff7f7g35/7fffff7g18/dffff7d",
  "g170/efffffefefffffffcg17/cfffffffffdfdg31/efcfffeg25/dg154/e7g23/7g13/dg33/7fdfffdg35",
  "/7g171/7ffffffff5g23/5fffffddg27/dfff7fffdg51/dg11/7dffffeffeg49/dfffeffffeeff6ffeg19/",
  "df7g10/effeff7fffff7g17/efeffff5g146/"]

/-- Packed bitset 55 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask55 : Nat := sunMask% [
  "g149/efff6feg35/eg18/effffeg30/eg17/effefeffffffeffffffff6feg39/5g30/dg59/dffffffffdg5",
  "82/7g88/dg24/7g15/ef7fffff7g14/eg14/cg13/dfeeefeg15/dfdg37/efdfffeeffeg30/eg25/effdg26",
  "/effcfffdfceeffffeg20/dfffffffffeffffeeefeffffffffeffefeffffffefcfeffddeffff6fffffffdg",
  "32/e6feffffffffeffcfffffcg74/7g40/eff7ffeffeffffffffeeg59/7f7g23/efffffffeg33/dg15/dff",
  "feg47/ee6g43/eg26/efffffeg65/effffffff7ffeff6g22/6g37/cg17/dffffcdg16/dg10/7g11/7g36/d",
  "ffff4fcfffffdg53/cfef5fdfff7g59/4ffffdg150/5fdg40/7g12/dfffffffff5fffffffdg16/7g15/7g1",
  "3/7ffffdg20/eg18/eefffeg24/effffeffffffff7g33/efffffef7g10/eg18/7ffeg24/eeffefffffffef",
  "fcdffefeg17/cg29/7g45/dfdg28/efdg14/eeg17/dfffffdg59/dfdfffdg18/eeg52/eefff7g46/77g18/",
  "dffff7dg150/dfffffeg29/cg13/efffcfffffffffdfdg31/efcfffe7g24/dffffddg149/5fffffffeg15/",
  "7g12/6dfff7g29/7fdfffdg35/7g173/dffffff5dg28/ddg27/dfffffffdg51/dg11/5fffffeffeg38/efe",
  "efffffffdfffeffffeeff6ffeg19/dg12/effeff7ffff77g17/7feffff5g146/"]

/-- Packed bitset 56 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask56 : Nat := sunMask% [
  "g149/eg59/eeffffeg30/eg17/effefeffffffeffffffffefeg36/dffdg26/dg63/dfdg668/dfffffffffd",
  "g31/cffffffffeffeg180/ceg25/effffffdfcecfffdeg18/cecffeffffffffeffeccdeffffffffcdfefef",
  "fffffcfcfeffffefffeefeg49/deffffffffcg55/ddg58/dg17/eg17/dg29/dg42/cfffeg13/eg19/dg14/",
  "ddfffeffffffdg35/cffffeccfdffffffffdffdg61/eg12/eg53/eg11/effeg46/efcg11/cg17/dffffddf",
  "ffffffdffdfffffdffffffffcfeg42/dfffffdffffcfcg59/cfefdfdfdfffdg25/dfdg29/cg155/dfdg53/",
  "dfffffffffdfffffffdg32/dg11/dg46/eg29/effffefffffeffeg33/efffffeg12/eg21/eg24/cfffeg34",
  "/cg26/eg20/ccg19/dffffffffdg28/eg41/cg23/cg56/eg30/dg26/efeffffffdg35/eg26/dfffffdg150",
  "/dg23/eg11/cg13/cfffcfffffffdfdfdg21/efffffffffcfcfffcddg23/dg155/dg72/ddfffddg208/dg3",
  "3/dffdg26/dfffffdffdg65/dffffeffeg49/dfffeffffffffeffeg23/effffffffeffeg33/dg146/"]

/-- Packed bitset 57 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask57 : Nat := sunMask% [
  "g174/7ff7g70/7g35/77g21/7ffff7fffff57f5fffff5dg25/dfffdg59/dfdg157/7g30/7g58/7g17/7g30",
  "/7g314/7dffff75g59/dg10/7g37/7g28/dffffdfffffffffdg68/dg62/dg28/ddfffdddfdfffdg19/dfdg",
  "15/dddddfffffffddfdffffffffdfddfffffdg40/7fdg13/dfffffffffdg37/df7g15/dg47/7fdfff7fd7f",
  "fffd7g28/dfff5g29/5f5g11/7g11/dg15/ddg23/dffff7dfffffff5g14/ddfdffffffffdg35/dfffffddf",
  "dffffffffdff5g39/7g152/df7ffffffffddg16/ddffffddfffffff5ffdfffffdffffffff5g44/dfffffdg",
  "291/77fdg63/7fffffffdg15/7g16/5g11/dg46/7g13/7g29/7g39/7f7g29/7ffffdg22/5dfffffdf7ffff",
  "fddg16/dfffffdg17/dffffffff7ff7g17/ddg19/dffffffffdg35/7g59/7g29/7g88/7fffdg35/777ffff",
  "77ffffdg13/dffff7dg146/dfffdg35/dg13/dfffdfffffffdfdfdg31/dfffffdddg23/dg153/dd5g23/7g",
  "47/7fdfffdg35/7g15/dfdg153/dfdg30/5ffffddg26/dfdfff5ffdg44/dffdffffdfffdfffffff7dg27/d",
  "g29/dfdg10/7g22/dg23/77g24/5g146/"]

/-- Packed bitset 58 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask58 : Nat := sunMask% [
  "g13/0g10/c8ffff54fffff4fffffeffff44ffff5g17/75ffff51ffff40g10/c9ffffcfffff40ffff62ffff",
  "48ffffcg11/e3g16/40fff8ffffffeaffaa44ff38f4ff4ce6fffe40ff484fff4cfffffff6fffe5ffff971f",
  "f1940ff0860ff08d9ffff62fffaf0ffff42ff0a4fff0affffffc6ff09c3ff08g12/c2fff0ffffffc8fff84",
  "4fff1fcfff4e6fff641fff04ffff45ffff146fff455fff5f9fff175fff5fcfff8ccg10/51fff1ffffff4ff",
  "ffcdbfff9c2fff1d3fff0g13/2ff22fffffffaffeaf6ff32f6ff66f6fff6f2ff62ffff66ffff2ff6ff2ff3",
  "ffffffff33f2ff22g13/2fff2f2ff22f2ff2afaff2afaff22feff67f3ff22g12/72ff22fffffffaffaa76f",
  "f32ffff66f7fff776ff667fff667fff6fffff3773fff373ff3376ff667fff6affffff72fff27bff7372ff3",
  "27aff2af2ff22f2ff23f3ff22g12/62ff22ffffffeeffaa66ff32feffefe7fff662ff66efffef6fff2666f",
  "f2f73fff373ffb362fff663ff23eaffff62fff262ff2f6affa26fff2a62ff66ffffffe7ff66g24/e9ffa86",
  "5ff30f5ff64fffffe65fff4ffffff6fff2065ff2471fffffdffb9e1ff206fff20e9ffff61fff063ff32fff",
  "fff7fff3ffffffff3ff21e1ff20g24/ccff8c45ff14f4ff44e6fff65cff446fff664ffff445ff0455fff5f",
  "fffff54ff1464ff04ccffff64fff4ccff8cffff665cff5f46ff04c6ff05d5ff15g12/40ff00ffffffc8ff8",
  "8efff50fcffcce6fff644fff44fff446fff22ffffffd1fff1ffffff44ff44f0ff0fc8ffff40fff240ff444",
  "3ff0648ff0852ff40c2ff01ebff22g13/0ff80fffffff8ff8f44ff5ff4ff44e6fff648ff404fff4fffffff",
  "55fff5f3fff155ff1144ff5f60ff00d8ffff60fff0g12/48ff1852ff00d2ff01effff2g12/4ffff1ffffff",
  "cfff994fff11ffffddfffff77fff734fffd54fff91ffff555ffff5g10/116fff11dfffff6ffff9ffffff4f",
  "ff134fff394fff11cfff13efff11g12/55ff11ffffffddff9955ff1ff5ff5df7fff777ff735ffff55fff11",
  "55ff5555fff175ff9155ff11ffff9bfffffff5ffff77ff3357ff135dff195fff11d7ff13d5ff91g13/2ffa",
  "6fffffffaffaaf6ff32f6ff66fefffef6ff66g10/23f6ff26f3fff3g10/2ff2ff22fafffffffff2fffffff",
  "2ff22ffff2af2ffa2f2ff2ff3ff22g12/51ff1ffffffff9ff9f7fff7ffdffdff7ffff51ffff7fffdf5fff1",
  "f55ff1f51ffff55ff1ff1ff1f71ff1fdbg10/5fff1f53ffff5dff5f5fff9fd7ff1g32/8ff8866ff36fffff",
  "fe6fff64fff404fff444fff9044ff0551fff951ff1158ff9f60ff20cfffff5ffff060ff0042ff82ffffff4",
  "2fff0c2ff09c1ff40g12/d8ff88ffffffdcff88dcff98f4ff44f7fff753fff05fff445fff0254ff2c55fff",
  "551ff11ffffff70ff04dfffff72fff6ffffffd2ff0358ff08d2ff01d6ff65d1ff15g12/5fff4g11/ea5fff",
  "11ffff45g10/40dfffcc7fff225fff847ffff75fff555fff00ffffffdfffff5ffff15fff12ffffff5ffff8",
  "dfffa8ffff23ffff08g12/c8ffc8ffffffc9ff884fff18f4ff44e6fff641fff04fff644fff0444ff0451ff",
  "f1ffffff72ff0060ff00f9ffff41fff060ff1f42ff024cff6c42ff4cc6ff45c1ff00g12/eaff22ffffffcc",
  "ffec6cff50fcff44fffff748ff404fff464fff044cff04d9fff979ff11c8ff8868ff00cfffffeafff248ff",
  "004aff02d8ffca4affffcaff01cdff44g12/66ff76fffffffaffaa66ff36f6ff6ee6fff662ff62ffff777f",
  "ff26ffffff73fff773ff3be2ff2262ff22eaffff62fff272ff22ffffff6aff3a62ff32e2ff23efff22g12/",
  "44ff4cffffffccffcf66fffeffff4cffffffccff4c4fff4c4fff4c44ff4cf5fffdffffff44ff6cecffeccc",
  "ffff44fffc57ff5dd7ff5fccffcec6fffcd7ff5fc5ff4cg12/40ff08g12/66ff32fcff44ffffff40ff404f",
  "ff444fff0044ff0451ffff51ff1f40ff0470ff80c8ffffc0fff044ff0f46ff5edfff1fc2ff00c2ff01c1ff",
  "f0g12/66ff2ag19/effeee6fffe66ff6a6fffeeffffff66ffff77fffff7ff3b6eff2a66ff2afffffff6fff",
  "a66ff2aeeffaafeff2affffffeefffbe7ff2ag12/50ff01ffffffc8ff8964fff3f4ff45e6fff748ffc15ff",
  "f4fefffbb54ff0555fff551ff1140ff0160ff81d9ffff44fff542ff01cfff8bffffff4aff01c2ff01c5ff4",
  "5g13/0ff20ffffffe8ffa864ff30ffff64e6fff662ff636fff646fff2075ffff71fff17fff3160ff2060ff",
  "a0fcffff6ffff071ff3162ff226cff2c6fff20e6ff21g18/58ff14fffffffeffbefcff54fcff54fefff658",
  "ff547fff55ffff367eff367fffffd9ff1d58ff147cff54daffff5dfff558ff545bff17d8ff9e5eff74daff",
  "1fdbff14g156/44ff44ffffffc8ffc9fffffffdffcce6fff6ffffff6ffff6ffffff4cff5471fff1dfffd94",
  "0ffc8ffffffc8fffff0fff040ff404aff4259fff9cfff40cfff41cffff8g24/c9ff8g11/6fe7ffff61ff4f",
  "6fffefffffff4fff0f51ffffffff1f4fff0f61ff0fcbg10/41ff2f43ff0fffffffe3ff2fc3ff0fd9g16/60",
  "ff01ffffffefff8865ff50f4ff44e6fff668ffc0efffcc6fff0074ff4471fff1ffffff60ff006fff64eeff",
  "fff1ffffe1ff2462ff066fff0862ff14f3ff11e3ff00"]

/-- Packed bitset 59 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask59 : Nat := sunMask% [
  "g13/0g10/c8ffff44fffff4fffffeffff44ffff5g17/51ffff51ffff40g10/c8ffffcfffff40ffff62ffff",
  "48ffff4g11/e3g16/40fff8ffffffeaffaa44ff18f4ff4ce6fffe40ff484fff4cfffffff6fffe5ffff951f",
  "f1940ff0860ff08d9ffff62fffaf0ffff42ff0a4fff08ffffffc2ff09c1ff08g12/40fff0ffffffc8fff84",
  "4fff1f4fff4e6fff640fff04ffff45ffff144fff455fff5f1fff151fff1e8fff8c8g10/51fff1ffffff4ff",
  "ffcdbfff9c2fff1c1fff0g13/2ff22fffffffaffaaf6ff32f6ff66f6fff6f2ff62ffff66ffff2ff6ff2ff3",
  "ffffffff33f2ff22g13/2fff2f2ff22f2ff22faff2af2ff22f6ff67f3ff22g12/72ff22fffffffaffaa76f",
  "f32ffff66f7fff776ff667fff667fff2fffff3773fff373ff3376ff667fff22ffffff72fff273ff3372ff3",
  "27aff2af2ff22f2ff23f3ff22g12/62ff22ffffffeaffaa66ff32feffefe6fff662ff62efffef6fff2266f",
  "f2f73fff373ff3362fff262ff23eaffff62fff262ff2f62ff226fff2a62ff22ffffffe7ff66g24/e9ffa86",
  "5ff30f5ff64fffffe65fff4ffffff6fff2065ff2471fffff9ffb961ff206fff20e9ffff61fff063ff32fff",
  "fff7fff3fffffffe3ff21e1ff20g24/ccff8c44ff14f4ff44e6fff644ff446fff664ffff444ff0455fff5f",
  "fffff44ff0464ff04ccffff44fff4ccff8cffff664cff1f46ff04c6ff05d5ff15g12/40ff00ffffffc8ff8",
  "84fff10fcffcce6fff644fff44fff446fff22ffffff51fff1ffffff44ff4460ff0fc8ffff40fff040ff004",
  "2ff0248ff0842ff00c2ff01e3ff22g13/0ff00fffffff8ff8f44ff5ff4ff44e6fff640ff404fff4fffffff",
  "55fff5f1fff151ff1144ff4f60ff00c8ffff40fff0g12/48ff1842ff00c2ff01effff2g12/4ffff1ffffff",
  "cfff994fff11ffffddeffff77fff734fff554fff11ffff555ffff1g10/116fff11dfffff4ffff1ffffff4f",
  "ff134fff194fff11cfff11cfff11g12/55ff11ffffffddff9955ff1ff5ff55f7fff777ff735ffff55fff11",
  "55ff5555fff155ff1155ff11fdff99fffffff5ffff77ff3357ff135dff195fff11d7ff11d5ff11g13/2ff2",
  "2fffffffaffaaf6ff32f6ff66fefffef6ff66g10/23f6ff26f3fff3g10/2ff2ff22fafffffffff2fffffff",
  "2ff22ffff2af2ff22f2ff2ff3ff22g12/51ff1ffffffff9ff9f7fff7ffdffdff7ffff51ffff5fff5f5fff1",
  "f55ff1f51ffff51ff1ff1ff1f71ff1fd9g10/5fff1f53ffff5dff5f5fff1fd3ff1g32/8ff8866ff32fffff",
  "fe6fff64fff404fff444fff0044ff0551fff151ff1140ff0f60ff00cfffff4ffff040ff0042ff02ffffff4",
  "2fff0c2ff01c1ff00g12/d8ff88ffffffd8ff88dcff98f4ff44f7fff750fff05fff445fff0054ff0455fff",
  "551ff11ffffff70ff00dfffff72fff2ffffff52ff0358ff0852ff01d6ff45d1ff11g12/5fff4g11/aa5fff",
  "11ffff45g10/40dfffcc7fff225fff047ffff75fff555fff00ffffffdfffff5ffff15fff10ffffff5ffff8",
  "dfff88ffff23dfff00g12/c8ff88ffffffc8ff884fff10f4ff44e6fff640fff04fff444fff0044ff0451ff",
  "f1ffffff40ff0060ff00f8ffff40fff040ff1f42ff024cff4c42ff00c6ff45c1ff00g12/6aff22ffffffcc",
  "ffcc4cff10fcff44fffff748ff404fff444fff004cff04d9fff959ff11c8ff8868ff00cfffff6afff248ff",
  "004aff02c8ff884affffcaff01cdff44g12/66ff66fffffffaffaa66ff32f6ff66e6fff662ff627fff776f",
  "ff22ffffff73fff373ff3362ff2262ff22eaffff62fff262ff22ffffff6aff3a62ff32e2ff23efff22g12/",
  "44ff4cffffffccffcf66fffeffff4cffffff44ff4c4fff4c4fff4c44ff4cf5fffdffffff44ff4cecffcccc",
  "ffff44fffc55ff5d57ff5fccffcc46fffcd7ff5dc5ff4cg12/40ff00g12/66ff32f4ff44ffffff40ff404f",
  "ff444fff0044ff0451ffff51ff1f40ff0060ff00c8ffff40fff040ff0f46ff565fff1f42ff00c2ff01c1ff",
  "f0g12/66ff2ag19/effeee6fffe66ff6a6fff6effffff66ffff77fffb77ff3b66ff2a66ff2afffffff6fff",
  "a66ff2aeeffaafeff2affffffeefffbe7ff2ag12/40ff01ffffffc8ff8944fff1f4ff45e6fff740ff414ff",
  "f4fefffab44ff0555fff551ff1140ff0160ff01d9ffff44fff540ff01cfff8bffffff42ff01c2ff01c5ff4",
  "5g13/0ff20ffffffe8ffa864ff30ffff64e6fff662ff636fff646fff2075ffff71fff17fff3160ff2060ff",
  "20fcffff6ffff071ff3162ff2268ff286fff20e2ff21g18/58ff14fffffffaffbefcff54fcff54fefff658",
  "ff545fff55ffff367eff367ffff759ff1558ff147cff54d8ffff5dfff558ff145bff17d8ff9c5eff54daff",
  "1fd9ff14g156/44ff44ffffffc8ffc9fffffffcffcce6fff6ffffff6ffff6ffffff44ff4451fff1dfffd94",
  "0ff40ffffffc8fffff0fff040ff4042ff4259fff94fff40cfff41cffff8g24/c9ff8ffffffff7ff6fe7fff",
  "f41ff4f6fff6fffffff4fff0f51ffff5fff1f4fff0f61ff0fc9g10/41ff0f43ff0fffffff63ff2fc3ff0fd",
  "1g16/60ff01ffffffefff8864ff10f4ff44e6fff660ff40efffcc6fff0064ff0471fff1ffffff60ff006ff",
  "f44e8fffff1ffff60ff0062ff026fff0862ff10f3ff11e1ff00"]

/-- Packed bitset 60 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask60 : Nat := sunMask% [
  "g13/ag17/efffffeg11/eg65/afffffag17/bg32/bff6g59/6ff1g20/6g26/7g14/eg17/efffdfefffeg17",
  "/cg11/dg59/dg11/eg13/affag12/bfefffbg13/eg14/eg38/eg14/abfefffbfaffabfeg23/3ff7fffffff",
  "fbfffffffffaffff77fffffff6ff7ffffff6ffff6ffffff7g23/efffffffefffafffffbf3fffbfafffefff",
  "ffff2ff67f3ff73g13/6g14/bbfefffefeg11/6ff7g11/66feg27/7fffffffefffafffffffeffa3fffffbg",
  "82/66fffff7g22/66g17/eg22/77fffff6g28/9ffffffff7ff7g11/dg17/dg20/6ff1g32/6ff9ff7ff3g23",
  "/4g18/6ffffdeg17/6ffffeg29/4g12/effff7ff7ffe7fffffff7fffeg10/76g16/9ffffffffbffdg42/5g",
  "22/17g25/bfffbf3ff93fbffbbfffff3g28/99fffff3g23/dffffdfffffd5g22/95g11/9g10/bbfffff9ff",
  "ffbfffffbbffffbg302/bg26/dg26/7ffdg20/7ff3g17/5ff3g17/7ff3g35/ddf7g27/5ffffdg26/7ffe5g",
  "16/ddfffff7fffffff7fff5f7ff6g20/affcg12/9g10/57fffffff7g14/66feffecg19/2ff44g19/2ffb3f",
  "effecf6ff81f6ffefffff37g304/eg23/dg23/eg29/cg17/dg11/eg32/eff7g14/efff6ffff7efffffffef",
  "f7g38/affa7fffffffefffbffff7afffffffafffafefffafaff73ffff6ag28/dffefffeffff5efffffffef",
  "ffffffffcffff4ef6ffcg20/effecfffffffefffcffff5dfffffffeffeef6fffef7ff7ff7fffeg31/6fff2",
  "feg11/7g21/7g19/6g11/eg11/6g11/6fff2fbfffbfbfffag16/ag24/eg17/eg34/3g42/bffffaag13/6g1",
  "5/bf6fff7f6g53/6g11/efffffffffbfffffbfffffffeg11/7fff7g16/6g18/6ffff76g17/5ffff6g30/cg",
  "11/cfffffdffffe7g10/e7ffff67g19/effbg11/bffeg17/eg14/7g53/bffefffffefffffeff3fffff3g31",
  "4/bg65/bg23/bg11/bg11/bg33/bfffffaf6g11/eg14/7ef6g27/eg17/ef2ffbffffffffefffefbff3bfff",
  "f3a"]

/-- Packed bitset 61 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask61 : Nat := sunMask% [
  "g13/bg17/eg17/eg65/afffffag53/6g59/7g83/efffdg23/cg97/bffag12/bfffffbg28/eg53/abg37/3f",
  "f7ffffffffbfffffffffbg23/6ffffeffffff7g23/efffffffefffag13/bg11/2ff67f3ff7bg13/7g14/bb",
  "feg32/67feg27/7g11/bfffffffeffeg89/6ffffff7g22/77g17/eg22/77fffff7g28/dg41/dg20/eff1g3",
  "5/9fffff3g23/6g18/7g23/7g34/6g23/e7g22/7g17/9ffffffffbffdg42/5g22/17g25/bg21/3g28/99ff",
  "fffbg34/ddg22/9dg11/9g10/bg11/bg11/bg356/7ffdg20/7g23/7g17/7g39/df7g27/5g31/7fff5g17/d",
  "fffff7g13/7ff7g20/bffcg12/9g37/effecg19/2ff44g19/efffffeffffffff8ff6ffefffff37g467/7g1",
  "01/7g34/dffeg17/eg14/4efeffdg24/dfffffffefffcffff5dfffffffeffeg11/7g38/7fff3g55/7g23/7",
  "g15/7fffffffbfffbg137/bfffffbg13/7g17/6fff7g55/6g11/eg15/bg19/7fff7g16/eg18/7g23/dffff",
  "6g30/cg11/cfffffdffffe7g10/e7ffff67g34/bffeg17/eg14/7g56/eg11/effbfffff3g314/bg89/bg23",
  "/bg148/"]

/-- Packed bitset 62 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask62 : Nat := sunMask% [
  "g13/bg17/eg17/eg65/afffffag53/6g59/7g83/efffdg23/cg71/dg169/3ff7ffffffffbfffffffffag13",
  "/efffffffffeffffeg30/efffffffefffeg13/bg14/67fbfffbg13/7g14/bbfefffeg28/66feg27/7fffff",
  "ffefffafffffffeffeffffffbg82/66fffff7g22/66g17/eg22/77fffff7g28/dg41/dg20/eff5g35/dfff",
  "ff7g23/6g18/7g58/6g23/e7g22/7g17/9ffffffffbffdg42/5g22/17g25/bg21/7g28/99fffffbg28/dff",
  "fffddg22/9dg11/9g17/dffffbfffffbbffffbg302/bg53/7ffdg20/7ff3g20/3g57/df7g27/dg31/7fff5",
  "g17/dfffff7g16/7g20/bffcg47/66feffecg19/2ff44g19/afffbfefffcffff8fffffefffff37g467/7g5",
  "9/7g41/7g34/dffefffeg13/efffffffffcffff4efeffdg20/effecfffffffefffcffff5dfffffffeffeef",
  "ffffeffff7g38/6fff2g55/6g23/6g15/2fffffffbfffbg59/eg77/bfffffbg29/bfeg59/eg27/bg40/eg4",
  "7/6g53/eg11/efffffeg35/bffeg17/eg14/7g56/eg14/bfffff3g404/bg23/bg148/"]

/-- Packed bitset 63 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask63 : Nat := sunMask% [
  "g24/dg47/7fffff5fffff5g17/dfffff5g11/5fffffdg29/edg17/4g17/effff5g17/5fffff7fffff5ffff",
  "f6g11/67g16/4g17/e7g16/eafffeffffffeffffef4g27/e5fffff46ffffd5g10/7g35/6ffffedg11/d7ff",
  "feg169/affeffefffag13/efffeffff6eg12/73fffb7fffff7ffffe7fff6affffff76fffe7fff7b7ffffa7",
  "aff6effff7bfffffffbfffag25/efffaf6fffag13/efffeefffff6fff3e66ff7ff7ffff7fffbf6ffffe67f",
  "f7ffffffff6fffaefffff6efffa7fffbaffff7fffffffe7ff7eg24/ebffeaf5g21/eg10/2a6fff6e71ffff",
  "ffffbfefffff6fff2effffff6fffff6fff7affffff7fff7g11/3bf1ff3ag25/dfffff5g22/6ffffe6ffffe",
  "67fffeg12/7ffffeecfffeg12/effffefffffe7fffff7g12/dg17/9ff8fffffffcfffcefffffag17/e4fff",
  "feefffaafffffff1fffbffffff4ffffef1ff0fffffff63fffa6fffee43ff4e59ff1b5ffffbffff6fefff6a",
  "g13/9ff9ffffffff9ffdg23/dfdfffdfffffff55fffff3fffb5fff9f5fffff71ff1bffffff77g16/59ff1b",
  "5fff1bffff7bg18/effffbffffffcfffdbfffffbg18/cfffdfcfff9bffffff5g16/befff9bffffffeffffb",
  "ffffffdfffdf5ffffb7fffbbffffffefffbg14/dg10/dffffffdg22/dfffffdffffffdffffddg10/dg18/d",
  "g10/dfffffdfffffdg11/ddg17/bg11/bfffbf7fffbg28/3bf7fffff3fffbg29/bfffffff3ff7fffff3fff",
  "ffbbffff3ff3ff3g14/bg40/7fffdfffffff77ff5f73ffff7fff9fffffff77ff1g17/df73ffff7g15/3g32",
  "/bffdbf7g20/df5fff5f7fff9fffffff51fffbdfff9fdfffff75ff7fffffff5ffffb7fff5b5g16/bffff3f",
  "d1ff7bg13/8ffcafffffffcffcffdfffbg17/e7fff4fffff0a7cff6e7dffff7fff9fffffff78ff4eg19/bf",
  "fcb78ff0affff9bffffefffff3g17/cg37/dfffcf7fff6f5fffcf7fffff5fffdf5g23/5fffdfffffff5g15",
  "/6fffff6g14/cffcfffffffcfffcefffffeg17/e5fff7fcfffae65ff4edg11/7ffffeg12/d1ffff6fffdf5",
  "3ff5fccff6e7fffdfffff6fc9ff2eg156/eefffefffffffeffeefefffeg13/effeeffffff7g11/7bffff7f",
  "ffbffffffffaffaaffffff6efffaffffeag16/3bffff6fefff6ag12/eeffcfffffffdfffcffeg17/effcf4",
  "fff4f4ffffffeff4ffdg10/5fffffefffefffffff4cffff5fff5fdfffdfceffcfdfffffffff7fcdg35/6ff",
  "fag13/efffefffffefffffa7ffffe73ffff7fffff7fffff76g15/affffff76g15/bfffffbfbfffbg12/eff",
  "faag36/6fffeeffffff6g15/bf6ffffa7fff2ag18/efffeaffff2ag11/befffbag13/afffbffffffcafffb",
  "fefffbg13/eg10/efffffdfffffdg17/eafffbffffffcfffffcfffffcffffbg18/cg18/8ffag14/7g17/ef",
  "fef7fff7f6fff3fffffff73ffff7fffbf6fffff60ffefffffff6fffff7fff7f7aff6f6dff6f7fff7fffffa",
  "g36/efcfffeg13/efffeffff5fffff3eg16/9fdffffefcff5effffffddffffdfff5fdbff5fd8ff9edfffff",
  "ffffbfdfff7eg157/dg40/7g11/5dfffff9g10/5g29/5bffff59ffffdg11/dg29/d9ffdg23/dg13/6fff6f",
  "f1ffffffffbfffffff61ff4g13/4fffff43ff6g11/3fffff2fd9g148/"]

/-- Packed bitset 64 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask64 : Nat := sunMask% [
  "g24/dg53/dfffffdg41/dg48/6g17/effff7g23/7fffff7fffff7g11/77g52/eg18/6g27/e7fffff77g58/",
  "dg11/dg184/eg13/efffffffffeg34/7effffff76fffeffffff7g60/efffeg18/efffff6fff7e6eg10/7ff",
  "fff6fffff6g12/6fffefffffffefffffffffeg12/e7ff7g66/e7g17/efffff6fff7effffff6fffffefff7e",
  "g22/7g73/6g24/eg16/eg17/7g41/dg29/6g29/6fffffffff7fffffff67ffff6fffff67g10/5g11/efff7g",
  "29/dg37/7g11/5fffff7fffff7fff5fffffff77g52/eg11/dfffdg35/dg25/efffdfffffffeg11/dfffdff",
  "fffff7g11/eg65/dg23/dg41/dg215/7g11/77ffdfffffff7g11/7fff7g17/df77g59/7g22/7fffff7g23/",
  "dfffff7g11/5fffff7fffff5g21/7ff7ff7g55/7fffffffff7efefffeffffff7g11/7fff7g23/dffefffef",
  "fffdg185/dg31/effffeefffdeg36/efffdfffffdg11/dg169/eg18/efffeg13/eg10/7g17/7g12/efffef",
  "fffff6efffffffffeg22/7fffff7g13/eg11/dfffdffeg17/effffefffffcffffffeffdg13/7fffffeg11/",
  "6effff5fff5fdfffdfefffffdfffffffff7g38/6fffeg30/7g11/7fffff7ffffffeg64/eg41/effffeg24/",
  "efffffffff7g43/eg29/dg35/eg29/eg11/cfffffefffffcg23/cg180/eg17/eg14/7g19/dg17/dfffffff",
  "ff7fdffffffeffffdg15/7g229/dg29/5g23/dg113/dfffffdg23/dg149/"]

/-- Packed bitset 65 in the quad geo8r03pos y certificate. -/
noncomputable def certificateQuadGeo8R03PosYMask65 : Nat := sunMask% [
  "g24/dg47/7fffff5fffff5g23/7g11/dfffffdg30/dg17/4g17/effff7g23/7fffff7fffff7g12/7g71/7g",
  "28/dfffff57ffffd5g52/dg11/dg174/effeffefffeg13/efffeffffeeg12/77g16/7g11/76fffe7g12/ef",
  "feeg17/eg168/efffeg35/ef6fffff7g17/6g11/6fffff7g60/dfffff5g34/67g16/7ffffffcg65/dffeg1",
  "1/eefffffeg17/e4ffffeg13/5g28/67ffff6ffffee7ffefdfffffdfffffffffefeffffeg13/dg11/dffdg",
  "23/dfffffdfffffff55fffff7ffff5g11/7dg10/77g52/eg11/cfffdg29/dfcfffdg37/eg17/dg17/eg59/",
  "dfffffdffffffdffffddg10/dg41/dg11/dg203/7fffdfffffff77ffdf77ffff7g11/7fffdg17/dff7g82/",
  "5g17/55ffffdfffffdfffff7dg16/7g336/dffefffffffcfffcefffffeg17/e5fffffcfffef65fffedg11/",
  "7g18/7ffff6fffdff7ffffceffeeffffdfffffffcffffeg161/efffffffeffeefefffeg13/effeeg18/7ff",
  "fff7g12/efffeffffff6efffeffffeeg22/effffffeg28/dg23/dfffffdg11/dg32/dg20/dg50/efffeg17",
  "/efffffefffffe7fffff77ffff7fffff7fffff7eg64/efffeeg36/6fffeeg24/7g39/eeg12/effffeg24/c",
  "g35/eg29/eg11/cfffffcfffffeg23/dg18/dffeg32/eg23/7g17/cg23/effeg17/eg38/cg17/eg34/dfff",
  "fffcg10/ddffffdfffdfffffffdeffdfdg174/dg52/ddfffffdg46/dg17/dg71/7ffffff5g16/7dg16/5g2",
  "9/dg149/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R03PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R03PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R03PosYMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := certificateQuadGeo8R03PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo8R03PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo8R03PosYMask5
private noncomputable def m8 : Nat := (sunMask% ["g4320/"])
private noncomputable def m9 : Nat := certificateQuadGeo8R03PosYMask6
private noncomputable def m10 : Nat := certificateQuadGeo8R03PosYMask7
private noncomputable def m11 : Nat := certificateQuadGeo8R03PosYMask8
private noncomputable def m12 : Nat := certificateQuadGeo8R03PosYMask9
private noncomputable def m12c0 : Nat := certificateQuadGeo8R03PosYMask10
private noncomputable def m13 : Nat := certificateQuadGeo8R03PosYMask11
private noncomputable def m14 : Nat := certificateQuadGeo8R03PosYMask12
private noncomputable def m15 : Nat := certificateQuadGeo8R03PosYMask13
private noncomputable def m16 : Nat := certificateQuadGeo8R03PosYMask14
private noncomputable def m17 : Nat := certificateQuadGeo8R03PosYMask15
private noncomputable def m17c0 : Nat := certificateQuadGeo8R03PosYMask16
private noncomputable def m18 : Nat := certificateQuadGeo8R03PosYMask17
private noncomputable def m19 : Nat := certificateQuadGeo8R03PosYMask18
private noncomputable def m20 : Nat := certificateQuadGeo8R03PosYMask19
private noncomputable def m21 : Nat := certificateQuadGeo8R03PosYMask20
private noncomputable def m22 : Nat := certificateQuadGeo8R03PosYMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo8R03PosYMask22
private noncomputable def m22c450 : Nat := certificateQuadGeo8R03PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R03PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R03PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R03PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R03PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R03PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R03PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R03PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R03PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R03PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R03PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R03PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R03PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R03PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R03PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R03PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R03PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R03PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R03PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R03PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R03PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R03PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R03PosYMask45
private noncomputable def m43c450 : Nat := certificateQuadGeo8R03PosYMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R03PosYMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R03PosYMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R03PosYMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R03PosYMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R03PosYMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R03PosYMask52
private noncomputable def m49c0 : Nat := certificateQuadGeo8R03PosYMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R03PosYMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R03PosYMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R03PosYMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R03PosYMask57
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R03PosYMask58
private noncomputable def m56c0 : Nat := certificateQuadGeo8R03PosYMask59
private noncomputable def m57 : Nat := certificateQuadGeo8R03PosYMask60
private noncomputable def m58 : Nat := certificateQuadGeo8R03PosYMask61
private noncomputable def m59 : Nat := certificateQuadGeo8R03PosYMask62
private noncomputable def m60 : Nat := (sunMask% ["g4320/"])
private noncomputable def m61 : Nat := (sunMask% ["g4320/"])
private noncomputable def m62 : Nat := certificateQuadGeo8R03PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo8R03PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R03PosYMask65
private noncomputable def m65 : Nat := (sunMask% ["g4320/"])
private noncomputable def m66 : Nat := (sunMask% ["g4320/"])
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [111275, 266314, 45153, 108712, 38774, 43561, 63132, 217470, 167, 128476, 64457, 260259, 309,
    37595, 10118, 106991, 37601, 26770, 303683, 157941, 45208, 10261, 34443, 94284, 34557, 125134,
    26975, 64032, 34535, 163755, 78999, 42520, 10378, 68273, 484, 34943, 79145, 100670, 129714,
    27117, 104088, 69911, 49367, 104344, 281602, 109373, 79605, 381634, 104516, 70024, 176828,
    239564, 272262, 10637, 139868, 150343, 139972, 220332, 27476, 249558, 236387, 303782, 260149,
    217529, 66366, 114873, 331612, 406946, 104569, 303850, 129872, 79832, 1070, 80005, 112190,
    210758, 112036, 335147, 316031, 139909, 46054, 39252, 222545, 300366, 266474, 46702, 302158,
    80123, 217558, 233585, 64083, 377296, 270385, 53934, 359957, 205554, 94995, 28669, 28230,
    11053, 285702, 129470, 147236, 12252, 63283, 317044, 196026, 892, 42664, 53852, 128723,
    124587, 282180, 12231, 233635, 142169, 36006, 35254, 80347, 129534, 95421, 70746, 80520,
    95129, 28338, 112313, 104101, 124621, 12305, 189308, 208757, 68495, 217738, 46241, 206226,
    39656, 95565, 72782, 81642, 261081, 109502, 339875, 320476, 185814, 188335, 112663, 97531,
    294215, 28477, 271527, 344215, 304144, 112924, 294054, 228321, 348725, 54207, 170714, 81872,
    250652, 81898, 54312, 96496, 109539, 82348, 206523, 267028, 164469, 142988, 1538, 180395,
    80939, 69398, 193955, 217653, 189989, 302497, 197563, 101143, 62190, 266957, 200920, 229640,
    43029, 28793, 126987, 49161, 13656, 272729, 194033, 221489, 81933, 117413, 151098, 209076,
    327304, 136999, 108951, 379857, 164219, 50132, 236631, 258511, 108366, 266558, 127495, 130299,
    13500, 235167, 54800, 272583, 229406, 46272, 196582, 261534, 179362, 71222, 128781, 320078,
    123608, 45482, 206421, 236415, 239593, 35651, 292308, 40743, 83044, 272859, 14221, 31007,
    209582, 143104, 142303, 136606, 73109, 221196, 72159, 125827, 95950, 131621, 278052, 236762,
    137058, 31181, 72299, 96744, 302351, 73364, 83430, 50174, 143954, 338255, 83489, 279650,
    170858, 341008, 244063, 396676, 201328, 311651, 105723, 140867, 255852, 273217, 181099, 83732,
    300703, 158816, 177464, 178214, 181714, 205765, 147841, 97123, 167616, 102333, 270985, 72682,
    85464, 105835, 18173, 46231, 16231, 322853, 304643, 181201, 362206, 16272, 103485, 139401,
    217941, 315013, 56288, 250327, 290182, 164509, 170780, 74366, 233856, 167133, 168620, 29931,
    236797, 50658, 153171, 117605, 166844, 16537, 294325, 152307, 290077, 147700, 406973, 107457,
    304782, 140391, 143384, 300340, 128938, 181403, 73517, 124762, 105498, 159296, 193769, 176163,
    40305, 149223, 250477, 131991, 67220, 170419, 14477, 43227, 49838, 310492, 66839, 197658,
    175952, 400138, 389183, 143430, 170944, 170460, 178305, 170968, 46542, 304336, 31539, 55944,
    218087, 331666, 105731, 212602, 36659, 140943, 288230, 47031, 152798, 15729, 103802, 31668,
    29111, 304927, 278047, 325193, 117157, 290233, 208534, 149317, 132525, 62422, 83999, 97111,
    304636, 227867, 208296, 273255, 40458, 73944, 40499, 363948, 261478, 5004, 262231, 131400,
    220439, 237017, 138862, 208971, 196249, 84275, 140587, 14841, 250310, 140632, 170738, 286961,
    346749, 330181, 176089, 147684, 43147, 153155, 101992, 304430, 131826, 102109, 50747, 96789,
    74390, 279626, 250440, 40238, 83402, 143367, 125267, 40963, 255920, 290093, 55102, 262118,
    301927, 113232, 65518, 294822, 240754, 313108, 158761, 322025, 244095, 4531, 163243, 35728,
    187204, 201358, 218374, 254996, 249783, 290255, 153503, 209371, 330362, 65773, 346807, 282619,
    195469, 194394, 341199]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [132888, 273865, 396732, 41392, 32064, 132946, 330029, 316219, 337428, 376132, 144807, 337721,
    392939, 194484, 144879, 213104, 274059, 118448, 341340, 56659, 285547, 145001, 86444, 86459,
    406978, 113827, 113849, 65820, 407000, 5909, 369421, 407016, 378946, 271008, 6031, 407035,
    86533, 335889, 86676, 374259, 251190, 407049, 305427, 237535, 6289, 19258, 369487, 248717,
    267339, 376292, 348972, 234153, 313396, 213546, 313417, 6539, 6637, 392998, 274471, 57326,
    351190, 145773, 254077, 145808, 407060, 133666, 255439, 330432, 19990, 87319, 57421, 142499,
    263265, 20049, 283138, 230748, 383807, 407074, 327742, 213895, 171913, 194652, 407089, 283199,
    138922, 148316, 407116, 315322, 336053, 296105, 379026, 327786, 172037, 313523, 172074,
    172098, 240018, 196307, 395965, 20476, 318049, 87754, 74594, 177994, 87766, 357287, 162424,
    381941, 41644, 365089, 159695, 74777, 407130, 396921, 286735, 43400, 354005, 224487, 182949,
    371414, 312418, 332356, 98968, 102595, 352628, 231010, 407137, 407166, 7079, 108565, 374870,
    119350, 407182, 380548, 183109, 194784, 369212, 323748, 119523, 323779, 263777, 358405,
    401270, 179162, 306325, 88490, 355930, 345045, 278374, 313721, 110752, 313734, 370868, 231311,
    407195, 296602, 191992, 202774, 88666, 391773, 231422, 283512, 287114, 254198, 358472, 316424,
    259855, 252074, 315381, 162591, 407207, 58662, 159892, 186118, 172920, 214664, 325173, 178872,
    172935, 407231, 58788, 173014, 183645, 99136, 390941, 99172, 345369, 89136, 154773, 275512,
    341884, 369309, 326799, 59091, 371212, 347137, 347208, 306690, 275726, 22343, 407236, 317485,
    407250, 383987, 395590, 407267, 183819, 407287, 385376, 407309, 361345, 186511, 22428, 384974,
    407320, 173326, 110898, 366061, 246473, 276848, 321589, 407341, 100099, 216413, 279690,
    350672, 391407, 407345, 24796, 134286, 91949, 141485, 227561, 287788, 407374, 185181, 407376,
    129435, 345678, 397681, 358939, 174971, 265403, 407400, 128426, 403103, 122057, 78121, 368156,
    241842, 398461, 241857, 308081, 219819, 258003, 134755, 265534, 135228, 314656, 258165,
    350106, 37375, 407422, 387015, 407432, 359137, 360205, 314673, 407444, 34014, 407461, 407478,
    407493, 138986, 269522, 34046, 346001, 176733, 333474, 407512, 52351, 175350, 139009, 406401,
    217119, 93221, 373381, 402358, 141782, 343034, 135662, 388866, 329429, 359738, 382601, 100368,
    234897, 407532, 292273, 282104, 100420, 337957, 401926, 93538, 26155, 324852, 246960, 162995,
    136010, 160603, 407545, 388928, 314809, 279148, 122875, 391413, 260559, 141926, 284507,
    407559, 377272, 227733, 124341, 407573, 37449, 284538, 308780, 108258, 122929, 350861, 324982,
    314846, 407596]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [267827, 126917, 77, 26703, 38761, 52549, 87, 78809, 63110, 45724, 34648, 111516, 129675,
    298912, 27099, 94254, 103079, 94131, 69749, 300216, 100799, 68217, 27009, 43607, 69773,
    104187, 94030, 266359, 256, 37668, 45765, 38800, 315974, 61582, 94361, 139853, 124448, 160766,
    286004, 45351, 260730, 139334, 48224, 94951, 310153, 28174, 243123, 142783, 136235, 189547,
    255594, 107001, 221045, 78965, 107855, 37799, 45838, 255579, 175804, 161296, 163698, 46076,
    199665, 205471, 140050, 66881, 48148, 95090, 357743, 100903, 35070, 1363, 242859, 96125,
    112546, 115944, 268478, 124942, 70572, 70598, 115810, 163902, 71029, 299123, 64941, 129810,
    112195, 259370, 361399, 35883, 70878, 29307, 104490, 289942, 200872, 35406, 45227, 71504,
    279593, 1414, 10934, 1614, 95229, 1165, 162033, 272340, 80606, 28693, 1213, 54031, 163782,
    266610, 36089, 369129, 189626, 62123, 269995, 12719, 178093, 54500, 17868, 188358, 195339,
    194287, 79699, 80548, 97320, 28327, 168463, 158081, 35124, 44073, 151017, 28412, 28554, 5302,
    80984, 292427, 109661, 101276, 253940, 322486, 80754, 310454, 378302, 376042, 71210, 101315,
    255379, 294194, 250285, 362088, 68638, 72920, 29627, 66483, 54489, 266748, 38333, 28983,
    304059, 201223, 101425, 159240, 15123, 339674, 82601, 96834, 152419, 4194, 5408, 113182,
    163568, 105529, 229700, 310752, 295032, 38423, 195726, 102230, 331712, 218098, 190242, 181512,
    14566, 337397, 294354, 206104, 103497, 260916, 269621, 12217, 97302, 35940, 260949, 44747,
    80623, 101008, 43936, 158266, 38129, 407606, 82814, 112412, 294122, 196489, 314968, 327240,
    80785, 211749, 151259, 197620, 255622, 400866, 198204, 84379, 96329, 312890, 143067, 101851,
    46387, 254942, 81469, 48542, 266755, 168924, 229653, 31053, 161836, 72175, 117459, 36368,
    244239, 167417, 159193, 73256, 170249, 229669, 162124, 322594, 179474, 136805, 325780, 143220,
    170275, 228261, 4112, 137219, 320173, 123399, 48547, 362054, 407627, 338125, 388293, 262059,
    97861, 170062, 136818, 17984, 40988, 66805, 113211, 40336, 4385, 407632, 30052, 55127, 4511,
    368310, 110185, 130975, 84879, 3277, 261660, 236888, 110207, 111601, 159435, 304844, 4744,
    4766, 83667, 98082, 177981, 66607, 36611, 267903, 312985, 179579, 132240, 221119, 268448,
    321443, 164700, 164370, 15809, 322631, 56120, 131221, 181582, 181598, 131300, 85316, 209687,
    16021, 117203, 209696, 208958, 291716, 261453, 147540, 31795, 117244, 102392, 199270, 362242,
    85965, 407657, 379853, 396754, 190910, 316224, 362522, 268897, 221616, 407676, 320829, 407684,
    369676, 407703, 243401, 237631, 313365, 248319, 274425, 371143, 407717, 244924, 344718, 57342,
    20077, 376358, 371286, 87816, 41610, 323483, 74826, 57861, 392230, 389064, 154196, 269158,
    283408, 400711, 325391, 58301, 407741, 365249, 106326, 263880, 407752, 183380, 192089, 252218,
    174757, 77779, 287183, 185165, 91989, 77941, 278810, 317494, 292792, 407770, 161169, 92909,
    52313, 388118, 106818, 407789, 269538, 407800, 387026, 356653, 125461, 400252, 175437, 258264,
    395533, 331287, 370636, 407813, 319275]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9950]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9950]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [100634, 108346, 123055, 69661, 48126, 44564, 101055, 46037, 69972, 124489, 208475, 103105,
    226451, 53518, 94385, 139951, 78946, 123093, 43966, 34762, 38893, 208138, 70309, 61602, 79199,
    311053, 10690, 158396, 45283, 108870, 1813, 189273, 109382, 199686, 115682, 161354, 163878,
    195251, 222015, 180504, 255656, 158683, 357805, 165882, 38875, 27659, 95458, 35189, 39122,
    61699, 1268, 128708, 1131, 48950, 44777, 13434, 81649, 38153, 101668, 97392, 142916, 55598,
    261099, 111411, 97502, 151073, 113034, 16435, 30963, 96620, 206582, 14347, 46910, 256072,
    97981, 137366, 164291, 371579, 407836, 170491, 151901, 337419, 43288, 240507, 85165, 117124,
    312640, 401997, 303281, 361437, 96058, 212425, 55449, 171324, 344619, 351712, 244931, 75058,
    154171, 313774, 220249, 351370, 141519, 287673, 402475]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [100634, 235252, 69661, 10082, 48500, 48126, 44570, 46037, 125485, 52615, 103105, 109201,
    150770, 139951, 643, 35098, 34762, 61602, 27659, 64478, 272128, 157876, 10291, 311053, 53652,
    303879, 10690, 35039, 35046, 108870, 44763, 70309, 199686, 123145, 193348, 38875, 129953,
    103514, 150751, 80410, 222015, 220826, 198596, 311626, 165882, 95456, 28072, 12192, 35189,
    39122, 128708, 1129, 266624, 35113, 48950, 44777, 221973, 79909, 255608, 158069, 211588,
    38153, 101668, 211650, 165853, 193674, 378055, 111409, 97502, 104862, 223196, 151073, 294064,
    13155, 30963, 211555, 96595, 206582, 139436, 14347, 256072, 138794, 65401, 163220, 407836,
    131051, 170491, 151901, 140492, 113419, 54675, 361437, 212425, 55449, 407848, 331895, 407856,
    244931, 336003, 368972, 224519, 256647, 407875, 220249, 154633, 249354, 351370, 141519,
    287673, 397419, 279037]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R03.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo8R03PosY_c7` for the quad geo8r03pos y case. -/
noncomputable def quadGeo8R03PosY_c7 : List Nat :=
  [267827, 26703, 38761, 100634, 108346, 78809, 301749, 49518, 111516, 63110, 100771, 123055,
    34648, 37557, 27099, 94254, 266359, 129675, 298912, 124489, 52564, 104187, 226451, 208670,
    69972, 68217, 199432, 94385, 10247, 220101, 94131, 38800, 104320, 38893, 94361, 286004,
    124448, 315974, 178036, 139853, 129440, 63180, 48224, 277827, 136235, 123093, 256, 53518,
    107001, 199388, 112546, 48148, 208138, 96121, 351618, 1527, 221045, 161354, 114851, 205471,
    37799, 70598, 163902, 247809, 70878, 124942, 109382, 572, 61699, 35124, 163878, 115810,
    272340, 193457, 104490, 112195, 80169, 361399, 199665, 79199, 357743, 1213, 80261, 53675,
    189225, 71504, 1268, 28327, 80638, 293910, 10934, 101574, 151017, 80606, 199205, 195251,
    71210, 95458, 103497, 158396, 260949, 12158, 28085, 70796, 1414, 35213, 1131, 1813, 64917,
    28554, 28693, 129810, 80902, 13434, 36089, 68415, 255656, 81649, 130365, 101668, 269995,
    101276, 259382, 178093, 68584, 300323, 250285, 113034, 170205, 282447, 158641, 229655, 96620,
    226866, 16524, 212783, 70579, 150734, 35940, 44747, 290983, 1179, 38969, 1102, 288047, 44073,
    44086, 43936, 28412, 64941, 150926, 266610, 82814, 321273, 304120, 369129, 407895, 242395,
    81019, 112955, 12719, 97392, 142924, 55598, 97414, 80785, 211749, 45463, 221483, 255622,
    71675, 250256, 362088, 198204, 40753, 254942, 116432, 46910, 273053, 17868, 159240, 357805,
    143307, 229928, 82601, 188358, 229945, 197666, 113275, 371579, 206664, 401971, 309137, 375457,
    181512, 43288, 259724, 85165, 190270, 322639, 102266, 83877, 41229, 212663, 47083, 260916,
    269621, 45227, 35919, 52812, 79699, 80502, 80615, 279597, 68500, 310435, 101022, 280390,
    284668, 196563, 149135, 357775, 292427, 109661, 149069, 327240, 211650, 180453, 378055,
    235532, 258457, 286955, 28820, 111411, 72872, 400866, 12938, 164005, 71756, 66483, 312890,
    143067, 130006, 221375, 101851, 38333, 28983, 304059, 29004, 136704, 229359, 159143, 46387,
    72066, 266755, 244239, 167417, 294760, 73256, 194116, 322604, 176072, 299509, 179474, 170275,
    15123, 151673, 320173, 362054, 407627, 338125, 105434, 167469, 262059, 170062, 136818, 113182,
    4219, 241289, 304486, 17984, 143996, 65491, 68691, 407632, 65520, 180701, 55127, 164291,
    368310, 267068, 84879, 4766, 236906, 143445, 178330, 54657, 195339, 194287, 131080, 267903,
    152656, 273207, 167545, 105752, 36631, 108329, 229764, 218099, 321443, 164696, 240507, 164370,
    15809, 401997, 131229, 303281, 85273, 206065, 85297, 55430, 379853, 243190, 379475, 320811,
    359367, 383616, 407684, 407703, 396802, 243401, 334663, 57149, 274425, 344619, 333792, 351712,
    244931, 344716, 187702, 224325, 387712, 263553, 57861, 402094, 154129, 275037, 154171, 392230,
    231090, 269158, 58237, 338654, 313774, 106326, 263880, 183380, 58385, 390012, 406029, 328135,
    89004, 343535, 407916, 245626, 378747, 22029, 383965, 289248, 58926, 148390, 381332, 398420,
    174815, 185165, 91989, 134580, 325430, 407933, 403826, 370388, 287673, 270358, 308107, 175181,
    403926, 379717, 92911, 258199, 384358, 388118, 106818, 402475, 368264, 407800, 387026, 400252,
    175437, 258264, 388887, 395533, 331287]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 4, 1) (1, 0, 1) quadGeo8R03PosY_c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [9950]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63068, 37541, 124425, 94211, 260645, 45742, 48210, 169428, 101055, 94030, 42929, 63965, 53449,
    43607, 34795, 106971, 10325, 175738, 272136, 61568, 93926, 112232, 10496, 300218, 70186,
    93993, 150279, 61600, 66388, 299038, 46076, 10431, 79215, 189444, 270728, 39153, 199509,
    66464, 104530, 12295, 193492, 189546, 112301, 158266, 27821, 250115, 266670, 200855, 222621,
    308949, 168484, 131726, 190363, 222998, 295032, 243936, 15838, 12117, 64171, 1482, 103514,
    37880, 95229, 112542, 293028, 10950, 267673, 54030, 94743, 170133, 116153, 330280, 29575,
    97503, 101315, 294194, 68610, 54500, 29009, 268187, 143759, 397525, 14383, 162124, 136805,
    44247, 117628, 280109, 140727, 248972, 4511, 30157, 382939, 131106, 190423, 170497, 47018,
    83894, 241016, 341173, 213354, 244792, 237631, 124078, 263549, 182909, 32649, 179633, 214214,
    341736, 331167, 389064, 407943, 323826, 402174, 58889, 401688, 128384, 398578, 314476, 336933,
    407957, 176706, 254298, 34194]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63068, 52551, 37541, 69661, 112083, 45742, 260645, 94030, 48210, 124466, 101055, 45351, 64649,
    235270, 63965, 42929, 78946, 285626, 106971, 93926, 272136, 10325, 300218, 53449, 115422,
    10496, 93993, 10690, 293978, 61602, 10431, 311035, 189444, 45838, 45283, 129838, 299038,
    222998, 112232, 66464, 104530, 53779, 189546, 158266, 150767, 10950, 158022, 250115, 200855,
    151282, 14347, 282514, 131726, 65114, 117104, 69773, 12117, 64171, 12295, 108377, 54030,
    112412, 116153, 378302, 330280, 14802, 163842, 68610, 29009, 268187, 143759, 162124, 284761,
    152419, 140727, 96913, 222971, 374596, 65587, 243936, 30157, 312985, 179579, 209323, 187823,
    241016, 209687, 341173, 407970, 86347, 213354, 327587, 394557, 407999, 263549, 341736, 88201,
    398578, 302274, 408000, 408026, 34194, 380974, 334446, 66238]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [126917, 87, 52549, 69661, 45765, 27009, 208475, 94030, 103075, 101055, 37668, 77, 45351,
    109478, 43607, 199450, 61602, 10325, 255579, 100799, 300216, 38875, 61582, 45838, 115422,
    66881, 260730, 10690, 10496, 78946, 39085, 34598, 310153, 45283, 199686, 175804, 200872,
    266748, 139334, 95090, 29307, 163706, 289942, 54489, 14347, 131726, 222971, 295032, 69773,
    12117, 35406, 35070, 1363, 242859, 266591, 136436, 168463, 158081, 95229, 162037, 10950,
    54030, 211513, 80984, 38153, 112412, 253940, 80815, 378302, 376042, 163999, 197620, 101315,
    222621, 365085, 294194, 151073, 31049, 162124, 16498, 136805, 339674, 228261, 152419, 140727,
    96913, 165882, 4194, 5408, 16916, 65587, 3311, 304844, 98082, 151901, 312985, 179579, 102230,
    268448, 187823, 312640, 244141, 85316, 337397, 209687, 55449, 171324, 114026, 331895, 237631,
    313365, 248319, 57342, 20077, 98900, 371286, 87816, 74826, 347876, 299798, 287183, 141519,
    278810, 407770, 408026, 407789]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [77, 69661, 100634, 78809, 63110, 123055, 37557, 78946, 112083, 119, 101055, 94131, 52564,
    94254, 129675, 124489, 208475, 37668, 69972, 199432, 69773, 63587, 64649, 63180, 408037,
    286004, 123093, 61602, 45351, 346679, 243556, 103105, 49352, 1131, 10496, 136235, 37954,
    205471, 189444, 10690, 45838, 94719, 158022, 572, 79199, 45283, 109382, 53518, 208138, 95646,
    211513, 37929, 112195, 163706, 293978, 199686, 139951, 115422, 28327, 94609, 196141, 71028,
    11268, 64013, 229038, 360377, 70226, 147194, 43674, 53456, 128708, 64941, 199205, 104448,
    208795, 27850, 111347, 150292, 95458, 70691, 45227, 80503, 1527, 272340, 259370, 70753, 49868,
    35189, 52812, 97320, 54072, 54030, 140032, 81649, 12640, 46317, 163970, 282734, 103497, 68500,
    35126, 163878, 193457, 28565, 236322, 248810, 12617, 68415, 38153, 268520, 259382, 158449,
    163999, 54489, 95910, 50606, 269896, 35213, 70878, 101576, 62097, 162037, 70572, 150986,
    199665, 82814, 36089, 200843, 130365, 239774, 81740, 101668, 101705, 270071, 130372, 80815,
    300323, 299394, 161541, 128660, 261385, 169757, 84529, 132464, 35793, 49891, 1268, 11690,
    80623, 150767, 5302, 44777, 150926, 127707, 331691, 272694, 269968, 109661, 220789, 97392,
    142924, 178093, 151259, 378302, 71584, 258457, 71210, 272115, 151282, 151073, 362088, 71756,
    16435, 170205, 326886, 229359, 29840, 254942, 255320, 143759, 287893, 14347, 194116, 46910,
    282514, 212240, 15123, 151673, 143311, 82601, 279367, 143318, 294348, 50792, 165882, 273145,
    304808, 211000, 197666, 206664, 3311, 170977, 38423, 194287, 220424, 312985, 241406, 171208,
    312640, 181540, 102266, 41229, 179408, 96058, 85316, 55449, 286276, 73968, 29196, 30476,
    117301, 127674, 338188, 74041, 30549, 367114, 131494, 34858, 71090, 28397, 208834, 2406,
    180796, 378055, 82878, 113034, 46387, 97623, 322578, 300637, 116472, 113113, 164518, 143784,
    294760, 16498, 284761, 160968, 4112, 317760, 262031, 320163, 73391, 362054, 222923, 96913,
    97981, 113182, 4219, 140431, 170398, 67215, 130895, 381018, 180701, 137366, 151774, 301947,
    164291, 117018, 267068, 126018, 255812, 243936, 110207, 111601, 178330, 54657, 288354, 177981,
    267092, 151901, 179579, 337419, 143536, 152735, 362177, 209323, 117104, 319526, 187823,
    117124, 322639, 56120, 14624, 304621, 337397, 331413, 209687, 117203, 267159, 303300, 161626,
    139172, 218163, 5085, 97180, 340068, 131513, 227880, 5278, 240527, 171324, 287019, 218566,
    250813, 408051, 320206, 379853, 86131, 390760, 86347, 243190, 270445, 365674, 344388, 359367,
    305344, 376178, 133385, 407684, 114026, 213466, 397853, 331895, 407858, 243401, 274425,
    244931, 145790, 394557, 202260, 263162, 182553, 19957, 237813, 408076, 408094, 57573, 148327,
    395174, 335107, 148381, 287754, 408103, 353991, 371649, 75058, 57861, 309800, 161075, 288986,
    302195, 154171, 392230, 358366, 119285, 119302, 369028, 88350, 154277, 408113, 408137, 408157,
    338654, 313774, 387786, 390008, 207344, 245529, 220249, 252133, 281413, 183551, 387834,
    192165, 289143, 406743, 103920, 245626, 408167, 364731, 119862, 408189, 106387, 259632,
    374981, 397091, 37176, 356780, 338960, 279451, 173337, 330540, 408192, 342528, 168187, 138243,
    219696, 398420, 174815, 403706, 287183, 383259, 238619, 408216, 315478, 185165, 91989, 141519,
    345683, 386935, 92323, 52022, 408238, 370384, 287673, 314527, 278851, 385485, 270358, 257925,
    175181, 265712, 407770, 403926, 185392, 319998, 388118, 408026, 402475, 148557, 240702,
    356643, 377510, 34157, 400252, 258264, 395533, 122642]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [246976, 146955, 122823, 408246, 308734, 217396, 48444, 141940, 375218, 329554]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [267827, 126917, 26703, 52549, 111516, 100799, 103079, 44570, 34648, 94385, 27009, 87, 266359,
    45765, 107001, 27099, 300216, 38893, 61582, 48224, 199388, 94361, 260730, 199193, 226451,
    43607, 38875, 312840, 104187, 46037, 256, 94951, 169491, 34762, 139334, 115810, 80261, 95084,
    38800, 139853, 48148, 124942, 115405, 35070, 94662, 255594, 361399, 161354, 175804, 365085,
    37799, 310153, 1813, 64917, 129810, 222015, 266610, 115682, 357477, 81707, 266748, 27659,
    150734, 1363, 279593, 1414, 158248, 1165, 112546, 151017, 70598, 80606, 29307, 189273, 221045,
    211588, 269995, 12719, 101276, 197620, 250285, 68638, 96620, 17868, 159240, 256074, 357805,
    295032, 195339, 102230, 260916, 71504, 242859, 95487, 266591, 158396, 44747, 136436, 10934,
    96125, 158081, 28554, 48950, 1213, 105249, 104490, 13434, 80984, 376042, 221483, 123585,
    97502, 312890, 143067, 304059, 272645, 50591, 142265, 158641, 31053, 167417, 73256, 322594,
    282548, 170275, 339674, 228261, 229928, 97861, 152419, 299547, 4194, 65587, 407836, 159435,
    304844, 4766, 108329, 43288, 401997, 131229, 303281, 83877, 293683, 164733, 362242, 396754,
    295380, 379475, 320811, 407703, 313365, 334663, 333792, 370764, 57342, 19949, 224325, 87816,
    74826, 355242, 166867, 154196, 347876, 365249, 183382, 408268, 231466, 154633, 353424, 308107,
    92911, 387026, 175437, 331295]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [267827, 34389, 52551, 108346, 301749, 111516, 100771, 220, 48210, 124466, 34648, 107001, 27099,
    235270, 63965, 42929, 94385, 199388, 93926, 226451, 38893, 285626, 111323, 48224, 115383,
    281558, 38875, 104187, 139853, 107833, 315975, 104320, 106971, 147112, 242131, 95084, 38800,
    112120, 37799, 124942, 80261, 129838, 272031, 53449, 114851, 53779, 150884, 243527, 221045,
    260961, 643, 158248, 189546, 129810, 361399, 357477, 66464, 150734, 11985, 112546, 287987,
    266610, 80902, 13434, 13450, 81048, 269995, 123585, 96548, 282548, 17868, 357805, 4600, 83877,
    85301, 63139, 199721, 260916, 97302, 95487, 61699, 69447, 158396, 80564, 260949, 44747,
    293910, 1102, 10934, 158896, 1813, 28554, 104490, 303726, 180402, 149135, 255622, 68610,
    270885, 312890, 143067, 304059, 29004, 136704, 54937, 50591, 142257, 158641, 201705, 268187,
    244235, 195686, 237116, 73256, 322604, 176072, 16524, 273053, 229928, 65114, 74432, 65491,
    407632, 65522, 65587, 371579, 4766, 108329, 218099, 344066, 43288, 15879, 401997, 131229,
    55430, 97061, 97075, 388972, 262511, 408275, 295380, 137900, 223788, 379475, 309423, 407703,
    57149, 327587, 263549, 20745, 88201, 183382, 188847, 378747, 225712, 398578, 302274, 302297,
    308107, 350086, 92911, 387026, 66238]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111289, 52551, 34389, 26701, 26641, 94385, 220, 93934, 10082, 27099, 87, 26980, 285626, 63965,
    38893, 42673, 79331, 42929, 70095, 272146, 199193, 199388, 100739, 226451, 115383, 48516,
    161252, 68304, 281558, 327, 285987, 38875, 147112, 308893, 107189, 279593, 312840, 317562,
    150734, 39034, 70351, 108780, 95084, 115405, 112120, 114851, 35813, 643, 100911, 1255, 11985,
    129810, 94662, 147137, 281573, 272031, 94901, 142963, 34762, 70901, 101551, 79699, 64796,
    299111, 158248, 222015, 52816, 129838, 321277, 130328, 357477, 13667, 96548, 378427, 34668,
    63139, 632, 43903, 80564, 260948, 44747, 1813, 28693, 267673, 29307, 48839, 353840, 222241,
    149897, 80972, 12675, 320603, 271501, 29807, 244212, 357805, 162185, 15879, 83876, 98372,
    284913, 223083, 97302, 266577, 254336, 69447, 12006, 129897, 303726, 13450, 80984, 96180,
    196514, 123585, 97502, 170166, 301815, 312890, 67424, 331065, 81469, 272901, 195686, 237116,
    176072, 226864, 162155, 258465, 270172, 74432, 212018, 144000, 40336, 36542, 113275, 65587,
    113307, 380028, 108329, 83753, 365475, 362137, 43288, 399636, 14660, 370693, 5025, 194313,
    137637, 16199, 48584, 17706, 131531, 85563, 391561, 408275, 408302, 177568, 295380, 137900,
    309423, 237630, 57149, 327587, 370764, 98726, 244949, 19949, 305751, 57676, 325675, 408314,
    408332, 183382, 408268, 44467, 341792, 380676, 296744, 33121, 372043, 371502, 408344, 275794,
    76039, 24755, 353424, 51904, 403780, 342737, 238721, 387026, 408364, 66238, 319253, 122805,
    236021]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69603, 93903, 126917, 34397, 52549, 26807, 220, 26641, 10082, 45765, 34650, 49246, 44570,
    161252, 70095, 79331, 93934, 349, 94361, 199193, 285626, 34762, 48516, 169491, 87, 38875,
    281558, 46037, 63961, 10340, 79699, 150657, 45255, 40575, 139853, 26736, 35070, 70351, 38800,
    285678, 300565, 94662, 147137, 115682, 94901, 211467, 100911, 12217, 1165, 48839, 11180,
    222015, 221045, 81707, 38333, 322594, 327, 1363, 158368, 266591, 254336, 95353, 299111, 11056,
    149897, 175804, 11622, 260093, 12675, 269995, 266748, 151532, 136704, 288272, 142265, 16725,
    194313, 70901, 242859, 80564, 260948, 96125, 101061, 229067, 1813, 48950, 271383, 64125,
    226499, 80984, 96180, 149135, 195381, 12666, 271501, 45314, 196522, 376042, 223196, 101843,
    282447, 30981, 139436, 195686, 167417, 176072, 189757, 170275, 179091, 151648, 45332, 256072,
    339674, 82578, 198596, 167468, 97861, 354430, 299547, 131945, 4194, 83877, 83894, 185883,
    370693, 5025, 267194, 67607, 223083, 85563, 250794, 284947, 396754, 177568, 5696, 114158,
    19949, 57676, 325675, 318068, 355735, 323503, 361325, 74826, 408332, 166867, 154196, 408380,
    371502, 134091, 408391, 403691, 353424, 373664, 121990, 280227, 387026, 408364, 122805,
    247037, 208624, 401955, 185641]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [77, 126917, 69661, 52549, 100634, 87, 78809, 123055, 10082, 34650, 129675, 101055, 339, 44570,
    43607, 26807, 46037, 104187, 103079, 45765, 27009, 69773, 38800, 107001, 136227, 37668,
    103105, 408037, 94361, 61602, 38875, 260730, 79331, 193348, 49352, 139334, 10340, 310153,
    27659, 361612, 111539, 256, 34762, 68349, 193384, 147178, 95168, 311053, 109217, 643, 169491,
    109201, 140050, 235288, 312840, 101216, 53652, 35813, 1363, 300565, 94662, 189273, 26736,
    10690, 45838, 100911, 242859, 189547, 158022, 163698, 70257, 107855, 129756, 39373, 35189,
    35070, 1129, 112546, 54031, 29307, 64013, 229038, 37929, 361399, 199686, 45351, 115422,
    357743, 45293, 54072, 94609, 28389, 80410, 44777, 79538, 114818, 147137, 293978, 221045,
    139951, 11622, 96125, 196141, 64125, 70309, 158069, 45227, 12217, 52873, 108870, 1165, 43936,
    95646, 11180, 222015, 259370, 266610, 175804, 35046, 266591, 35940, 97320, 163878, 272340,
    211588, 62123, 80658, 81707, 101668, 268520, 117387, 197620, 266748, 35406, 97302, 39122,
    80503, 260948, 136436, 95353, 158081, 63702, 28554, 48950, 36089, 80984, 205904, 36105, 38153,
    269995, 308903, 310454, 223196, 151282, 250285, 54489, 272645, 282447, 288272, 142265, 164206,
    117459, 218059, 194287, 35793, 254494, 1268, 128708, 80623, 70961, 1527, 101061, 71090, 35124,
    70734, 28565, 71029, 3748, 407606, 200776, 109661, 101276, 211749, 271501, 165853, 127504,
    178093, 378300, 376042, 408410, 250256, 151073, 68638, 269667, 326884, 38333, 304059, 29004,
    151532, 136704, 255320, 206582, 72175, 322594, 393637, 212240, 136805, 229901, 138794, 123399,
    82601, 198596, 167468, 16725, 354430, 96834, 165882, 310752, 170411, 16979, 3311, 131051,
    267092, 15625, 179579, 107538, 102230, 83813, 164700, 132339, 131200, 319526, 185883, 96058,
    132464, 337397, 294354, 137604, 193645, 117301, 338188, 97180, 141028, 101506, 31926, 74191,
    260916, 95229, 162033, 150986, 11514, 5302, 147255, 260093, 101705, 229428, 45314, 378055,
    71210, 97502, 272115, 29615, 261334, 72872, 82878, 362090, 44145, 159030, 84373, 16435,
    143067, 101843, 108016, 40709, 236450, 254942, 81469, 48542, 266755, 335583, 130181, 139436,
    300637, 73194, 167417, 143784, 14347, 170249, 16498, 189757, 282548, 44714, 35699, 15100,
    170275, 116874, 50679, 179091, 130714, 256072, 339674, 362054, 222923, 105434, 96005, 388293,
    97861, 136818, 299547, 65146, 97981, 4194, 5408, 170384, 15325, 144061, 317697, 301947,
    211000, 295032, 209241, 117030, 3277, 407836, 111601, 159435, 304844, 408421, 178330, 105115,
    38423, 177981, 170491, 151901, 36611, 270582, 312985, 337419, 235684, 304548, 218098, 190250,
    268448, 322639, 312640, 188368, 181540, 17293, 361437, 109904, 97029, 17439, 85316, 209687,
    55449, 147540, 325232, 31795, 3544, 39832, 18119, 73968, 30451, 29196, 267194, 67607, 284915,
    206171, 5118, 50363, 150121, 5278, 240523, 102392, 408443, 408457, 218514, 171324, 250813,
    362242, 181843, 144682, 407655, 379853, 408468, 335703, 250955, 396754, 149517, 190910,
    316224, 5696, 118494, 408480, 69090, 201783, 300869, 133385, 408511, 171723, 407703, 331895,
    313365, 141251, 248319, 407717, 244924, 244931, 408513, 57342, 98772, 19957, 408532, 336003,
    323278, 230753, 32445, 98863, 237813, 408076, 202626, 57573, 6687, 251473, 397469, 148381,
    325675, 224325, 355735, 87816, 323503, 361325, 74826, 57861, 309800, 57969, 159756, 154196,
    408551, 311363, 388520, 347876, 32867, 365249, 313774, 387786, 263910, 183382, 207344, 358491]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [21768, 407875, 220249, 154633, 259632, 397091, 37176, 356776, 279451, 361936, 338991, 408572,
    173337, 385687, 225656, 134091, 174757, 219696, 398422, 351370, 287181, 238619, 252316,
    373664, 141519, 351393, 280227, 386935, 278810, 330244, 287673, 317492, 366807, 388118,
    402475, 377490, 387026, 25954, 122642, 298577, 49100, 308746, 217332, 208624, 185605, 375219,
    401955, 363843, 395552]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [69603, 93903, 66864, 38761, 26703, 48126, 34397, 111516, 94131, 94176, 94030, 48500, 127258,
    100739, 63606, 100799, 125485, 10441, 63587, 34362, 142061, 243123, 266359, 139853, 48148,
    211467, 69935, 95090, 37795, 12192, 70572, 43800, 252740, 78965, 35039, 103514, 111841,
    163782, 220826, 303879, 129953, 70691, 150751, 70878, 150770, 29289, 101008, 43746, 64941,
    30963, 164520, 95456, 52860, 28327, 168463, 1614, 11056, 35113, 79645, 95260, 129889, 208832,
    79909, 292427, 327232, 80754, 193674, 180353, 72920, 302528, 73256, 162124, 14418, 124719,
    15123, 4112, 241068, 311626, 152419, 163220, 164370, 97137, 73999, 18130, 5025, 40518, 351118,
    407848, 56684, 20077, 393915, 365829, 197934, 274768, 371286, 318068, 224519, 395533, 160585]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [38761, 26703, 26795, 94131, 94176, 94254, 111516, 94030, 68217, 63587, 63110, 208475, 78946,
    69972, 266359, 199193, 300216, 100799, 286004, 48224, 53518, 161296, 123093, 315974, 37799,
    139853, 48148, 40575, 255573, 95090, 70572, 109382, 150657, 147194, 61582, 205471, 129953,
    1813, 1213, 124942, 208795, 199665, 94901, 78965, 95458, 70691, 71504, 70878, 68500, 163782,
    255594, 81649, 292427, 12719, 164518, 17868, 159240, 84529, 67215, 130895, 206664, 241406,
    143536, 193835, 227880, 53456, 103497, 44747, 28327, 168463, 10934, 101574, 129889, 211513,
    236322, 130372, 327240, 80815, 163970, 151259, 163999, 2682, 198204, 28983, 30981, 302528,
    140265, 229655, 113113, 73256, 162124, 124719, 15123, 151648, 4112, 317760, 152419, 4219,
    229700, 137366, 151774, 164291, 117832, 15809, 56120, 83877, 181582, 286276, 97157, 105814,
    5025, 103863, 295082, 131513, 351118, 56684, 407858, 237631, 274425, 333792, 20077, 393915,
    365831, 329746, 371286, 75058, 407741, 406015, 245529, 252133, 76039, 175181, 356653, 395533,
    319275]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69603, 93903, 124430, 26641, 34397, 127258, 37557, 94254, 70095, 48516, 78946, 100739, 10441,
    123093, 69935, 45251, 40575, 161252, 70572, 53518, 70351, 147194, 139853, 103281, 49868,
    236322, 43800, 357145, 49246, 163782, 11268, 226499, 199665, 70226, 129953, 70901, 70878,
    68500, 11056, 29289, 48839, 46317, 194116, 18130, 105814, 194313, 74041, 53456, 211467,
    158368, 52860, 62097, 229067, 150767, 66420, 222043, 195381, 62139, 314968, 80815, 163970,
    300323, 163999, 179434, 30981, 140300, 164518, 72351, 151648, 151673, 82578, 4112, 317760,
    143318, 294348, 40996, 230052, 187823, 14624, 139159, 370693, 73995, 30549, 143720, 43329,
    305837, 393874, 408094, 197934, 197947, 318068, 408580, 309729, 408380, 306789, 122110,
    240702, 377510, 382629, 146955, 122823, 408246, 363763, 163030, 147101]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [267832, 69603, 93903, 124430, 26641, 48126, 34397, 111810, 48516, 48500, 127258, 100739,
    161252, 260709, 10441, 78946, 69935, 125485, 100799, 95090, 44610, 79348, 70351, 357145,
    266359, 49246, 103281, 180320, 112634, 248192, 104744, 129953, 35039, 168463, 48839, 11268,
    85593, 220826, 162124, 40996, 211467, 303879, 64665, 12192, 70701, 70901, 103514, 95188,
    11056, 29289, 101022, 148977, 222043, 282735, 193674, 54843, 180353, 161541, 123335, 140300,
    211930, 286676, 164520, 229669, 117578, 72351, 14418, 151648, 82578, 176121, 130829, 230052,
    45574, 295380, 20077, 318068, 332290, 156676, 379332, 265948]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [100634, 43537, 63949, 63132, 68217, 167, 301749, 52564, 193336, 317, 34795, 285626, 63180,
    26770, 94385, 101055, 27099, 226451, 519, 42929, 34455, 64649, 63965, 107874, 45184, 52692,
    35168, 69812, 111323, 286004, 106971, 68273, 10431, 34668, 220101, 115383, 115405, 26992,
    63587, 43619, 34943, 129741, 402, 315975, 38893, 27117, 199388, 53449, 68312, 142075, 150279,
    125147, 308893, 346679, 333720, 64071, 239564, 10496, 107189, 168409, 220322, 114851, 35813,
    70024, 175769, 281602, 320572, 402493, 44000, 45966, 64573, 572, 39293, 260766, 277843,
    189444, 79199, 72782, 335505, 195813, 68289, 44747, 107051, 94684, 115672, 243544, 45989,
    163878, 1813, 199205, 129796, 129810, 140032, 79999, 66464, 94995, 70796, 95373, 272168,
    136399, 129470, 299038, 242131, 53857, 28327, 80446, 94787, 1005, 104448, 147157, 236322,
    158168, 210923, 34986, 129838, 54030, 109382, 303850, 359957, 205564, 64104, 199665, 303726,
    68495, 53779, 35124, 162037, 310703, 272032, 12305, 28669, 112313, 11410, 142809, 208834,
    11100, 49858, 45227, 35191, 293910, 95262, 129889, 1658, 100938, 12117, 150734, 282182,
    288033, 70572, 63296, 150767, 69447, 293028, 11029, 189546, 95421, 125786, 70994, 150926,
    199721, 158396, 80638, 38969, 68500, 27530, 64941, 53842, 300280, 193457, 158212, 261030,
    269968, 81073, 12719, 97392, 320603, 200920, 235532, 67347, 280896, 181270, 12482, 50132,
    81626, 331691, 13450, 85607, 96225, 81048, 104642, 2464, 13571, 3910, 180453, 151259, 43029,
    71199, 258457, 209464, 300323, 123585, 267959, 45482, 206387, 321990, 168484, 362090, 113034,
    186393, 270885, 71756, 164018, 66482, 312890, 151504, 373567, 169757, 229359, 228220, 50606,
    97623, 96616, 164469, 258511, 82814, 112394, 255656, 196563, 357775, 407893, 180796, 221462,
    220789, 130365, 272583, 12766, 13538, 272595, 266900, 12405, 147372, 340045, 158437, 378055,
    52952, 13656, 163999, 13726, 330280, 117394, 299394, 408410, 177334, 321357, 74302, 68610,
    72920, 164005, 252861, 125252, 12946, 112700, 217783, 340052, 384892, 331641, 187747, 311515,
    293260, 164461, 30918, 176051, 130473, 46387, 175919, 142253, 348658, 322578, 116432, 268187,
    72207, 143759, 84402, 273321, 233884, 247169, 194116, 186707, 273031, 389141, 84582, 180919,
    149186, 229928, 346050, 226935, 84656, 50792, 4219, 44294, 105498, 159296, 30157, 408423,
    38054, 218374, 221411, 255852, 190423, 152798, 138820, 66861, 137526, 132466, 244141, 55441,
    80902, 13434, 136964, 142924, 195665, 43005, 272729, 117413, 163842, 14849, 325036, 71821,
    82914, 338077, 107207, 217798, 243609, 240419, 338239, 54160, 95881, 326886, 235483, 28983,
    158611, 49801, 167402, 294760, 180849, 327269, 176072, 127440, 212235, 241241, 84529, 115057,
    15123, 123731, 16635, 167442, 320173, 3060, 178303, 195428, 65114, 140400, 73481, 143954,
    226684, 128938, 143979, 113182, 72494, 112813, 181455, 69242, 377895, 310492, 105571, 164291,
    322025, 197666, 113275, 126273, 113312, 5528, 344147, 170977, 187621, 241406, 300703, 235683,
    304544, 56436, 162334, 137501, 362177, 14567, 43288, 153385, 149301, 304923, 15879, 131229,
    17292, 17317, 102266, 109950, 290233, 240777, 288129, 149317, 31737, 176974, 98302, 97111,
    84068, 65734, 131359, 167618, 127903, 16199, 235508, 46231, 30549, 131457, 123473, 97196,
    153033, 223498, 200744, 50395, 240527, 74577, 66625, 178425, 49891, 12640, 12397, 81329,
    240736, 13011, 177367, 344280, 226787, 115019, 408600, 113113, 217822, 193709, 14404, 151673,
    189785, 73391]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [258465, 102109, 190385, 105434, 83370, 167469, 50756, 72427, 140727, 143367, 74432, 131943,
    4164, 159331, 16841, 4328, 365418, 143988, 84771, 130930, 230033, 54655, 313110, 55127,
    117018, 68727, 65587, 408618, 243936, 51016, 380028, 4718, 369553, 170460, 201328, 15572,
    162299, 262154, 15625, 375457, 266828, 261735, 14619, 126318, 41229, 312233, 206736, 164733,
    181714, 47083, 320682, 209371, 190536, 144429, 140984, 250730, 55430, 330362, 267159, 123882,
    241084, 161626, 140550, 143660, 357854, 51224, 138862, 131494, 170606, 131513, 63511, 284791,
    5224, 5278, 74162, 38265, 35357, 194077, 130748, 279367, 105550, 180671, 247134, 116992,
    110207, 260315, 131082, 144195, 194301, 362137, 56120, 322246, 206151, 5118, 181224, 152075,
    181749, 230076, 171311, 367405, 126425, 188581, 320206, 391294, 408634, 197734, 132879,
    408641, 181900, 41392, 212947, 262511, 406696, 295268, 98523, 18364, 18395, 383053, 348893,
    197774, 400954, 171469, 98554, 319592, 108473, 127919, 237267, 378880, 98625, 288511, 118424,
    372561, 86459, 223778, 171678, 113849, 331346, 408659, 408682, 408691, 118512, 270445, 408717,
    69090, 400144, 5917, 201783, 331815, 133300, 365652, 378954, 341498, 380360, 359367, 18979,
    305344, 383616, 408734, 86610, 251142, 309423, 201889, 323048, 247359, 315261, 240842, 141216,
    239991, 86787, 137928, 408749, 242501, 86857, 237630, 6381, 262972, 230523, 408756, 376292,
    234163, 313417, 191157, 6456, 383660, 57149, 191172, 177636, 253855, 274427, 344619, 331961,
    393006, 372694, 362704, 405834, 182508, 19772, 106163, 213727, 202260, 244949, 133666, 408776,
    114170, 141294, 355647, 399722, 352353, 330817, 408797, 145934, 224030, 408804, 224034,
    142499, 213787, 355693, 202441, 98810, 331113, 213822, 202470, 331560, 213848, 288866, 367522,
    357573, 408817, 57550, 32402, 118757, 57612, 20345, 213950, 133931, 146115, 240858, 138157,
    408844, 197947, 408861, 20378, 182760, 191385, 195628, 396111, 396899, 69505, 263549, 355712,
    259587, 377599, 282165, 263553, 182867, 230902, 353991, 219121, 288882, 182909, 224366,
    402067, 74777, 327849, 20745, 408867, 274911, 393037, 227232, 20927, 166103, 74897, 391742,
    355880, 153868, 291779, 408889, 408911, 253144, 312473, 370831, 256664, 341736, 110664,
    402225, 360588, 119230, 154171, 296492, 231090, 408921, 102663, 20997, 335273, 358399, 21113,
    323826, 195944, 379090, 75495, 251785, 32797, 408939, 88531, 172622, 251934, 283469, 231361,
    7584, 408945, 263908, 58444, 408963, 256952, 345171, 361483, 315372, 384938, 231480, 408986,
    328078, 21876, 33051, 192165, 408996, 383918, 214581, 328135, 257024, 188847, 343535, 178872,
    183604, 210201, 207472, 319782, 203140, 409023, 214731, 183666, 293004, 214826, 176422, 59017,
    401438, 409037, 120032, 332797, 313903, 257191, 338977, 107638, 33404, 173292, 173337, 110898,
    379181, 330540, 120262, 394794, 120308, 225160, 22663, 409046, 409068, 405347, 409076, 398021,
    195775, 317314, 249106, 399040, 184010, 377386, 155271, 89901, 237986, 398341, 328522, 409094,
    241585, 365313, 238047, 409111, 379200, 238094, 173697, 297092, 307010, 340254, 409122,
    353080, 166927, 299769, 120802, 351307, 8650, 59596, 409140, 292721, 8663, 192613, 302230,
    409154, 307249, 366326, 337583, 60099, 409171, 380904, 195106, 366390, 307347, 291953, 357655,
    328750, 90856, 409192, 156129, 330578, 365406, 9358, 321115, 393594, 409214, 197158, 156200,
    111063, 328999, 203986, 121210, 339405, 330616, 184681, 66019, 216038, 184727, 186628, 409217,
    166698, 24041, 409241, 307505, 409252, 396442, 121418, 234559, 24136, 24188, 399941]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [329050, 259686, 380938, 409269, 286539, 168840, 401675, 409293, 396281, 279690, 216427, 174753,
    47852, 391989, 77691, 185075, 376932, 174791, 134369, 301306, 24840, 409304, 77750, 185130,
    287183, 406297, 278769, 259129, 409312, 169096, 402206, 246607, 342644, 241832, 234657,
    377480, 247594, 92255, 302274, 134564, 302868, 386935, 257875, 216697, 42282, 321930, 238721,
    390313, 92323, 299917, 52022, 25149, 284366, 278851, 385485, 146496, 409339, 409345, 246755,
    409372, 409381, 60903, 301434, 391541, 270555, 33857, 122296, 333323, 333335, 185309, 135101,
    204630, 52197, 398468, 409396, 42400, 246823, 308276, 141645, 391362, 175181, 277342, 233038,
    375568, 403926, 277379, 165675, 258197, 407424, 384358, 146741, 402475, 356574, 314673,
    409418, 382860, 409429, 102952, 359206, 314712, 298422, 308520, 135516, 52367, 298558, 330723,
    319151, 52407, 175437, 334864, 233264, 298572, 395533, 290774, 409450, 324823, 61246, 34194,
    334446, 370626, 407532, 66238, 258298, 61308, 226288, 359917, 266106, 38731, 122823, 386063,
    372148, 356687, 277720, 384520, 372401, 407545, 388942, 233442, 391413, 48436, 45146, 26355,
    136039, 124341, 217428, 26459, 124405, 139284, 240406]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0,
  1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [111275, 267827, 266314, 63068, 34321, 260645, 93934, 48210, 37541, 45153, 112232, 111516,
    100771, 127362, 43561, 37589, 10118, 94254, 37557, 45742, 94131, 63110, 94211, 124466, 108346,
    169428, 43783, 94152, 61600, 124489, 123093, 69911, 93993, 37628, 208670, 169405, 94064,
    272136, 48224, 129675, 205524, 484, 64457, 284, 10459, 78997, 104088, 104320, 107833, 63139,
    49253, 226468, 70186, 109485, 37846, 150343, 377296, 300218, 222474, 208138, 109355, 136235,
    53518, 79215, 39470, 189472, 277827, 10950, 115730, 104569, 94885, 107855, 584, 266474, 42792,
    317050, 266610, 42664, 236387, 28693, 68389, 112195, 150452, 250115, 37824, 27476, 150884,
    46702, 104490, 217558, 104133, 97503, 39846, 70878, 101574, 158248, 29282, 163902, 361399,
    206561, 1268, 12295, 290983, 37882, 95358, 279597, 1414, 124587, 112542, 54064, 112301,
    151017, 272340, 80606, 28412, 64917, 163782, 3735, 205876, 112383, 187050, 892, 189662,
    116153, 185812, 250238, 221489, 255622, 143067, 223275, 267028, 140619, 81612, 143384, 223425,
    218087, 17279, 5612, 147244, 108366, 64171, 269621, 104530, 35919, 52812, 80548, 35940,
    260949, 95129, 128723, 140027, 310435, 70844, 62097, 44086, 108377, 101626, 217653, 209049,
    140227, 178242, 211749, 217941, 111411, 197631, 38253, 28932, 221375, 206523, 292308, 379857,
    54937, 164219, 170220, 330181, 74366, 176089, 300098, 16524, 402378, 250418, 282548, 131726,
    284855, 357805, 223399, 4276, 152656, 105731, 65655, 242453, 117103, 368902, 325193, 233945,
    304941, 143613, 132525, 61699, 12252, 28346, 61772, 107305, 149135, 261081, 109661, 147342,
    357477, 54207, 46760, 101285, 12373, 2544, 170714, 68584, 81872, 250652, 253621, 71785,
    109539, 236415, 239593, 136704, 101870, 169764, 175897, 159143, 29009, 31007, 254942, 137013,
    187769, 142257, 209200, 397525, 244235, 131621, 130606, 164505, 181342, 73256, 131663, 14383,
    162124, 299509, 178136, 316131, 96748, 193718, 44895, 44247, 129194, 280109, 130730, 131826,
    250440, 143318, 83430, 188358, 222998, 374596, 241281, 163568, 149223, 389560, 55065, 212077,
    294822, 248972, 65520, 31335, 273176, 44911, 301957, 236906, 54657, 83667, 140867, 382939,
    55936, 370676, 397876, 3438, 108329, 47018, 96966, 344066, 171208, 320096, 270613, 240507,
    187134, 401997, 171217, 126320, 83877, 117157, 233805, 241016, 164389, 233952, 190295, 85282,
    206065, 331413, 98326, 97061, 117203, 304636, 126460, 341173, 396732, 144807, 118271, 392939,
    409463, 274059, 108489, 213208, 379475, 213354, 409473, 249649, 244931, 394557, 407060,
    409502, 19913, 330453, 87354, 263265, 146024, 405100, 376430, 87849, 401186, 32649, 189178,
    32662, 106241, 292209, 44946, 393052, 402094, 301003, 7077, 275037, 88201, 402137, 401253,
    376503, 402149, 32716, 269158, 401278, 88445, 313721, 51369, 259855, 402451, 21666, 270512,
    306505, 306537, 225712, 77611, 407345, 24829, 174815, 382820, 100154, 185165, 409512, 345678,
    315959, 314476, 408000, 325430, 219805, 92289, 146452, 302297, 408238, 287673, 78187, 308107,
    373301, 269429, 258165, 265742, 92911, 106798, 265745, 409528, 335360, 100270, 407963, 386030,
    317445, 176706, 333474, 356630, 254298, 175350, 139009, 138567, 400252, 258264, 135662,
    331287]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [38761, 38774, 52551, 108712, 217470, 124425, 298912, 78809, 125134, 43607, 103065, 34648,
    10247, 104516, 79605, 104187, 37601, 256, 107233, 46054, 34557, 39153, 61568, 357743, 28554,
    80123, 46076, 79145, 217529, 10934, 28230, 66388, 11292, 101705, 29004, 10325, 103514, 63283,
    112546, 161522, 11854, 114873, 351618, 266670, 53934, 292427, 197563, 200110, 14792, 206421,
    72872, 236631, 139413, 209323, 62422, 139853, 129714, 199509, 150949, 70816, 142178, 101022,
    44073, 158266, 280390, 1213, 261534, 250256, 72905, 13842, 82348, 101851, 38333, 304059,
    136575, 17779, 229655, 142325, 195686, 167417, 261927, 226866, 153155, 159240, 117628, 406973,
    170062, 222971, 223416, 244063, 4350, 139515, 17147, 107528, 131106, 159500, 170497, 212606,
    288230, 244792, 305427, 396802, 133770, 401214, 402174, 378747, 22029, 58889, 336301, 401688,
    128384, 134286, 398420, 129435, 128426, 270358, 388118, 279012]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [111287, 53389, 69334, 34648, 78833, 124425, 37668, 103065, 260259, 94091, 43607, 104187,
    157751, 37615, 293632, 147212, 100739, 11292, 279561, 107233, 148657, 129990, 39153, 115889,
    149902, 94407, 217529, 357743, 94976, 281558, 208242, 66388, 249963, 10247, 115422, 66964,
    150949, 95229, 142178, 11056, 140333, 293954, 292427, 200110, 112644, 14792, 72905, 29004,
    71426, 4350, 181135, 243483, 103514, 35952, 123238, 1213, 38121, 267673, 287987, 266670, 1965,
    50445, 81975, 96366, 82348, 40720, 244212, 322007, 136575, 223310, 125235, 139413, 236445,
    303241, 142325, 195686, 153134, 355323, 190110, 127620, 139515, 151841, 36576, 247211, 168643,
    45565, 17147, 131106, 159490, 170497, 179568, 288230, 189911, 361662, 17342, 212679, 152913,
    196718, 391561, 316242, 6064, 244792, 317372, 171851, 87167, 206977, 188737, 133770, 338407,
    402218, 362885, 364578, 409545, 378747, 22029, 51817, 375092, 318876, 401688, 357314, 398420,
    146356, 280030, 174882, 156894, 350106, 109156, 301583, 401876]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [111289, 53389, 52551, 119, 69661, 78841, 37668, 37601, 27264, 69773, 260259, 100739, 279561,
    79165, 46054, 94407, 34557, 10690, 148657, 11268, 311035, 281558, 249963, 243483, 115422,
    208242, 149902, 94976, 1255, 150949, 103514, 71090, 11056, 1739, 12089, 43961, 2420, 197563,
    198511, 200110, 112644, 14792, 103681, 273076, 304336, 229612, 209323, 361662, 51096, 64665,
    45283, 35952, 63272, 129990, 63283, 267673, 12073, 266670, 205932, 13667, 50445, 211807,
    72905, 187102, 82348, 244212, 322007, 279892, 223310, 292498, 140632, 142325, 195686, 284761,
    226864, 147684, 355323, 45332, 190110, 300340, 55083, 139515, 46559, 45565, 17147, 131106,
    170497, 170526, 162019, 144264, 117104, 391561, 6064, 295684, 6445, 20082, 338407, 402218,
    58131, 409545, 245576, 375092, 357314, 280030, 265285, 174882, 350106, 301583, 401876]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [111289, 52551, 38774, 108712, 69661, 119, 10261, 217470, 34443, 26975, 27264, 34648, 69773,
    150292, 125134, 79605, 260259, 37601, 163755, 46054, 34557, 79145, 10690, 148657, 235270,
    217529, 311035, 281558, 12231, 104187, 115422, 80123, 29004, 10247, 208242, 39153, 351618,
    210758, 293978, 53934, 292427, 193955, 209323, 62422, 10378, 129714, 28477, 266577, 45283,
    28230, 63283, 94609, 12006, 267673, 114873, 287987, 249963, 360377, 233585, 197563, 13667,
    320078, 206421, 151282, 72872, 250256, 50020, 82348, 38333, 304059, 96554, 244212, 136575,
    209582, 229655, 140632, 142325, 195686, 14347, 284761, 153155, 16537, 406973, 170062, 125267,
    300340, 96913, 222971, 223416, 244063, 304336, 212606, 288230, 170526, 117104, 51094, 391561,
    409545, 75601, 245576, 378747, 22029, 375092, 381332, 134286, 398420, 265285, 398578, 129435,
    128426, 270358, 204903]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [267827, 111287, 48138, 53389, 63068, 34321, 157735, 48814, 260645, 93934, 48210, 157751, 69661,
    100642, 45153, 37541, 112232, 260259, 127362, 27264, 124466, 94152, 94131, 63110, 279561,
    94211, 37628, 78841, 169436, 34628, 94064, 61600, 48476, 45742, 37668, 93993, 10459, 124489,
    235270, 64457, 169405, 100739, 108346, 136235, 49253, 79114, 48224, 79165, 49222, 284, 107100,
    115422, 78997, 63139, 107833, 147212, 293860, 148657, 10821, 210940, 109355, 45807, 109485,
    222468, 217644, 243483, 49367, 64603, 402503, 94976, 150053, 129990, 94407, 310416, 277827,
    279279, 107233, 266610, 100922, 39846, 205876, 250115, 361399, 79565, 49480, 48853, 80294,
    158417, 12073, 68389, 266670, 248839, 101024, 149902, 150949, 35952, 101574, 64951, 66388,
    104490, 892, 334900, 109219, 1268, 95358, 112542, 158248, 150884, 11056, 101626, 199781,
    208242, 35276, 1739, 115889, 130142, 253641, 270009, 64165, 12217, 97302, 104530, 52812,
    189308, 70844, 112301, 80606, 163902, 64917, 43961, 189662, 2527, 193537, 178242, 200140,
    29747, 82348, 223275, 103708, 31007, 300434, 129194, 273076, 149223, 241016, 293533, 70579,
    254494, 1255, 80548, 1102, 28346, 140027, 310435, 266474, 29282, 198148, 267673, 112383,
    187050, 37824, 312632, 217653, 12674, 198511, 209049, 12373, 322535, 200110, 112644, 158976,
    29534, 299363, 14792, 221489, 97503, 72905, 253621, 38253, 212167, 108834, 63345, 13950,
    143067, 54922, 206523, 140137, 187769, 151537, 292498, 103444, 54979, 43125, 72317, 16524,
    402382, 280109, 355323, 190110, 284855, 83344, 42826, 50720, 223399, 143384, 50918, 241289,
    290093, 139515, 301957, 236906, 45565, 17214, 30229, 170497, 344066, 17279, 117103, 117104,
    240507, 360533, 29145, 17372, 36776, 271573, 351014, 152908, 294956, 85282, 98326, 109960,
    16079, 261850, 103497, 61699, 12295, 125702, 53985, 108814, 107954, 54072, 53800, 108377,
    61772, 107305, 2396, 357485, 327179, 81886, 50445, 12849, 211807, 250245, 81975, 13842, 71785,
    28932, 206464, 335552, 211101, 169634, 261171, 255705, 177348, 176044, 12421, 400880, 48344,
    337855, 166282, 201129, 196070, 116399, 4079, 116720, 201166, 239593, 292304, 244212, 223310,
    140619, 272509, 131606, 170220, 140630, 195397, 142325, 244235, 195686, 170758, 104973,
    343335, 164505, 131663, 14383, 153134, 162124, 46910, 117536, 316131, 31198, 282548, 44895,
    190036, 170293, 102077, 65376, 127620, 140736, 338255, 124762, 163568, 389560, 55083, 29986,
    273133, 62307, 35728, 36576, 54657, 261665, 140867, 17147, 131110, 55976, 190211, 370676,
    397876, 3438, 108329, 47018, 162019, 229993, 401997, 303281, 171217, 17342, 55365, 252912,
    38479, 147825, 178214, 312765, 190295, 47090, 242917, 149465, 341173, 196718, 391561, 362449,
    334642, 118271, 293063, 409463, 118447, 327504, 108489, 213208, 401005, 316242, 6064, 213354,
    400672, 378978, 202077, 344563, 269052, 171851, 244931, 240535, 65922, 330432, 373644, 87354,
    288860, 20082, 237796, 409556, 402094, 362893, 7077, 106297, 402149, 402289, 154425, 334731,
    402451, 362992, 270516, 306505, 289162, 186786, 340495, 214615, 401392, 197351, 172965, 89092,
    326072, 203073, 237883, 192508, 221323, 173607, 106546, 289291, 23144, 90334, 120868, 409579,
    324413, 47757, 343651, 400814, 375092, 156687, 174815, 280030, 174882, 400064, 385954, 111164,
    409599, 319053, 258161, 350106, 161744, 109156, 409532, 100270, 333474, 377166, 356630,
    301583, 383483, 139009, 258264, 334823, 401876, 292805, 326629]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [266314, 100771, 94091, 37615, 161232, 272136, 10247, 111516, 180182, 10180, 300218, 208670,
    293632, 104187, 484, 37846, 94254, 94335, 217546, 53518, 287972, 217529, 311035, 52674,
    281558, 63272, 158407, 10950, 163782, 39470, 285988, 236387, 188222, 208138, 260916, 140333,
    28693, 158061, 11738, 105731, 304941, 150266, 115562, 80492, 108366, 151017, 1213, 217597,
    11903, 27693, 380101, 46795, 402517, 233952, 304636, 70682, 269621, 290983, 1179, 62097,
    38121, 315680, 112195, 104133, 136666, 140227, 127731, 250238, 255622, 164047, 209153, 261209,
    14150, 267028, 54937, 164219, 139413, 131621, 235014, 229693, 243887, 229700, 65157, 5436,
    368572, 163243, 151841, 4864, 55987, 83713, 171208, 189911, 198764, 270613, 5612, 220859,
    331413, 351993, 379475, 244792, 19615, 393802, 288763, 409502, 393052, 301003, 401253, 21666,
    320318, 89881, 398076, 179813, 401688, 146356]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [266314, 78785, 78774, 9983, 160687, 37615, 161232, 300218, 180182, 94091, 44613, 26701, 111516,
    38786, 272007, 293632, 10180, 195356, 43727, 217546, 37846, 108290, 94254, 94588, 290024,
    158407, 217621, 39470, 142791, 195239, 285988, 217529, 396015, 311052, 311035, 52674, 208138,
    80492, 28057, 140333, 158289, 105731, 11691, 62097, 28693, 198626, 158061, 11738, 180574,
    267028, 108401, 127077, 334596, 150266, 188222, 70682, 80537, 129946, 1213, 38121, 11903,
    27693, 127731, 123552, 255622, 402517, 209153, 261209, 66452, 14150, 142235, 54937, 164219,
    139413, 95608, 229693, 304766, 153276, 5436, 368572, 218357, 55987, 189911, 5612, 187816,
    220859, 171530, 341324, 19615, 188739, 409502, 58131, 383394, 384664, 381273, 146356, 146707,
    157152, 402543]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [111275, 26614, 78785, 78774, 10118, 160687, 270371, 45351, 94298, 123087, 26641, 42664, 26701,
    43783, 293632, 195358, 11268, 94588, 217621, 272007, 217546, 290024, 63272, 44613, 396015,
    294003, 28057, 70682, 158407, 39566, 311052, 311035, 208138, 80492, 80537, 66998, 140333,
    112195, 71180, 266947, 66452, 281558, 43903, 80564, 49911, 46702, 158289, 80449, 103205,
    127731, 123552, 128781, 303946, 44154, 402517, 14150, 147391, 142235, 108401, 65197, 209616,
    239890, 218357, 170526, 189911, 270613, 187816, 56729, 237688, 58131, 281517, 383394, 384664,
    409609, 33894, 146707, 61114, 157152, 330709]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [111275, 266314, 10118, 160687, 300218, 45351, 180182, 37557, 111516, 43783, 26701, 37846,
    46054, 94254, 217546, 11268, 281558, 208138, 290024, 63272, 217621, 142791, 396015, 311035,
    10950, 28693, 39566, 94885, 13667, 105731, 108366, 62097, 12089, 197563, 140227, 266947,
    402517, 109539, 66452, 123622, 218357, 143613, 294003, 43903, 80564, 30707, 95129, 129946,
    46702, 127731, 170714, 71180, 128781, 250238, 255622, 44154, 147391, 54937, 164219, 29931,
    131826, 46559, 170526, 189911, 198764, 270613, 304941, 331413, 97061, 304636, 351993, 409625,
    305631, 409502, 393052, 301003, 58131, 88445, 409545, 21666, 347049, 225712, 134308, 146707]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111275, 267827, 111289, 53389, 63068, 34321, 48814, 93934, 48210, 26701, 160687, 100642,
    112232, 119, 69661, 26641, 37557, 27264, 127362, 123087, 78877, 94211, 10118, 78841, 260259,
    43783, 124466, 94298, 37668, 94152, 279561, 169405, 115422, 69773, 310416, 100739, 69899,
    48224, 160761, 243483, 94976, 235270, 63139, 45351, 112120, 163049, 281558, 79349, 109485,
    70069, 150053, 266610, 11350, 272031, 208138, 42664, 46054, 107862, 104200, 311035, 233640,
    217621, 11268, 250115, 104173, 79165, 80623, 125210, 128507, 396015, 250100, 104554, 112195,
    260738, 80248, 64665, 30707, 37882, 35952, 129990, 196138, 208242, 149902, 294003, 44668,
    95358, 115882, 70844, 35990, 71090, 199750, 39566, 205876, 272177, 43961, 28072, 254494,
    189308, 28346, 63272, 63283, 112542, 11056, 79950, 46702, 43754, 163902, 80449, 101626,
    187050, 260219, 198511, 13667, 82348, 136692, 136999, 103708, 376074, 17815, 46987, 43903,
    129534, 1255, 49911, 140025, 124921, 80606, 267673, 64951, 107305, 130299, 2406, 312632,
    12674, 303907, 170154, 180554, 200110, 71180, 266947, 50445, 290114, 107985, 151096, 71785,
    28932, 197612, 223269, 206523, 101870, 142963, 151537, 72126, 130228, 13396, 35681, 237116,
    402382, 316131, 96899, 339696, 233918, 139515, 371589, 36576, 304848, 45565, 107528, 161988,
    200553, 316570, 67067, 55976, 259752, 98114, 162019, 117103, 117104, 29145, 170533, 51096,
    233805, 179408, 55407, 54697, 117184, 98326, 103497, 64773, 12215, 52812, 64796, 125702,
    35213, 108814, 71028, 189553, 112383, 136463, 81653, 199839, 197563, 142218, 209049, 206265,
    138773, 229428, 128781, 81886, 288098, 303946, 111411, 250245, 170166, 206462, 54350, 13894,
    187102, 402517, 201166, 97615, 327304, 292308, 261385, 244212, 108415, 223310, 261277, 130038,
    130058, 40141, 200372, 131606, 140632, 397525, 280466, 53034, 164505, 46891, 131663, 162124,
    160968, 72317, 105400, 117536, 177081, 31198, 282548, 29931, 129194, 170293, 142349, 83167,
    73328, 82514, 278122, 45332, 406970, 304766, 65376, 42826, 50720, 270172, 127620, 16671,
    211992, 236657, 294348, 338255, 55011, 195873, 50906, 55083, 29986, 273133, 151770, 3274,
    367303, 337622, 273178, 144080, 335640, 261665, 46559, 55253, 382939, 152628, 143513, 309151,
    370676, 3440, 170526, 30287, 360533, 401997, 303281, 368903, 147825, 36776, 271573, 241018,
    312765, 143613, 47090, 250706, 56172, 14660, 380292, 51165, 149452, 149465, 391561, 262523,
    18412, 113691, 190772, 331801, 362449, 139592, 118271, 409637, 56729, 362572, 213208, 409648,
    409672, 56859, 133318, 305395, 387603, 6306, 313374, 295684, 409681, 344563, 19608, 237688,
    333792, 305561, 356912, 355630, 310826, 383735, 330436, 209937, 330925, 362885, 154128,
    409699, 58131, 402149, 45645, 281517, 32898, 154425, 402451, 245576, 328111, 306505, 289162,
    186786, 340491, 401392, 406093, 203073, 390970, 219586, 375092, 77611, 400232, 187991, 51871,
    134308, 315478, 232698, 409713, 345806, 409609, 324700, 400064, 33894, 409728, 409758, 111164,
    146707, 319053, 350106, 161744, 308395, 409762, 408026, 109162, 409532, 100270, 329294,
    375813, 330709, 302138, 301583, 148557, 139009, 409786, 266038, 402543]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [52551, 157751, 63110, 34746, 180182, 94254, 61600, 34557, 93993, 94226, 108346, 45742, 205524,
    124489, 298952, 142791, 361399, 272007, 892, 109355, 94131, 222468, 148657, 290024, 115889,
    293978, 188280, 108366, 112301, 233945, 37628, 48515, 129714, 157827, 49367, 150949, 95129,
    62097, 1739, 353840, 2527, 112644, 253641, 38253, 109539, 164219, 74366, 73256, 218357,
    397876, 70579, 12295, 1527, 310435, 158248, 29282, 11053, 12089, 200063, 357485, 189662,
    127731, 178242, 200140, 250238, 221489, 198204, 223281, 31007, 187769, 292498, 54947, 103444,
    272509, 16524, 280109, 273076, 131826, 223399, 290093, 294822, 248972, 301957, 54657, 140867,
    105731, 31561, 209323, 344066, 198764, 270613, 240507, 229993, 117157, 178214, 304941, 351014,
    380143, 381687, 213354, 378978, 381764, 305631, 407060, 373644, 87354, 402094, 7077, 75601,
    402289, 383394, 197351, 156728, 280030, 258165, 188104]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26614, 157735, 78774, 157751, 78785, 160733, 64457, 63110, 208665, 270371, 48515, 61600,
    266460, 79051, 217546, 94226, 361399, 124489, 38807, 136235, 79381, 272007, 298952, 70430,
    94131, 266670, 169436, 45742, 37629, 93993, 148657, 150949, 39846, 115889, 44613, 157827,
    28057, 290024, 112549, 66998, 103205, 2527, 112644, 253641, 223281, 142235, 140137, 218357,
    212759, 70579, 70682, 266858, 136942, 10941, 158896, 29282, 12075, 35276, 130142, 357485,
    189662, 101276, 127731, 211074, 29534, 116224, 72905, 198204, 294215, 66452, 130181, 292498,
    103444, 272509, 223399, 311154, 290093, 65197, 167496, 186016, 137450, 239739, 54657, 190211,
    31561, 344066, 229993, 17342, 55365, 381687, 213354, 202077, 171851, 87354, 7077, 45657,
    398894, 402289, 384668, 377152]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26614, 52551, 260642, 160733, 26886, 79181, 270371, 208665, 61600, 266460, 126939, 79051,
    136235, 79381, 124435, 124489, 161798, 272007, 39373, 53615, 70430, 34765, 44613, 27781,
    148657, 169539, 266505, 115889, 293978, 10968, 61747, 290024, 109413, 353840, 103205, 96191,
    80815, 50001, 253641, 196206, 144000, 218357, 37629, 28057, 266858, 10941, 94609, 52873,
    112549, 66998, 79892, 228061, 300267, 409796, 294162, 189579, 127731, 178242, 211074, 54284,
    116224, 270014, 198204, 66454, 304058, 130181, 292508, 291357, 103444, 102175, 250455, 4454,
    186016, 239739, 48929, 144103, 105704, 36630, 200588, 344066, 15696, 98223, 351014, 304631,
    409813, 381687, 300808, 262781, 357924, 106024, 262834, 381764, 87354, 372817, 402094, 75601,
    321528, 364664, 119719, 154741, 377152, 271954, 61221]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26614, 52551, 34389, 160733, 63110, 79181, 270371, 94226, 266460, 34557, 79381, 124435, 136227,
    125134, 126939, 79051, 272376, 124489, 311021, 272007, 884, 377310, 70430, 142791, 38807,
    236316, 293978, 34687, 108366, 52860, 80520, 10941, 28681, 62097, 1342, 353840, 10968, 108780,
    375292, 151275, 144000, 48929, 187823, 37629, 27781, 157827, 30701, 266858, 94609, 112549,
    12089, 109413, 300267, 317748, 200063, 193955, 178242, 211074, 327143, 54284, 116224, 270014,
    294215, 187769, 291357, 302351, 102175, 41037, 4454, 137450, 54657, 41160, 144177, 36630,
    200588, 351092, 344066, 320096, 15696, 198764, 240507, 409813, 381687, 106024, 262834, 407060,
    372817, 7077, 332494, 75601, 321526, 154741, 138338, 409834, 377152, 188104, 61221]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [111275, 111289, 63068, 52551, 266314, 34389, 93934, 26701, 48210, 45153, 26641, 69661, 119,
    10118, 43561, 124466, 37557, 123055, 94131, 63110, 260259, 235270, 69773, 43783, 37668, 94144,
    147112, 42673, 34557, 169419, 124489, 37628, 94064, 100739, 205524, 284, 123093, 112120,
    260825, 78997, 63139, 272146, 125603, 115422, 53518, 70095, 150343, 281558, 193368, 129714,
    42664, 272031, 27711, 208138, 243556, 46054, 79165, 142791, 205471, 311035, 10690, 49367,
    108366, 80520, 94609, 71090, 11268, 281573, 643, 80623, 112195, 111347, 28477, 1268, 30707,
    11985, 46702, 45283, 28346, 70878, 150884, 229038, 293978, 892, 112036, 43903, 1131, 158896,
    101626, 39566, 158417, 12089, 279597, 1527, 228061, 37929, 217558, 130419, 35681, 147244,
    254494, 1255, 97320, 95129, 35213, 12006, 62097, 28397, 267673, 163782, 158158, 81649, 348725,
    140227, 346538, 13667, 250245, 151096, 38253, 109539, 82348, 97615, 261385, 136999, 142963,
    244212, 272859, 187769, 164219, 223416, 107528, 270613, 233945, 378427, 74270, 129534, 97302,
    52812, 80564, 63272, 101574, 63283, 61725, 71028, 70651, 80984, 40608, 200063, 254683, 101668,
    266947, 158996, 81872, 211779, 187102, 63244, 142958, 292308, 29009, 31007, 209582, 143104,
    209200, 71483, 237116, 16498, 402382, 45332, 218004, 131826, 300340, 96913, 97920, 55083,
    262092, 218320, 137366, 49838, 209323, 162019, 261727, 117103, 117104, 187823, 29145, 51096,
    117157, 178214, 132525, 181741, 73944, 400644, 132737, 223083, 356709, 249605, 186077, 266577,
    124611, 2406, 351571, 130372, 185812, 123608, 112663, 294215, 239585, 327304, 379857, 29840,
    140632, 300637, 397525, 170738, 272901, 195686, 290182, 164505, 46910, 284761, 226864, 160968,
    300098, 117536, 176099, 147684, 29931, 278122, 304766, 65376, 270172, 143318, 294348, 55011,
    73517, 55065, 409842, 273133, 294822, 31335, 175952, 63389, 159388, 267068, 50198, 144080,
    178330, 54657, 46559, 41160, 105731, 108329, 144264, 152835, 240507, 178183, 303281, 14624,
    233952, 304941, 143613, 206065, 304621, 85301, 56174, 14660, 311676, 117301, 113528, 48584,
    284913, 200700, 367114, 16231, 273267, 131531, 85563, 31959, 178227, 409858, 311975, 380143,
    391561, 18496, 32102, 118271, 171549, 409637, 295380, 285547, 243190, 137900, 145001, 365674,
    86676, 256300, 409473, 191103, 313374, 305475, 327587, 87096, 305631, 244931, 394557, 407060,
    383735, 373644, 350278, 224072, 263265, 228458, 20111, 211273, 409886, 6715, 407116, 219097,
    32529, 20476, 393052, 288986, 7077, 403305, 409893, 114302, 380548, 58131, 45645, 409545,
    75601, 325720, 313774, 7636, 245529, 33001, 347049, 409916, 380676, 348199, 203073, 58987,
    75709, 371212, 347137, 372043, 374981, 51534, 124271, 340194, 37176, 407309, 246473, 276848,
    278709, 279667, 42135, 134294, 299816, 225773, 216465, 24829, 91868, 219687, 174815, 315478,
    265318, 409512, 129435, 403780, 397681, 47918, 240228, 408238, 368156, 287673, 92340, 363585,
    232774, 270358, 135220, 350106, 265745, 408026, 109162, 284477, 380957, 102942, 302138,
    188104, 93149, 175350, 148557, 139009, 329429, 409930, 277645, 226226, 138662, 146955, 136014,
    333655, 236021, 106901, 325708, 375218, 409948, 329554, 350861, 160664]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [267827, 38774, 34321, 94254, 217470, 10261, 34443, 78946, 208670, 112232, 300218, 37589,
    108346, 37601, 69911, 136235, 93993, 112083, 10378, 129675, 100771, 169405, 163755, 277827,
    226468, 377296, 150292, 45838, 10950, 104320, 48224, 27476, 222474, 361399, 64457, 243527,
    104133, 317044, 53934, 236387, 12231, 11053, 28693, 293954, 163706, 250115, 266610, 37824,
    104088, 484, 80347, 217738, 80548, 12295, 1414, 28230, 206226, 44086, 28565, 114873, 104490,
    210758, 1899, 13637, 221489, 97503, 206523, 96554, 322007, 17815, 236631, 17920, 357805,
    320096, 233805, 85282, 97061, 35919, 260949, 95358, 124587, 140027, 310435, 70844, 158248,
    29282, 35254, 71045, 193955, 357477, 209049, 178242, 170714, 339875, 320078, 255622, 151073,
    198204, 136704, 254942, 54937, 142257, 50615, 396479, 244235, 14347, 74366, 162124, 316131,
    282548, 131726, 153155, 190110, 95991, 125267, 222998, 149223, 65520, 4766, 140867, 309151,
    370676, 179579, 401997, 170533, 83877, 241016, 331413, 98326, 132888, 56659, 379475, 213354,
    407684, 19957, 146024, 402094, 154129, 88201, 189207, 402451, 245576, 119919, 264104, 375092,
    407341, 77611, 391407, 134286, 398420, 92289, 146452, 308107, 258165, 407770, 92911, 135296,
    388118, 407963, 356630, 289921]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [267827, 53389, 34321, 94254, 34746, 100642, 112232, 27264, 279561, 37601, 108346, 64457, 93993,
    45742, 94211, 129675, 169405, 48224, 277827, 107862, 45351, 109485, 94976, 266610, 104320,
    148657, 28693, 250115, 361399, 27476, 104554, 149902, 104088, 150949, 129990, 310435, 112542,
    11056, 189553, 85282, 260738, 64665, 217738, 80548, 12295, 1414, 70844, 158248, 199750, 11053,
    80449, 208242, 205876, 187050, 43961, 188280, 357485, 178242, 112644, 13637, 221489, 197612,
    17815, 396479, 272509, 316131, 223399, 45565, 280538, 397876, 243483, 70579, 104530, 189308,
    299325, 64796, 49911, 35952, 140027, 29282, 53800, 272177, 107305, 189662, 209049, 206265,
    200110, 170714, 255622, 151073, 206462, 54350, 253621, 28932, 402517, 206523, 101870, 223310,
    151537, 195397, 142325, 244235, 74366, 162124, 72317, 282548, 355323, 190110, 357805, 147714,
    50720, 96907, 149223, 290093, 113232, 65520, 371589, 4766, 335640, 140867, 309151, 370676,
    273217, 47018, 320096, 401997, 171217, 170533, 233805, 36776, 241016, 331413, 97061, 380292,
    362449, 213208, 133318, 213354, 378978, 295684, 305561, 355630, 146024, 237796, 402094,
    301003, 402137, 402149, 154425, 402451, 21666, 245576, 306505, 306537, 296744, 390970, 375092,
    77578, 77611, 409713, 146707, 258165, 135296, 100270, 301583, 138567, 330940, 308643]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [267827, 53389, 34321, 311021, 78946, 100650, 112232, 78877, 124435, 27264, 279561, 78941,
    139835, 69899, 103371, 45351, 48224, 109240, 27541, 266610, 125134, 27781, 260775, 45838,
    377310, 206226, 250115, 107862, 109485, 115882, 105263, 217621, 272376, 310416, 260738, 39190,
    44668, 80449, 104554, 353840, 210758, 43961, 108780, 243483, 64796, 52860, 35952, 10941,
    101093, 208252, 70750, 205876, 1342, 48839, 375292, 116224, 270014, 17815, 316131, 45565,
    233805, 150292, 64665, 30701, 299325, 12295, 95358, 49911, 140025, 129990, 108814, 70844,
    52873, 11056, 199750, 79950, 112549, 151052, 189553, 12263, 187050, 94662, 272177, 107305,
    193955, 209049, 54284, 303946, 206462, 54350, 402517, 223269, 223310, 200372, 162124, 72317,
    159204, 84524, 17920, 42826, 50720, 127620, 16671, 153276, 144000, 41043, 248972, 4454,
    255812, 186016, 137450, 304848, 152628, 312985, 259752, 370676, 351092, 320096, 30287, 147825,
    241018, 378135, 117184, 250706, 331413, 98326, 149452, 409813, 381687, 362449, 409958, 213208,
    274173, 409648, 133318, 262834, 6204, 305427, 182290, 295684, 6399, 305561, 98767, 274527,
    409699, 402149, 58276, 321526, 154425, 402451, 245576, 306505, 356101, 346469, 296744, 154741,
    161744, 100270, 301583, 409786, 308643, 124313]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [53389, 38774, 94254, 217470, 37595, 78946, 78877, 100829, 311021, 34443, 10261, 112083, 37601,
    106991, 139835, 69911, 10378, 64032, 163755, 226474, 109240, 125134, 285987, 220, 104320,
    27476, 104344, 45838, 377310, 105249, 45351, 260738, 236387, 39190, 11056, 199750, 48839,
    353840, 163706, 272376, 317562, 270385, 53934, 64457, 484, 64796, 12231, 80449, 210758, 43961,
    317044, 52816, 222241, 1899, 12675, 221489, 150292, 43674, 632, 217738, 12295, 52860, 260948,
    28230, 206226, 43754, 28565, 108780, 107305, 320078, 116224, 272115, 236631, 17920, 170858,
    98372, 127674, 131400, 80347, 46241, 140025, 158248, 35254, 70750, 151052, 94662, 38153,
    109661, 339875, 80815, 261324, 378302, 14793, 151073, 54350, 223269, 108951, 211893, 229495,
    14347, 341091, 72317, 302351, 153155, 72398, 357805, 130790, 97981, 144000, 294796, 255812,
    186016, 68751, 312985, 370676, 179579, 218099, 351092, 83876, 208534, 241018, 312765, 96058,
    378135, 331413, 209687, 16125, 56500, 223071, 248612, 132723, 315569, 282754, 409813, 381687,
    274173, 133318, 409983, 262834, 407684, 305561, 263162, 19957, 118895, 392230, 321526, 296744,
    286383, 408344, 397091, 258903, 33326, 361345, 338960, 279451, 391407, 24755, 407770, 100285,
    350206, 289921, 284507, 43516]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [52551, 100650, 111289, 93934, 260642, 37557, 34628, 27163, 78877, 124435, 167, 78833, 192,
    49222, 52692, 35168, 226451, 69773, 94284, 125134, 169419, 34535, 78941, 115383, 69749, 37668,
    38893, 112120, 34947, 45351, 78997, 68312, 100739, 10358, 27781, 147112, 260738, 42673, 34668,
    34557, 70069, 281558, 311035, 189452, 39373, 148686, 39190, 322422, 260817, 125582, 70095,
    272146, 43860, 95305, 127385, 593, 115457, 1548, 70901, 44747, 44668, 80638, 5302, 80446,
    12263, 53551, 195989, 208834, 176000, 320562, 129946, 115882, 95270, 150319, 107801, 79533,
    114818, 54030, 129796, 129810, 43903, 150905, 80606, 104448, 37921, 70361, 104573, 293978,
    27541, 27673, 247978, 115672, 361412, 39334, 316031, 70451, 205564, 199665, 1255, 282182,
    10941, 48839, 353840, 95054, 300267, 272376, 281581, 112036, 236340, 157929, 319314, 53741,
    107911, 103306, 45404, 104173, 125786, 147157, 163706, 43961, 52816, 222241, 46054, 64083,
    294003, 45989, 334902, 52873, 123245, 189225, 80564, 158122, 129889, 108780, 66464, 30707,
    63283, 11056, 1697, 254494, 266577, 62097, 35124, 101093, 142801, 124621, 3697, 199750,
    288033, 79950, 112549, 129534, 195827, 49953, 35191, 351076, 266685, 282388, 114928, 320454,
    321439, 205740, 112700, 247156, 331641, 201064, 163395, 82365, 67424, 82387, 261385, 299218,
    168546, 242341, 72081, 13363, 316690, 13396, 35826, 12006, 49975, 407614, 82814, 270061,
    36070, 13450, 130309, 109676, 170695, 253733, 3841, 130419, 13571, 163970, 151275, 109509,
    327162, 303946, 206387, 29641, 371388, 255705, 4013, 164437, 50512, 200235, 243609, 313069,
    169924, 223269, 54911, 158611, 304058, 151504, 136999, 241134, 360295, 13335, 130181, 35678,
    40131, 272986, 243694, 317748, 80984, 2406, 116628, 45438, 333742, 243618, 197563, 272568,
    130372, 138773, 266723, 37949, 116224, 250245, 159023, 74288, 362088, 96361, 54350, 253629,
    164018, 197266, 317640, 164033, 71309, 39996, 338077, 237060, 384892, 408600, 360461, 164461,
    29731, 2985, 50531, 96500, 82325, 167326, 292304, 223310, 14982, 167382, 140725, 65129,
    244322, 212018, 294604, 193623, 140756, 55083, 212077, 143988, 4454, 201262, 3205, 377574,
    113258, 312203, 67283, 31459, 242186, 84900, 36568, 5528, 36576, 50206, 3311, 84947, 161988,
    331666, 164696, 325752, 312654, 378135, 56174, 97070, 55449, 101490, 117220, 55460, 273255,
    140533, 62000, 98372, 223071, 144540, 49855, 249605, 186077, 115754, 12215, 97302, 290801,
    193955, 62139, 55598, 124654, 300333, 54284, 12849, 111409, 267959, 321990, 272745, 270014,
    55604, 206462, 81329, 236510, 161899, 196070, 142963, 142303, 143145, 131606, 233874, 15041,
    341091, 176099, 35699, 190048, 83215, 278122, 45332, 130740, 72398, 189796, 143311, 229928,
    222923, 270172, 3060, 127620, 309008, 348685, 143936, 83417, 73489, 143954, 50792, 131945,
    262079, 82618, 241273, 56360, 102175, 300523, 55051, 50931, 144000, 48651, 339696, 110185,
    63389, 5491, 159388, 113267, 408622, 390701, 31489, 55193, 113312, 55886, 239739, 196639,
    295055, 107528, 67065, 259752, 190423, 161018, 152735, 179601, 194301, 35756, 85099, 14577,
    319504, 132358, 222686, 132374, 304927, 267148, 368903, 312233, 312765, 288129, 164738, 14660,
    325234, 16061, 212695, 331336, 139548, 31863, 16172, 152985, 357854, 143667, 124791, 315569,
    223083, 97196, 31926, 63511, 43329, 85570, 356709, 166475, 334611, 84275, 113570, 228136,
    196582, 409995, 128781, 299362, 186370, 44154, 254973, 400382, 54451, 287795, 304020, 105345,
    302621]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [82493, 300637, 397525, 212187, 286675, 116822, 280466, 237116, 247184, 160968, 302329, 72317,
    186707, 84524, 130679, 36459, 302351, 83222, 181374, 29979, 228374, 65375, 102099, 304455,
    4132, 162185, 226684, 299555, 262092, 170384, 29986, 206636, 158740, 15447, 4531, 197711,
    186016, 46559, 55253, 286232, 370676, 335423, 36630, 262154, 268448, 209323, 181540, 96040,
    240777, 164389, 132525, 152918, 331707, 126351, 325252, 304977, 117301, 248612, 400644,
    132723, 132737, 131457, 30597, 350911, 3688, 325320, 217941, 282632, 240736, 14059, 217822,
    243822, 236762, 124691, 14376, 105400, 147684, 65378, 374596, 41043, 111649, 84771, 159346,
    181495, 31510, 187617, 153350, 17317, 181191, 196687, 410004, 149452, 171369, 409625, 397803,
    300753, 348839, 352081, 410024, 196751, 86099, 409813, 195496, 381687, 334650, 408275, 5667,
    118345, 182008, 322037, 177554, 410040, 390825, 197824, 409637, 223712, 223737, 410056, 56686,
    41451, 353892, 352218, 145020, 335792, 56729, 171678, 408682, 410065, 18794, 379501, 118563,
    405820, 262755, 244605, 56859, 145192, 133318, 243387, 213328, 149566, 253031, 313335, 201876,
    110473, 374677, 113954, 255061, 243216, 6145, 262834, 404172, 410080, 305427, 309450, 410109,
    300912, 86846, 189389, 405521, 182290, 182367, 6456, 383652, 251295, 344563, 202166, 141251,
    383208, 202214, 387659, 269052, 114130, 110517, 241520, 316752, 398297, 106171, 98726, 118607,
    213727, 47303, 110572, 295890, 398316, 334937, 288780, 383735, 19930, 305751, 19957, 305773,
    57443, 202429, 133798, 125373, 228458, 237796, 410125, 20116, 254102, 325086, 367522, 209984,
    357573, 408817, 406713, 410132, 375660, 380198, 213932, 263414, 138136, 409886, 57687, 133952,
    118895, 171988, 172008, 87636, 191485, 207250, 302750, 394639, 224280, 392767, 396111, 325911,
    32560, 385238, 382773, 254773, 57838, 386723, 362876, 288986, 403305, 397960, 191829, 119434,
    219246, 410157, 354048, 323737, 404949, 119522, 410161, 43422, 21237, 75533, 251841, 332503,
    75601, 245463, 378468, 405567, 410186, 321526, 318346, 196951, 388033, 7605, 410196, 410208,
    367768, 402451, 306459, 390035, 327995, 88826, 21748, 410230, 33001, 220249, 44467, 159879,
    408996, 172871, 361718, 257024, 361740, 326769, 231572, 326042, 112004, 37132, 245636, 306595,
    347133, 322334, 22243, 59021, 125382, 326963, 395360, 410248, 371212, 391794, 371502, 259634,
    374981, 275757, 395390, 159937, 162625, 231762, 22403, 410263, 203329, 410282, 197029, 8151,
    173292, 275860, 287726, 403414, 110898, 358567, 89633, 8310, 348244, 197042, 260366, 187930,
    120316, 361248, 328386, 220693, 410294, 410315, 330566, 410333, 240037, 240053, 387861,
    186209, 354111, 238094, 8441, 280582, 162670, 281221, 120732, 176463, 107676, 369501, 186557,
    316635, 76577, 23197, 90425, 247477, 410343, 45012, 276107, 173879, 307102, 8768, 276147,
    386541, 377996, 410364, 386550, 23466, 410381, 286445, 284091, 215656, 373118, 410391, 155981,
    281475, 410410, 410425, 270324, 307263, 23604, 334114, 37293, 316662, 410441, 215795, 161134,
    318686, 311935, 234493, 9365, 410460, 174284, 278628, 350321, 9476, 23847, 410471, 376836,
    393994, 393301, 60199, 333124, 91104, 342392, 328999, 410495, 184685, 410499, 174379, 388679,
    382347, 318824, 91318, 321847, 348054, 156470, 410522, 227550, 410534, 91346, 329050, 380938,
    174521, 267801, 314292, 177831, 394324, 394037, 399977, 179862, 24261, 367042, 307726, 166730,
    204278, 77225, 297766, 347776, 410550, 401661, 363425, 410567, 134091, 276848, 409269, 297844,
    24632, 385860, 174757, 51904, 409304, 390143, 410587, 314459]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [160215, 315478, 92079, 238624, 278788, 129307, 216580, 403780, 240228, 278810, 410604, 277129,
    228869, 122070, 408238, 176627, 225979, 284366, 269408, 292777, 134755, 410617, 319926, 92508,
    240562, 386396, 246782, 175069, 156970, 271944, 410625, 265598, 92638, 255566, 265634, 241878,
    241901, 409758, 360184, 321605, 259049, 246862, 278934, 111165, 138338, 319964, 324807,
    409599, 383387, 234741, 375582, 141717, 146741, 109162, 185445, 62899, 382525, 410650, 260042,
    386030, 34026, 291247, 320545, 308520, 320129, 217103, 52367, 359247, 302138, 359521, 265948,
    148557, 258224, 175368, 373381, 409786, 298572, 410660, 298577, 409930, 93427, 397450, 141840,
    290785, 350812, 93454, 277645, 239341, 135845, 226226, 292805, 298669, 394181, 226288, 207973,
    122780, 391275, 122838, 356667, 363754, 146974, 333655, 64440, 236021, 286649, 217423, 383433,
    205270, 148637, 324984, 138677, 353768, 302954, 385066, 354934, 359669, 240406, 266268,
    123025]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1,
  0, 1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [111275, 53389, 26616, 108712, 34389, 26701, 26641, 69661, 119, 78853, 193336, 52564, 10118,
    317, 78946, 327, 260259, 63587, 38836, 220101, 139835, 69972, 285626, 260661, 42638, 101055,
    10431, 63180, 34687, 107874, 199193, 26992, 129714, 139334, 115422, 34943, 94533, 26730,
    27117, 10564, 208138, 243556, 205471, 260775, 27647, 37706, 123093, 285987, 10378, 107189,
    79997, 259370, 42664, 235270, 35813, 27711, 53518, 150055, 28389, 208252, 11268, 884, 636,
    199344, 1005, 94662, 228061, 377310, 69943, 150292, 643, 260948, 94609, 266525, 272031, 64649,
    105249, 80449, 97320, 79645, 317568, 70430, 359957, 303726, 175769, 70750, 64104, 111347,
    35892, 206226, 229038, 112195, 108830, 28055, 101551, 69447, 64796, 52860, 128708, 35213,
    101599, 71090, 150767, 267673, 107305, 130299, 96180, 70584, 80503, 161506, 108806, 95373,
    162037, 104101, 150926, 228321, 136964, 194001, 195665, 53852, 80623, 28669, 68500, 140025,
    101574, 229067, 107970, 46702, 112313, 1342, 70651, 112394, 331691, 2328, 220789, 116201,
    378302, 151096, 244212, 142253, 72207, 273153, 243936, 187204, 290216, 362137, 51096, 220332,
    63272, 299111, 1317, 151052, 348725, 270866, 339875, 346538, 280896, 13667, 389748, 299394,
    112685, 55629, 40709, 187769, 116401, 211893, 209585, 149186, 125871, 84656, 73513, 74464,
    365418, 15266, 115109, 67220, 49838, 267068, 151790, 288331, 255812, 170948, 380028, 17087,
    151886, 344147, 137448, 178305, 385083, 54657, 143513, 218384, 98131, 132332, 85055, 351092,
    56120, 181532, 29145, 102266, 83876, 267159, 127674, 30549, 294406, 337377, 63252, 152075,
    74270, 150734, 61725, 71028, 39566, 2306, 284674, 196478, 109502, 266957, 196522, 81872,
    272115, 170166, 82348, 299471, 13218, 327304, 101425, 97623, 348620, 291357, 164469, 108980,
    143759, 16498, 46910, 299531, 159204, 29931, 85624, 115071, 73328, 180919, 167442, 320163,
    304766, 190385, 315075, 83370, 73481, 268352, 55011, 97955, 85673, 195873, 162242, 140431,
    159339, 273425, 137366, 31335, 117018, 206652, 65587, 149237, 261661, 243964, 113307, 111605,
    68751, 144080, 261665, 312985, 144177, 67560, 300703, 144195, 206700, 261424, 321453, 270613,
    153385, 50283, 149301, 399636, 96058, 132622, 304621, 331409, 290058, 227867, 404905, 208296,
    291717, 209379, 327344, 248022, 124770, 248061, 270975, 18137, 131372, 84164, 85563, 67341,
    284791, 3659, 5278, 240527, 340674, 230076, 367405, 354671, 18306, 262511, 197774, 177568,
    285547, 148040, 18773, 284993, 410673, 365674, 230470, 305395, 141216, 407703, 285053, 410690,
    362641, 218834, 32178, 331895, 6399, 317997, 295795, 305561, 370764, 407060, 355647, 350278,
    209937, 57413, 145954, 410709, 20111, 356958, 274626, 57573, 148327, 197947, 20378, 410729,
    20476, 146286, 164874, 393052, 354448, 7079, 409893, 191803, 154163, 340140, 372897, 347903,
    7518, 251880, 245482, 231406, 183372, 202795, 254422, 362981, 361704, 313844, 192165, 380676,
    58851, 346469, 296744, 203073, 154741, 22309, 407236, 258903, 225048, 37176, 364023, 391817,
    379181, 409381, 42375, 337009, 122378, 92649, 293721, 399472, 238987, 52208, 410736, 175181,
    258150, 350106, 407770, 106779, 33972, 384354, 408026, 402475, 359648, 314712, 25824, 157330,
    188104, 351814, 356653, 373411, 337067, 66238, 343119, 142662, 379396, 363815, 391415, 260559,
    78574, 122950, 106935, 139286]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69603, 93903, 38774, 45153, 26634, 43561, 64032, 63132, 100634, 100829, 100670, 199388, 43674,
    123055, 124489, 37595, 163755, 125147, 308893, 106991, 27099, 260149, 34762, 53449, 217470,
    114861, 293954, 26770, 12227, 95129, 222015, 210758, 80005, 53934, 64728, 69911, 53607, 35254,
    27850, 81642, 200920, 261030, 1268, 28327, 80520, 45283, 1157, 115767, 1813, 28565, 163782,
    104642, 211779, 320078, 170858, 244141, 45227, 254336, 46241, 95565, 44813, 129470, 80972,
    259382, 378055, 45482, 82878, 113034, 68610, 294215, 229359, 50132, 236631, 194116, 212240,
    340925, 262031, 74432, 128938, 29111, 178183, 233945, 241018, 15974, 206065, 117184, 51138,
    39836, 16199, 46231, 379883, 305061, 282754, 410752, 263162, 244949, 142499, 263265, 182760,
    395965, 167782, 316363, 114300, 392230, 187450, 403325, 58987, 341897, 271897, 210239, 347208,
    124271, 33326, 279451, 205019, 319253, 235622, 350861, 185641]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [66864, 63068, 43561, 124466, 27264, 63132, 100634, 68217, 48210, 34455, 301749, 61594, 26770,
    26886, 48224, 160733, 37629, 94064, 168401, 79181, 115405, 284, 125147, 70202, 217621, 63139,
    308893, 69899, 79381, 49367, 123055, 53449, 266460, 53529, 94787, 109382, 27099, 199388,
    44628, 109485, 210758, 136399, 210923, 243483, 94260, 114861, 53615, 180214, 53779, 140032,
    79892, 158168, 272032, 1268, 49911, 28346, 136301, 70398, 53934, 64728, 81048, 229359, 260766,
    104192, 64665, 12305, 45227, 44047, 28329, 95129, 35952, 293028, 1813, 1658, 63296, 272168,
    95565, 163782, 109413, 136463, 12627, 294162, 62148, 206265, 113034, 97981, 170858, 181455,
    55102, 51016, 30287, 143741, 30701, 12117, 52812, 299325, 80520, 45293, 35256, 66989, 70994,
    112383, 272177, 104646, 112634, 189579, 272583, 147372, 140227, 158996, 200156, 272729, 45482,
    321357, 198223, 209543, 247183, 14404, 82514, 42826, 50720, 112483, 74432, 241257, 105550,
    236704, 41037, 140818, 153322, 310492, 139515, 48929, 152628, 98099, 98114, 162019, 178183,
    241018, 206736, 132481, 117184, 47094, 244141, 55430, 330362, 226964, 97111, 113528, 46231,
    292539, 118271, 400598, 322942, 357924, 106024, 305344, 315261, 86756, 357959, 57149, 191172,
    332101, 263265, 202695, 182760, 172115, 154128, 119278, 159751, 114302, 332494, 154425,
    380655, 194826, 154563, 245576, 99106, 183604, 403325, 409345, 92556, 25598, 161744, 165698,
    301583, 235622]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49210, 148, 27264, 198418, 63132, 26634, 123047, 48814, 48224, 43674, 250115, 10082, 107788,
    34598, 94523, 161798, 70202, 37629, 125147, 158168, 199687, 79181, 94064, 388, 208117, 312840,
    266460, 199415, 53934, 199388, 126939, 44628, 109485, 180214, 124536, 243483, 61602, 79381,
    49367, 160778, 243124, 44047, 39487, 53529, 279887, 28681, 124514, 64728, 185798, 152166, 428,
    63139, 293643, 272032, 28338, 35990, 95145, 272168, 70247, 158996, 114973, 148999, 3312,
    153503, 5224, 54051, 189310, 45293, 35952, 35256, 66989, 11426, 71009, 158417, 259699, 123296,
    81153, 200156, 45486, 167333, 130473, 355374, 103708, 116766, 12556, 101891, 130228, 164234,
    239840, 402657, 112483, 223005, 262376, 198710, 170858, 171167, 181455, 236704, 41037, 286271,
    152513, 294609, 367303, 48929, 369572, 96935, 4800, 200553, 152596, 98114, 200588, 5612,
    241018, 132481, 117184, 47094, 126037, 244141, 55430, 380292, 61987, 205819, 17535, 85453,
    109608, 110361, 16199, 335690, 397619, 154128, 316376, 255177, 335260, 332494, 410769, 332518,
    380655, 21850, 183551, 360676, 183604, 403325, 343177, 75667, 33226, 409345, 377128, 141728,
    277425, 321936, 160542, 61221, 235622, 410797]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [49210, 69603, 93903, 26680, 148, 45153, 43561, 38774, 26634, 217470, 168401, 123055, 43674,
    236370, 70202, 79605, 100634, 208117, 44628, 243124, 226499, 40575, 163755, 48814, 161798,
    279887, 53934, 185798, 293643, 44047, 71009, 10968, 114999, 320074, 2725, 11690, 95129, 46241,
    115767, 44813, 250221, 327249, 223196, 71716, 123399, 170323, 4182, 171167, 153503, 15974,
    117184, 47094, 126037, 82766, 110361, 16198, 18172, 355036, 167782, 159751, 255177, 360676,
    173047, 245653, 33226, 22343, 183924, 226155, 235622]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [111275, 53389, 160687, 26641, 48210, 26701, 69661, 63132, 68217, 119, 27264, 123047, 48814,
    124466, 160733, 198418, 260259, 270371, 42559, 26886, 285626, 43783, 79181, 123087, 115395,
    37629, 208665, 43619, 260661, 61600, 199415, 161798, 101055, 48224, 27099, 94298, 107874,
    63587, 63139, 530, 199192, 100810, 266460, 272007, 126939, 115422, 69899, 208138, 61594,
    10564, 217621, 79316, 70202, 79381, 53779, 125210, 250115, 104200, 37706, 107189, 11268,
    266505, 189534, 210923, 52712, 243483, 340025, 10431, 254334, 35813, 109485, 80449, 1005,
    158168, 42664, 124536, 272031, 235270, 28055, 27979, 376019, 26996, 128507, 79165, 53615,
    369527, 292415, 180214, 160778, 105263, 94260, 44628, 114861, 150055, 35888, 64796, 49911,
    28338, 124514, 94787, 79892, 129741, 44047, 108814, 208252, 79997, 64728, 103497, 64665,
    272032, 30701, 72782, 35952, 95373, 95421, 63296, 140032, 166235, 70430, 53934, 303726,
    175769, 64773, 12305, 368552, 69447, 53852, 52860, 94609, 35256, 267673, 272168, 228061,
    322578, 293028, 112313, 163902, 66989, 111864, 109413, 112195, 10968, 64104, 198511, 189579,
    13538, 178098, 12556, 28681, 150767, 272177, 107305, 127701, 12627, 221462, 81048, 136964,
    142218, 97392, 194001, 81762, 206265, 158996, 377322, 50437, 45482, 253633, 151096, 268257,
    402517, 82348, 130473, 292465, 129492, 51181, 67341, 63252, 5224, 5278, 143741, 220332,
    189310, 80623, 35213, 28669, 136613, 39566, 104101, 112383, 136463, 112394, 331691, 316100,
    40599, 220789, 104646, 304167, 62148, 195665, 12743, 143054, 80815, 178092, 81153, 114973,
    280896, 13667, 168484, 112685, 201166, 209543, 66454, 167333, 97615, 327304, 244212, 108415,
    142253, 140619, 130228, 189358, 46891, 83167, 270159, 167450, 65147, 73513, 170858, 159339,
    218305, 236704, 286271, 4394, 357818, 190176, 233918, 3274, 83630, 48929, 144103, 200553,
    152596, 98114, 137501, 290216, 244141, 271677, 149352, 248022, 63799, 383033, 223498, 159576,
    284791, 152075, 16360, 240527, 149395, 12117, 266858, 49891, 45293, 140025, 195358, 129990,
    71090, 27530, 266558, 303697, 1317, 284682, 112626, 12397, 140086, 310461, 123296, 389748,
    223181, 389009, 164469, 72207, 130544, 400926, 140632, 228228, 168576, 153108, 53034, 164505,
    123708, 46908, 117536, 159204, 167427, 14404, 31198, 73328, 405414, 151648, 341128, 304766,
    42826, 50720, 402657, 112483, 294348, 74432, 84656, 340667, 55011, 241257, 171167, 170367,
    55065, 223047, 41037, 166336, 310472, 180671, 74532, 153322, 340095, 73761, 65587, 294837,
    367303, 98073, 105704, 261665, 96959, 316570, 143513, 98099, 170526, 200588, 162019, 15696,
    362137, 117104, 56120, 170995, 401997, 36776, 117184, 190536, 47094, 123436, 84047, 250734,
    330362, 380292, 267159, 327344, 147561, 223466, 302678, 161626, 56500, 109608, 84164, 385424,
    294406, 335690, 227882, 208965, 410813, 292539, 262511, 391195, 295268, 262523, 319592,
    118271, 177568, 400598, 322942, 5743, 86459, 133257, 18769, 251054, 392814, 230302, 177901,
    133293, 408717, 357924, 5917, 337666, 106024, 368369, 230434, 410823, 400672, 19101, 410832,
    305395, 315261, 256392, 357959, 145719, 310826, 19712, 209937, 213797, 355693, 213822, 288860,
    171931, 202695, 408861, 20378, 329746, 372817, 362885, 154128, 409893, 159751, 114302, 7203,
    372861, 404378, 58131, 340140, 332494, 259836, 410853, 281517, 75595, 321787, 289074, 254422,
    408963, 315372, 245576, 255269, 313844, 186786, 326757, 89037, 183604, 203073, 319782, 154741,
    51484, 343177, 22225, 75667, 109093, 22352]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [379152, 225048, 317193, 225128, 33404, 379181, 91714, 187991, 299816, 401719, 185130, 259129,
    232698, 241832, 409345, 388852, 33934, 25598, 42400, 350106, 161744, 410871, 321936, 377152,
    301583, 271954, 139009, 241911, 265961, 353597, 122542, 246910, 61221, 66238, 401926, 142662,
    235622, 241954]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0,
  1) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [26616, 66864, 34389, 10118, 112232, 38836, 139835, 34321, 220101, 301749, 193336, 100634,
    78853, 69972, 310416, 79051, 519, 64071, 168401, 317, 34455, 27117, 308893, 26770, 259370,
    129714, 27647, 377310, 63180, 34687, 199388, 139334, 111347, 150292, 53529, 61747, 97320,
    61779, 1342, 260766, 28329, 46702, 70750, 136301, 884, 272583, 180554, 229359, 262376, 51016,
    98322, 74270, 330002, 70927, 101574, 300280, 163878, 70651, 104554, 359957, 130299, 200063,
    111578, 272729, 113034, 101866, 291357, 316131, 82514, 140400, 50906, 181455, 250455, 259404,
    243936, 139515, 54657, 152628, 312985, 149301, 236934, 181532, 178183, 176970, 17535, 85432,
    113528, 233983, 45613, 230076, 197774, 139592, 133300, 295684, 6399, 253855, 237688, 332101,
    20111, 274626, 197947, 146286, 7079, 191803, 402149, 323826, 154425, 42375, 33857, 384358,
    409762, 188104, 291456, 399557, 379396]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [26614, 195206, 315674, 66864, 93956, 112232, 43582, 94152, 34321, 301749, 220101, 100634,
    79051, 159, 310416, 79068, 34455, 27117, 333720, 160761, 79349, 308893, 111827, 100829, 64649,
    10400, 44613, 34765, 61747, 66998, 101626, 61779, 266487, 64951, 109384, 70437, 260219, 81073,
    97320, 124921, 199781, 169539, 136301, 359957, 130299, 136692, 196206, 117103, 150797, 70927,
    1285, 28329, 28210, 310434, 95145, 163878, 101606, 193457, 287454, 80248, 103205, 409796,
    107280, 109626, 39909, 127731, 200110, 211074, 272729, 223566, 125252, 152162, 72126, 268612,
    195413, 50906, 181455, 250455, 16841, 365428, 152513, 162299, 236282, 255852, 304631, 85432,
    113528, 40520, 50395, 44357, 190740, 400954, 171681, 398682, 237466, 262781, 247359, 387603,
    295684, 198919, 333916, 372744, 255177, 409699, 402149, 323826, 183320, 154425, 192068,
    364664, 183572, 41821, 33857, 319053, 384358, 409762, 330709, 395509, 410881]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [0, 195206, 110, 93956, 34389, 108712, 34321, 43582, 139835, 310416, 38915, 10400, 100829,
    79051, 279887, 70990, 28294, 109384, 79068, 10318, 79127, 10877, 61747, 34455, 150292, 390,
    160761, 34598, 27647, 53529, 12300, 310434, 61779, 229071, 208215, 69943, 66886, 150797,
    49887, 28210, 104223, 103205, 195413, 262376, 111923, 196206, 85432, 85453, 44357, 193359,
    293643, 108279, 293950, 54051, 242859, 1285, 28329, 101606, 109626, 111578, 180554, 197573,
    12771, 211074, 259729, 104853, 85652, 74464, 50906, 152481, 115111, 152513, 4544, 4800,
    312985, 252905, 280167, 392200, 262781, 305344, 410903, 387603, 171766, 32271, 312364, 7092,
    255177, 323826, 183320, 183572, 154681, 41821, 22309]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [49210, 26616, 26634, 93956, 34389, 38836, 139835, 107788, 108712, 94523, 28314, 279887, 259370,
    199687, 63180, 34687, 129714, 27117, 34598, 111827, 377310, 53529, 310434, 884, 359957,
    223578, 53410, 390, 139334, 643, 12300, 39487, 111347, 69943, 428, 293643, 61675, 61779,
    70750, 108830, 70247, 152166, 243936, 205819, 242859, 1285, 28210, 35990, 112542, 95145,
    206226, 101606, 104761, 1342, 70651, 346538, 378302, 189194, 148999, 31068, 101891, 164234,
    125871, 262376, 74464, 152513, 312985, 206700, 270613, 280167, 227867, 61987, 17535, 85453,
    110359, 44357, 191803, 255177, 154425, 202795, 231591, 22309, 371806, 410919, 384354, 188104,
    157426, 379396]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9941]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9941]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [93903, 69603, 63949, 100634, 108712, 38774, 26641, 119, 100829, 78833, 26952, 10082, 199193,
    37668, 103105, 10054, 43588, 303693, 45210, 10384, 107788, 69911, 34762, 161252, 327, 78946,
    112083, 349, 101055, 205594, 37595, 34947, 139334, 38875, 48516, 100712, 103075, 129675,
    129151, 43674, 142079, 37706, 79331, 161275, 408037, 157900, 293860, 402503, 272255, 220322,
    66366, 79348, 402493, 259217, 322424, 187415, 11245, 157961, 95054, 68331, 229038, 37929,
    361612, 45251, 40575, 139909, 357145, 109349, 48839, 11268, 70351, 226499, 79997, 293954,
    11865, 94762, 53934, 64104, 12227, 44813, 222015, 94662, 37781, 49481, 176938, 53842, 45283,
    124587, 61725, 97302, 39122, 254494, 300565, 28546, 124621, 70901, 44109, 369457, 147236,
    35189, 101551, 293911, 46241, 101576, 1157, 105249, 80503, 158081, 11056, 163878, 95565,
    49868, 70701, 1538, 3697, 266591, 11690, 64796, 161506, 1114, 1527, 71090, 293894, 299111,
    150767, 208757, 64665, 68500, 229067, 36006, 28389, 260948, 1131, 63272, 196141, 5302, 217738,
    80623, 150986, 115767, 80410, 36068, 127701, 104582, 80984, 222043, 195381, 294134, 339875,
    80815, 310877, 250238, 282632, 188335, 74302, 82878, 362090, 151098, 103636, 186393, 35655,
    29807, 96548, 30981, 254942, 142303, 287376, 140300, 168440, 371610, 164509, 273351, 16498,
    176089, 96720, 85634, 110132, 239703, 386708, 325292, 43153, 304455, 17950, 165882, 292330,
    102266, 83876, 83906, 137526, 181158, 11053, 284682, 38129, 407614, 148977, 304121, 96180,
    211588, 344213, 180540, 104642, 169867, 177017, 29542, 261534, 196522, 114999, 97502, 272115,
    354738, 189194, 45486, 327263, 223196, 170166, 2725, 66440, 206475, 81343, 3977, 280400,
    404017, 29643, 371378, 82116, 160834, 351866, 151460, 54489, 143082, 239593, 67424, 379857,
    268567, 116022, 48542, 266755, 116401, 255320, 13363, 65359, 136509, 158730, 109801, 14347,
    284761, 160968, 299531, 402382, 72351, 292488, 15100, 83215, 256074, 304430, 262031, 123399,
    279626, 50174, 198696, 128938, 3108, 4182, 97981, 212018, 300494, 149223, 132358, 405270,
    187134, 181150, 117132, 399636, 312640, 17317, 51094, 38479, 51115, 41219, 312765, 96058,
    273556, 85277, 233952, 262201, 317630, 256006, 190547, 56174, 55441, 200635, 363948, 194313,
    267194, 74041, 35793, 325320, 166064, 269896, 34858, 2306, 80939, 116059, 2406, 269968, 46148,
    312632, 239774, 142216, 97406, 71151, 271501, 163970, 96314, 340631, 161541, 72895, 272764,
    39996, 200187, 237075, 308991, 193612, 161891, 375672, 104907, 279304, 325270, 242326, 229471,
    267017, 304252, 299471, 72015, 13218, 242341, 129493, 270106, 253538, 291357, 123663, 212457,
    46443, 228229, 113113, 287893, 242355, 393637, 273381, 143852, 44706, 302366, 151648, 147700,
    362054, 299547, 15227, 97943, 170345, 170858, 117104, 309220, 230052, 309062, 236935, 280165,
    181532, 304927, 117851, 181540, 177464, 304941, 212672, 153503, 132638, 39836, 140546, 127674,
    250586, 338188, 315124, 118175, 132723, 123481, 285457, 55571, 5278, 240523, 315060, 243694,
    196478, 200843, 180346, 101668, 14736, 243968, 201656, 158532, 350417, 217782, 164437, 115038,
    217796, 279316, 241321, 166282, 163601, 2966, 287805, 16435, 312851, 130038, 101996, 124766,
    346277, 181712, 14660, 370693, 270985, 127903, 5118, 16231, 31926, 16291, 3659, 85570, 212800,
    218566, 181877, 195475, 300747, 262511, 406696, 407655, 181957, 113706, 362404, 390760,
    410929, 147966, 362488, 110403, 410954, 375395, 408302, 343487, 410966, 198833, 195505,
    177570]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [144911, 118416, 335754, 253007, 322942, 41451, 410752, 274505, 244924, 394574, 182553, 381779,
    330411, 19957, 410705, 408532, 146008, 410977, 207077, 292966, 336003, 32332, 393874, 221741,
    182625, 255441, 407074, 20273, 375660, 263363, 182673, 207143, 409884, 148327, 207174, 395174,
    358119, 327747, 336053, 408844, 62625, 197947, 355018, 329746, 390444, 325675, 186766, 47360,
    186615, 227154, 355735, 323438, 227170, 364180, 263553, 323503, 292203, 411001, 245217,
    153883, 409556, 355036, 354448, 57860, 352628, 126608, 183022, 309800, 256668, 166500, 7077,
    191803, 309809, 124144, 119686, 219278, 341792, 214581, 360676, 326042, 411008, 178996,
    224870, 47527, 380676, 172999, 395335, 296744, 154773, 89219, 411037, 245673, 371502, 347208,
    22343, 407236, 299679, 173259, 397091, 89506, 395390, 311997, 324058, 258903, 306778, 361936,
    338991, 306789, 155092, 411052, 183924, 89684, 286052, 178555, 329787, 409046, 316787, 194869,
    378183, 215143, 331516, 411060, 324164, 411084, 360823, 227409, 299702, 410333, 89901, 379570,
    173552, 173589, 283878, 167974, 411097, 90096, 90169, 110958, 247767, 108645, 387884, 90204,
    179766, 324351, 243027, 411115, 238237, 114533, 394374, 403512, 120868, 53234, 372326, 245983,
    114647, 247524, 276533, 406226, 387232, 339405, 276570, 411124, 62752, 411143, 184707, 361128,
    91188, 197225, 337696, 184842, 318842, 219586, 411157, 278724, 249314, 258931, 174757, 391407,
    128391, 225753, 100123, 299816, 168187, 278769, 353462, 411179, 134498, 269407, 363506, 42183,
    403780, 235111, 216674, 388775, 278810, 405361, 219805, 308051, 78104, 403845, 287673, 25149,
    368169, 225961, 25157, 52049, 324642, 354596, 410617, 374396, 387026, 265948, 298537, 388012,
    61197, 308618, 377510, 141782, 207901, 52433, 324819, 122642, 343051, 324834, 308667, 100368,
    319234, 141840, 240337, 217231, 122805, 162990, 146955, 162995, 408246, 165961, 277685,
    247037, 411191, 337091, 277720, 379396, 260559, 157502, 208624, 286649, 239443, 141940,
    124343, 122950, 391531, 93782, 411211, 395552]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [267832, 126917, 127258, 87, 78769, 63132, 77, 100674, 220, 34397, 157941, 27009, 63961, 78809,
    49246, 150292, 163755, 94335, 136227, 46037, 69773, 45765, 69935, 45351, 124430, 193348,
    100739, 205433, 298916, 125134, 44610, 42562, 10199, 10378, 52549, 196400, 10118, 69812,
    217470, 79018, 111810, 27075, 128476, 78895, 10441, 34943, 79226, 100875, 94914, 147178,
    150319, 239564, 169491, 198489, 48484, 43860, 129756, 211467, 39307, 335475, 163, 27163,
    180182, 44570, 94491, 35039, 27979, 285702, 64125, 104516, 45838, 129872, 205554, 38800,
    79145, 195825, 52873, 158022, 361412, 106991, 260709, 248192, 104742, 28477, 129953, 44777,
    79538, 1026, 142747, 80123, 70484, 100938, 299145, 48853, 103281, 64759, 12305, 35113, 205825,
    63296, 280391, 310689, 11883, 150555, 39252, 100911, 35875, 158368, 282180, 28669, 103306,
    261209, 223269, 130076, 158704, 73194, 50658, 354430, 40996, 130829, 212111, 35826, 35046,
    242859, 128708, 97320, 95353, 300280, 29289, 35126, 101613, 112313, 11411, 29307, 3748, 81642,
    189952, 81707, 80692, 189989, 139401, 39980, 243991, 14059, 109539, 160915, 243665, 169965,
    136606, 233855, 83062, 117499, 167133, 147684, 96744, 117578, 115057, 180898, 179091, 82578,
    138794, 102109, 83431, 4194, 131200, 319526, 190499, 97029, 132525, 111693, 304961, 108366,
    35406, 1557, 52860, 12252, 300366, 94609, 162037, 27530, 63702, 28565, 351076, 39674, 116629,
    193955, 302497, 109502, 348727, 112974, 261324, 266957, 101728, 45314, 250221, 282735, 193674,
    378055, 39959, 331661, 151073, 44145, 179434, 294215, 38016, 2105, 164090, 194081, 82325,
    143067, 292308, 272645, 136704, 83044, 142265, 301838, 116768, 209582, 143104, 97623, 158664,
    139436, 13376, 125827, 140632, 74366, 411224, 212239, 43147, 190036, 212265, 152307, 196558,
    153203, 107457, 226631, 176121, 338125, 175930, 218297, 282658, 127324, 40861, 73517, 83489,
    292949, 159292, 29111, 178214, 185883, 17439, 147841, 211169, 337397, 209687, 330362, 117220,
    102392, 212829, 132803, 113638, 348805, 389569, 144718, 362373, 149473, 86211, 250955, 259778,
    149517, 341288, 5696, 118494, 407717, 369748, 407068, 411238, 142499, 202461, 87766, 312410,
    283349, 408580, 309729, 312418, 349196, 191780, 108565, 159756, 344950, 154196, 352704,
    406511, 409076, 167989, 328557, 241606, 8425, 155441, 107651, 342118, 337940, 8727, 111061,
    411252, 232181, 156271, 411267, 330618, 225656, 156676, 407341, 91764, 350686, 141519, 280227,
    342739, 277102, 403815, 285337, 411285, 138567, 239210, 48055, 373383, 298577, 217185, 234897,
    125117, 49100, 404011]
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [45153, 93934, 34557, 34650, 10227, 48500, 123055, 104187, 260149, 43561, 94361, 78999, 139972,
    95168, 344021, 100922, 221045, 211451, 260916, 12217, 189308, 11180, 217558, 46054, 359957,
    85593, 54394, 309, 79519, 68493, 254336, 35940, 124926, 302158, 129470, 175804, 206241,
    107330, 101777, 327304, 261277, 341117, 406973, 325230, 16725, 303879, 94995, 45227, 180320,
    108870, 46702, 43936, 95646, 54031, 36089, 243148, 269995, 166240, 109697, 39758, 210989,
    229352, 164219, 130016, 72159, 131621, 286961, 189757, 14418, 82601, 188368, 408443, 171343,
    239974, 118448, 393859, 246259, 225547, 246473, 276848, 403691, 407376, 397681]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [45153, 93934, 69661, 34557, 34650, 64649, 123093, 10227, 123055, 43561, 63180, 94361, 139972,
    260149, 78999, 53547, 12217, 11180, 388269, 221045, 150343, 189308, 217558, 46054, 131621,
    317, 79519, 45227, 254336, 35940, 129470, 359957, 36089, 327304, 151673, 406973, 94995, 68493,
    62097, 180320, 46702, 43936, 95646, 71009, 54031, 175804, 243148, 338077, 101777, 247156,
    109697, 164219, 72159, 170738, 286961, 189757, 317760, 131826, 82601, 188368, 368903, 118448,
    394557, 166867, 120295, 199067, 246473, 276848, 403691, 407376, 121990, 397681, 240702]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9941]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9941]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26616, 111289, 43561, 93934, 45153, 69661, 52551, 220, 63961, 34389, 49246, 37557, 123055,
    64649, 52564, 64032, 69773, 163755, 150292, 125134, 317, 260738, 100670, 78999, 63587, 45351,
    26824, 260259, 34557, 10118, 10378, 123093, 48147, 106991, 10358, 44570, 63180, 107801,
    217644, 69943, 70095, 100875, 34943, 260817, 53551, 95129, 27161, 27291, 285987, 10496,
    104448, 361412, 94491, 104403, 217470, 320572, 310715, 80005, 112036, 111347, 35892, 27850,
    52816, 107051, 53456, 236322, 39252, 254336, 282180, 80520, 52873, 54030, 271383, 64125,
    108780, 70484, 359957, 199665, 35213, 28565, 48853, 26927, 97320, 35126, 208834, 103306,
    205554, 80958, 35826, 44747, 28669, 128723, 28230, 288047, 94609, 12006, 101093, 79645,
    267673, 81642, 228321, 12766, 139401, 82967, 131945, 65146, 244322, 96040, 368903, 233945,
    288129, 175987, 227867, 131400, 137679, 85563, 129534, 1255, 80564, 128708, 206226, 43754,
    162037, 71028, 70750, 130328, 109502, 348725, 272583, 195665, 266957, 250221, 378302, 320078,
    268303, 169634, 107328, 82907, 261171, 2105, 247156, 331641, 50492, 261209, 163395, 151504,
    261385, 373567, 142963, 187769, 12482, 243665, 236631, 74366, 226864, 179091, 151673, 97780,
    118004, 317760, 143311, 102109, 222923, 270172, 97953, 40996, 319526, 29111, 312233, 132525,
    15974, 209687, 267159, 303300, 304636, 248061, 62000, 262231, 85464, 248612, 223083, 28477,
    1268, 62097, 82814, 109661, 193955, 130372, 270866, 409995, 160881, 378055, 128781, 13667,
    300323, 330280, 299394, 29615, 151073, 84373, 294215, 240736, 316676, 107207, 82327, 109539,
    301815, 142958, 292308, 40709, 248923, 272859, 168546, 209582, 50132, 97623, 136606, 268583,
    300637, 286675, 217822, 375270, 286961, 236762, 44895, 29931, 43147, 50658, 340925, 97802,
    304766, 190385, 83370, 299565, 50792, 73517, 113182, 140431, 187823, 325752, 290058, 5004,
    97180, 132737, 237017, 315569, 17706, 98388, 379883, 250813, 282754, 408051, 300753, 379853,
    268809, 335699, 376132, 56686, 237388, 98726, 182538, 394557, 407060, 19949, 263265, 126570,
    230748, 237813, 408076, 408094, 57573, 411299, 146152, 191383, 172098, 240018, 20476, 258705,
    411318, 409893, 352862, 173047, 341884, 397062, 341897, 371212, 89383, 37176, 279451, 187930,
    120295, 285827, 409076, 341939, 347373, 241606, 102730, 328583, 106567, 370942, 176463,
    311919, 107651, 8727, 342392, 330618, 321847, 407376, 121990, 141519, 392511, 174957, 129435,
    257858, 92255, 280047, 397681, 277102, 398442, 93149, 148557, 240702, 356643, 373381, 122823,
    160601, 122838, 384520, 396664, 78574, 205270, 375218, 185641]
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [111275, 298897, 126917, 77, 48814, 128476, 63132, 78809, 94254, 37601, 248192, 42780, 100674,
    139972, 87, 69935, 11180, 260149, 281558, 46037, 136235, 100739, 211467, 53518, 147170,
    147137, 124543, 64457, 157941, 330330, 303833, 239564, 217558, 11622, 38800, 43860, 12217,
    35070, 52812, 95353, 353840, 112195, 129470, 79145, 169491, 242859, 35254, 80123, 175804,
    36089, 81707, 189989, 136704, 139159, 261478, 3641, 131494, 80347, 12305, 158368, 80098,
    12252, 233635, 96125, 70878, 29289, 46702, 101613, 95646, 71009, 200776, 220789, 14763, 45314,
    320476, 376042, 71210, 71222, 223269, 81469, 142265, 169965, 117499, 194116, 14376, 303263,
    4112, 138794, 406973, 97861, 354430, 223005, 4194, 56120, 14624, 330362, 97123, 40462, 346807,
    30549, 304643, 113638, 142499, 283138, 213858, 407116, 274987, 349196, 108565, 159756, 154196,
    59091, 403359, 159912, 306690, 183783, 245740, 110898, 280227, 139009, 135765, 217185, 337110,
    235624, 217396, 48444, 284507, 37449, 163030, 350861, 401955]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [111275, 53389, 26634, 26701, 63132, 68304, 42673, 167, 124489, 285626, 139835, 128476, 180164,
    64457, 107189, 100739, 27781, 281558, 95305, 11230, 129810, 217558, 78877, 353840, 147137,
    124435, 26770, 79145, 53518, 222241, 226451, 46037, 43860, 260149, 46702, 71009, 129470,
    53607, 12215, 158368, 52812, 10941, 11985, 35254, 112195, 101728, 43029, 98372, 48584, 284913,
    46231, 30549, 304643, 249605, 66464, 72782, 69447, 52860, 233635, 95373, 220789, 14793,
    389748, 194033, 206387, 113034, 101843, 14220, 81469, 142253, 237116, 194116, 46910, 149186,
    125871, 83402, 162185, 84656, 83489, 117157, 178214, 212695, 40458, 137637, 84164, 131494,
    97196, 149452, 18306, 408275, 142499, 57550, 283138, 194624, 375525, 58987, 59091, 306690,
    110898, 205019, 66238, 319253, 236021, 284507, 350861]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9941]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9941]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9941]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9941]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,4,-1) (1,0,1) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,4,-3) (1,0,1) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,4,-3) (1,0,1) R03.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,4,-1) (1,0,1) R03.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,4,3) (1,0,1) R03.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,4,1) (1,0,1) R03.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,4,1) (1,0,1) R03.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,4,3) (1,0,1) R03.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.PosY
