/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R00Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R00.NegZ
/-- Packed bitset 0 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask0 : Nat := sunMask% [
  "fe6677ff6233ff6a3ffffffff773fbfeeabbf6fff3f66fb3ff623ffeeb73f7e273f66233f66233f66a3bf6",
  "6677ffeebff66233f67233f66f33fffffff66afff77333f6623bf762bb6e6f3fffe22bfeeaab66722b6662",
  "2bf6722beefafbffffffff622b6feb3b66ea2b66ff3b6662af666a2b67e67feeefbf66622be67a2b66732b",
  "ffffff766aff77737fffffff66622bfef2236f6323f6fb2366722366622bf6622366faf3f6efa7ef62237f",
  "fb3366e22f66f22366622f777f73666677eeeeaf77733fff7227666323fffffff66fff777777f6f2fb6e66",
  "2f6e72237f7333f77f77777f3feefaabf672f3eefafbfeffbbff76237ffb3366f22ff672236f7a23e67af3",
  "667e7feefeaf6f7aa3f6722366732fffffff6f7efff7777766f22bffffffeeefab6f6623f66e23777f336f",
  "662fffffff66fef37f6ff3ffffff6eef3b7ff7f7f666a366762366fe23666677eeeeafffffffe676236677",
  "23ffffff6f6effffffbf6e662b666f2fef6f236f6f23ff6f236f7f236f6f2fff6f23effffbff7fa36f6f23",
  "7fff336feff36f6f23ff6f236fefff6f6f77efefef7f6ff3ef7f376f6f63ffffff6f6fff7f7fbb6f7f2bff",
  "fffffffaab7ff263f6fa2377fb3376f22bf7f23ff6faf376ffa37ff22fffffff7ef223f6f2a376f22bg13/",
  "efeaf76fff3f6f22776fb2fffffff76faff77f3b376f22bf6f2fbg144/6f6a2b6f6b2ff76e6f67722b6762",
  "2bf7622beffafb7f6fbb6ff32f6feb3b6fe2ab77622b67622beffaabe766ffeffeefffffffe7722f77632b",
  "ffffffe76aff77733b67622bffffffff77777f7333f77f3377737377777ff7733b7ffbff7f7ff37f7333ff",
  "fbbbf7f777777333777333777bf3777777ffffbf777f33f77333g12/777bff777b377773fb777b3b6f633f",
  "6f632bf77b3b67732b67632bff63ab67fbfb777fbb6f6b2bffffff67e32bffffff67672b676b2b776f7fef",
  "efaf67632bffffff6f637bffffff7ffbfffffffff7632bf7732bg288/6e63276f63a7fffbff66732f6663a",
  "ff6632777fbf7f66fbf6f6ff76eef777ee3276663276f73276eeb27666777eeefffffffffe67f6f666327f",
  "fffff666bffffffbf666b2f77733f6ef2e76f6263ffffff667263f6726bff6263f6fafb766fe37f7373fee",
  "b7377f37366ea63676263666a637777ffeeefefe66a63e7f667666363ffffff666aff77737366726b66626",
  "bg290/e3abff73bbf66babfff3bbf77bbbff6babf6fffff66faffff3abfeebbbfffffffeebabf6f3fbffff",
  "fff6f7ffffffbff663abfffffffe6faffffffff66g10/eebaffe63abfe622bff622bf76a2bfffffffeeafb",
  "fe622bf6fafbfe6fabff666ffeebbbf6e22bf6e22bf66f2bf6fa6ff666fffeeeaffeeaabf6766ff6f76g14",
  "/7f33bf6622g10/333fff333f7fb33f7f333ffff7bfffbbbfffbf3f7fffffff333g13/7f333f7f333f7fbf",
  "3f7ff77ffffbff7f733f7f333f7fbfffffffff7fbfff7ff33f7f33bf7fb3bg144/6eff2f6fff6ff6ff2f66",
  "ff6fe7ffaff7ff6f66fffff6ffbf6fff2g13/66ff2f66ff2f66ff3fe6ff7feeffaf66ff6feeffaf66ff2ff",
  "fffff6fffff77ff3f66ff2g151/7ff3336ff623f66aa366f22366676bf6622ffffffffeefefff6a236feb3",
  "7ffffff666263666223666a23666677eeeeff667fa3e673236f632fffffff777bff777373676a2b67666g1",
  "45/6e72f3fffffffffeff77f3f3ffffffff73f366fef3f67ff36f72f37ffbf366ffff6772f36672f3e67ef",
  "36676f7fffeff6672f3f672f3f673f3fffffff6fafffffbfbffffff6f72fbfe63236f6f2ff66f2766f6676",
  "e6a2ff6622ff6faf3766fa36f62236eeb3f76e6f7ffffff666223666a2366667fefeeaf676333e6f223666",
  "323ffffff666eff7f733366e22b67622befeaabffeaabffeaabfffbbbefeeabffffffeffafbffefabfffff",
  "fefefffeffaabefeaabefeaafefeaefffeeffefeeafefeaabeffaabefebafffffffefeafffffbbbeffeafe",
  "feaab7f622b7f6223fffffffffaaf7f622fff6233fffaf3ffefa37fe2337feb337fe2337ff2a37f62377f6",
  "aa37ff677ffeeefffefabff7f2bg12/7ffaff7f73737f6f2b7f633b6f622b6f622bffffff66f22b66e23bf",
  "fffff67fffbf66fabefeaab6fef3b6fe22f66f26b6e622b66fa3bf7f77feeefef6f626be6722bg12/666ff",
  "f77737b6e622bfeeaab"]

/-- Packed bitset 1 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask1 : Nat := sunMask% [
  "fe6677ff6233ff6a3ffffffff773fbfeeabbf6fff3f66fb3ff623ffeeb33f6e233f66233f66233f66a33f6",
  "6677ffeebff66233f67233f66f33fffffff66afff77333f6623bf7623b6e6f3fff622bfeeaab66722b6662",
  "2bf6722beefafbffffffff622b6feb3b66e22b66ff3b66622b666a2b67667feeefbf66622be6722b66732b",
  "ffffff666aff77733fffffff66622bfef2236f6323f6fb2366722366622bf6622366faf3f66fa36f62237f",
  "fb3366e22f66f22366622f777f33666677eeeeaf77733fff7223666323ffffff666fff777777f6f2fb6662",
  "2b6e72237f7333f77f77777f3feefaabf672f3eefafbfeffbbff72237ffb3366f223f672236f7223667af3",
  "667677eefeaf6f7223f6722366732fffffff6f7eff77777766722bffffffeeefab6f6623f66e237777336f",
  "662fffffff66fef37f6ff3ffffff6eef337ff7f3f6662366762366fe23666677eeeeafffffffe676236677",
  "23ffffff6f6effffffbf66662b666f2f6f6f236f6f23ff6f236f7f236f6f2fff6f23effffbff7fa36f6f23",
  "7fff336feff36f6f23ff6f236f6fff6f6f77efefef6f6ff3ef7f336f6f23ffffff6f6fff7f7f336f7f2bff",
  "fffffffaab7ff223f6fa2377f33376f22bf6f23ff6faf376ffa37ff22fffffff76f22376f22376f223g13/",
  "efeaf76fff3f6f22376f32fffffff76faff77f33376f22bf6f2fbg144/6f622b6f632ff76e6f67722b6762",
  "2bf7622beffafb7f6fbb6ff32f6feb3b67e22b67622b67622beffaab6766ffeffeafffffffe7722f67632b",
  "ffffff676aff77733b67622bffffffff77777f7333f77b3377733377777ff7733377fbff777fb37f7333ff",
  "fbbbf7f777777333777333777bf3777777ffffbf777f33f77333g12/777bff7773337773fb77733b6f633b",
  "6f632bf77b3b67732b67632bf7632b67fbfb777fbb6f632bffffff67e32bffffff67632b676b2b676f7fef",
  "efaf67632bffffff6f633bffffff6f7bfffffffff7632bf7732bg288/6e63276f6327fffbff66732f66632",
  "ff6632777fbf7766fbf6f6ff76eef3766e3276663276f7327666b27666777eeefbfffffffe67767666327f",
  "fffff666bffffffbf66632f77733f6ef2636f6263ffffff667263f6726bff6263f6faf3766fe37f73736ee",
  "b7377f373666263666263666a637777f7eeefef666263e77667666363ffffff666aff77737366726b66626",
  "bg290/63abff73bbf66babfff3bbf773bbff63abf6fffff66fabfff3abfeebbbfffffffeebabf673fbffff",
  "fff6f7ffffffbff663abfffffff66faffffffff66g10/eebaff663abfe622bff622bf66a2bfffffffeeafb",
  "f6622bf6fafbf66fabff666ffeeb3bf6e22bf6622bf66f2bf6fa2bf666fffeeeaffeeaabf6766ff6f76g14",
  "/7733bf6622g10/333fff333f7fb33f7f333ffff3bfffbbbf7fbf3f7ffbffff333g13/7f333f7f333f7fbf",
  "3f7f777ffffbff7f333f7f333f7f3fffffffff7fbfff7ff33f7f33bf7f33bg144/6eff2f6fff2ff6ff2f66",
  "ff2f66ff2ff6ff2f66fffff6ffbf6fff2g13/66ff2f66ff2f66ff3f66ff7feeffaf66ff2feeffaf66ff2ff",
  "fffff6fffff77ff3f66ff2g151/7f73336ff223f66a2366722366632bf6622ffffffffeefefff62236feb3",
  "3ffffff666223666223666a23666677eeeeff667f23e673236f632fffffff777bff77733367622b67666g1",
  "45/6e72f3fffffffffeff77f3f3fffffff773f366faf3767ff36f72f37ffbf366ffff6672f36672f3667af",
  "36676f7fffeff6672f3f672f3f673f3fffffff6fafffffbfbffffff6f72fbfe63236f6f2ff66f2366f6676",
  "6622bf6622ff6faf3766fa36f62236eeb3f66e6f7ffffff666223666a2366667fefeeaf676333e67223666",
  "323ffffff666eff77733366622b67622befeaabefeaabffeaabfffbbbefeaabffffffeffafbffefabfffff",
  "fefefbbeffaabefeaabefeaafefeaabffeeffefeeafefeaabeffaabefebafffffffefeafffffbbbeffaabe",
  "feaab7f62237f6223fffffffffaaf7f622bff6233fffaf37f6fa37f62337feb337fe2337ff2237f62337f6",
  "a237ff677ffeeafffefabff7f23g12/7ffaff7f73337f6f2b7f633b6f622b6f622bffffff66f22b66623bf",
  "fffff66fffbf66fabefeaab6eeb3b6fe22f66f22b66622b66fa3b77777feeefef6f622be6722bg12/666ff",
  "f77733b66622bfeeaab"]

/-- Packed bitset 2 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask2 : Nat := sunMask% [
  "g144/7ffffffff3fbfffbbbeefafb77f7fff6723bg14/773b7ffb3b6ffb2f7g20/6ffeefffffeg28/77g11",
  "/7ff7fffff33g19/efffbff7f33f7fff7ffffffff7f33ffff37f7ff3ff7fff7g22/bg11/77ffffbg27/6fb",
  "fffff33ff77f7ff7f77ffffffeffefbffffffeffffbffffffff7ff7fffb73eff36g19/effeffffffbfefff",
  "effff233ffffbg15/7ff7ffffeg11/bbff66fff66e3ffffffbfff6g11/eg18/3ffff7g22/66fffefebg10/",
  "6fbg31/6ff3fffffb7efeffbffefffeffffbffffffff7ff3effffbg10/bb7fffb77ffff37f7g15/7f7g20/",
  "7g18/7f7ffbffffeg10/bbb7ffff3fffaa3fffffbfffffff7f6g14/7ff62fffffff7ef333g25/efefffeff",
  "fffff67ffffbg19/376f76ff6g151/bbbeffbffffffefeffbfbfffffffffbbbeffffbg63/bbfffffbg23/e",
  "g12/77ffff3ff7f33fffffb7ff7ffff7f3bg15/333g12/7f77f7g15/7f7g16/3g25/7ff7ffff7b3g10/bfb",
  "fffb3bfffffff7ffffffffbff7g25/b2bg28/ag38/7f7fffffbbg289/7ffbb76ffffffffbffeefbff66f7g",
  "20/7ffff7ffff7f7ff327f7f7f7g12/eg21/7g26/effeg10/bg21/7f7fbff7373f7g12/7b73ffff7ff7f37",
  "3g20/7g18/777g19/77ffff7777ffffbg294/bbg17/bfffffbffffbbg17/bg40/bg45/efafffffffffefff",
  "ff7e6ffffffffefefffffffffefeg47/6fffefeg39/eef6g301/6fffffffffbfefffffeg11/6eg10/7fff3",
  "g37/efffffeeffefefffbg25/76ff6g157/eff6f3f7efffeefafff7f7fbg21/eeffffbb7g24/eff6f7fefe",
  "g12/b3g19/7fff3fffffff7e6eg148/bf3g15/bfbg12/6ffef7ffffffff7fff7ffff36fffff7f77f7g12/7",
  "ff6f7fffeg11/2f3g23/bg17/37f6g10/eg11/7ff3ffffff3ffffff7f772fffff3f76g24/67ffffffag10/",
  "73g19/7ffff3feefef77777fffffffffeg51/efffeg25/efffffefffeg37/efffef7fff3g19/7fffffff7f",
  "33fffff3ffffff7fff3fffff73ffff73g28/efffffeg25/7ffff3ff6f6f7fefffffffbbff63fbg57/7g24/",
  "efffffeffff33bg20/7ffbff676fffebbf"]

/-- Packed bitset 3 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask3 : Nat := sunMask% [
  "g144/7g14/bbg14/676g23/bbf6ffbag22/effeeg34/77g11/7g36/7g107/6g60/bffeff3eg29/bfefffef",
  "fff6bfffffbg15/7g19/bg10/eg23/eg18/bffff7g30/bg10/7g36/bfffffbg27/7g53/7g41/7g19/bg10/",
  "bbg46/bbg46/bg180/bfeg11/eg87/bfffffbg239/ag29/ag46/bbg289/7fffbfeffffffffbffeg41/7fff",
  "bg19/eg91/7g53/7g40/77ffff77g301/bg89/bg45/efafffffffffeffffffeeg20/efeg47/6fffefeg632",
  "/effffff7efffeefeg29/efffffbbg25/eff7fffefeg12/bg20/7g12/eeg182/7g23/6g26/6fffffeg11/7",
  "g69/7g19/7ffffffbf77g24/7fffffffbg10/7bg31/77f7g10/eg51/efffeg25/efffffefffeg37/efffeg",
  "127/7g11/7g13/eg91/efffffbg21/7fffff7ffffffbbf"]

/-- Packed bitset 4 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask4 : Nat := sunMask% [
  "g144/7g23/77f7ffff777g15/7fffffffffefffef7g23/eeg34/77g11/7ff7g33/7f7g15/7f7g14/7g38/7",
  "g33/6ffffffff7ff77ffff7f7g33/7g54/777g23/7g21/6fff6g13/6g11/eg53/eg82/7fffeg29/7g40/7g",
  "18/7f7g31/eg35/eg44/eg41/eg154/eg29/eg113/7g20/7g38/7f77g62/7ff7g45/7g97/7g296/7ffff77",
  "g17/7ff7g20/7g20/7f7g34/7g62/7ffffff7ffff7g12/7g56/7g19/7ffffff7g455/7g10/eg11/eg53/eg",
  "346/6g17/eg11/eeg52/eg11/eg29/7fff7g157/eff6fff7eg10/7f7g23/eeg38/efeg13/7g19/7fff7fff",
  "fffffeeeg181/6ffff7ffffffff7fffffffffefffff7f7ff7g35/7g41/7ffeg22/7fffffffff7ffffffff7",
  "feg41/eg10/7g33/7f7g10/eg51/eg29/efffffeg41/eg29/7fffffff7ff7fffff7ffffff7g77/7ffff7g2",
  "0/eg97/7g21/7fffff7f7fffffff"]

/-- Packed bitset 5 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask5 : Nat := sunMask% [
  "g144/7g14/bbfeefaff77f7fff7733g19/7ffb3feffbag25/eefffffeg28/77g11/7ff7ffffff7g26/7f77",
  "f7fff7g11/7ffff37g34/bg11/77ffffbg27/6ffffffff7ffffffff7f77g35/7fffb77fffbg30/bg10/337",
  "ffffbg15/7ff7g20/6ffff77g12/6g11/eg65/6g70/7ff7g18/7fffb7g47/7g18/7g23/7ffffffffbg15/7",
  "g16/7ff7g11/bbg40/77ffffbg19/7fffffff7g154/efffffffffefeffbg11/bbfeg68/bbfffffbg36/77f",
  "ffffffffbg15/7f3g16/bg54/3g25/7ff7ffffff3g16/bbg17/bff7g26/ag29/ag38/7f7fffffbbg289/7f",
  "fff76ffffffffbfffffbff77f7g20/7ffff7ffff7g47/7g62/7ffffff737g18/7fffffffffbg41/777g19/",
  "7fffff7777ffffbg324/bg59/bg47/ag15/7f6ffffffffeg11/eg53/eg44/7g301/6fffffffffbfefffffe",
  "g12/eg52/efffffefffffefffbg25/77ff7g157/efffffffefffeefafff7f7g23/efffffbb7g31/efeg12/",
  "b7g19/7fff7ffffffffe6eg150/7g15/bg14/6ffef7g17/7eg32/eg11/2f7g41/7ff6g10/eg11/7ff3ffff",
  "ff7fffffffff7ffffff3g35/ag10/73g32/7f7g10/eg51/eg29/efffffefffeg37/efffeg25/7fffffffff",
  "37fffff7ffffff7fffffffff77g66/7ffff7ffff7f7g13/eg85/efffffeffff3g22/7fffff77fffffbbf"]

/-- Packed bitset 6 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask6 : Nat := sunMask% [
  "g152/effffeeabfeffefffffffff672affeg16/6feb3f6fea2g13/6e6efffffeffeeg14/6g14/efaff77ff",
  "7fffffff777f3fffffffffeg23/7f3ffffff7g11/77ffb377ff23g19/7e66ffffffbg10/237fff33ffffff",
  "ffe6fff7f7f77ffffff7e667g15/7f77g15/3fffffeg13/7fffb77eff2eg13/ef7bffffffffeffeafeffee",
  "ffff227ffff3g15/7f77efffeg15/eefff77g24/eg18/3ffff7g21/e66ffffffbg10/6fff7f73fffffffff",
  "6effffffbffefffff6ff3g15/7f3g15/7g21/7fff777ffff7g18/7f7g19/377g17/7f7fbfff7g18/bfffff",
  "bbg14/7f73g16/3ffffffff7ff337g28/bg10/77777fb3fffffff7ffbfff7ffb7fffffff7f7g152/effbff",
  "ffffffeffeg11/abffffeg38/effafffffeffeg14/abffffbbfffffffeffag177/7g19/baf77g13/bfffff",
  "fff6fffag16/bff7fffffffffag13/7ff3g27/7f3bg295/effffffffbffeg12/7f3bf77fff7g11/7ffffff",
  "7ef3b7g13/effffeefff7g12/efffef77f7fffffffffefbffffffffeeffef77f3bg33/efeg18/7ffefff77",
  "ff7g19/7f7fffeeffefeeffefefff67f7ff7fffffffee6fff777f77667fef666f7g321/efaffeg18/eg37/",
  "bg17/bg20/eefeffeefag14/76e6g20/efeg11/effffeg22/6fefffff6fffefeg15/7ff7g21/6feg589/ef",
  "fefffeeeffeffeg29/effefebbg19/e6faffeeeffffffeg12/bffff7bg10/bfff7ffffefefefffeeg182/7",
  "ffef7g12/7ffff76g17/effffffff7f7fffeg11/2f7g15/eg14/6ff2ffffffffefeffff67ffffffeffffff",
  "fff7ff3ffffef7fffffffff2f77fef3f76e6g15/eeaff6e66fffffeag25/eefeg14/77777fffffffffeaff",
  "fffbbg22/eg14/efefffeffaag16/bffffefffeffeffefffeg10/bbg10/bffffffffefffefeffaag35/3ff",
  "ffff7g11/77fff377fff77g12/7g47/7fff77ffffff7fff3fffffffffebg69/7fbfffff7g12/effff3g22/",
  "7f7fff77fffffbbf"]

/-- Packed bitset 7 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask7 : Nat := sunMask% [
  "g159/bbfeg12/677g23/bbf6fefeg25/eeg34/77g11/7ffbg33/7g53/7g52/e7g60/bffeff3eg28/eafeff",
  "eeffff6bfffffbg15/7g54/eg18/bffff7g22/6fffffffbg10/6g36/bg160/bbg46/bbg29/bg16/bg11/bf",
  "fffffbg163/effbffffffffeffeg17/eg65/ebfffffbfffffffeffag215/bg12/ag29/ag46/bbg295/efff",
  "fffffbffeg41/7fffbg19/eg38/bg17/bbg61/7g23/7f7g35/7fff777fff777fff777g328/eg56/bg44/ee",
  "fag17/eg20/efeg47/6fffefeg40/6g591/effeffffefffeffeg29/effffffbg25/effffffffeg12/bffff",
  "fbg14/7g12/eeg182/7g23/6g26/7fffffeg11/6g17/eg14/effag15/7g17/7g19/3ffffffbf77g22/7ff7",
  "ffffffbg43/77f7g10/ebfffffbbg43/effbag25/efffffefffeg11/bg10/bg14/effbeg61/7g65/7g11/7",
  "g13/ebg77/7g12/effff7g22/7ffffff7fffffbbf"]

/-- Packed bitset 8 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask8 : Nat := sunMask% [
  "g152/effffffbbfeg12/6f7effeg16/effbbf7fef6g25/eeg14/7g14/efbfff7ff7g47/7ffffff7g11/7ff",
  "fbffffff7g20/eg19/67ffff37ffffffffeffffffff77g28/77g15/7fffffeg17/bfffff3g17/bg11/eaff",
  "ffeeffff637ffff3g17/77g51/eg18/bffff7g30/bg10/6fffff7g185/bg23/77g28/337g28/bg10/777ff",
  "fb3g10/bfffffff7g162/effbffffffffeffeg17/eg41/bffffffffeg14/ebffffbbfffffffeffbg177/7g",
  "20/ef77g13/bffffffff7fffeg16/bg12/eg13/7ff7g326/effffffffbffeg65/eeg16/eg18/efbg54/eg1",
  "8/7g30/7fffffefffefffffffefff7ff7ff7fffffffeeefffffff7fe6g335/eg18/eg76/eeg22/7ffeg20/",
  "efeg16/eg22/7g11/eg20/7g21/eg591/effeffffeeg35/eg27/7fbffeefffffffeg12/bfffffbg14/7g19",
  "6/7ffff7g18/7g28/7fffeg202/ebfffffbbg37/efeffffffbag25/eg21/bg10/bg61/7g22/77g64/77g20",
  "/eg91/eg34/7ffffffff"]

/-- Packed bitset 9 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask9 : Nat := sunMask% [
  "g157/efabfeffefffffffff7f3bg19/7ffb3fefebag25/eeg34/77g11/7ff7g35/7ffffff7g11/7ffff37g",
  "34/bg11/37ffffbfffffffffeg16/eeg19/77g35/7fffb77fffbg29/ebg10/237ffffbg18/7g20/effff7g",
  "25/eg18/3g35/bg10/6g27/efffff7ffbg108/7g18/7g33/bg14/7g32/bg41/77g12/7g10/7fffffff7g15",
  "4/eg11/effeg11/bbffffeg50/eg14/abfffffbfffffffeg201/bff7g26/ag29/ag46/bbg295/effffffff",
  "bg15/7f3bg18/7g79/effeg60/7g52/77g18/77fff777fffff7g326/bffeg56/bg44/eefag16/e6g22/eg5",
  "1/efeg40/efeg589/efffffffefffeffeg29/effffffbg34/eg12/bg20/7g12/eeg182/7ffef7g12/7ffff",
  "7eg32/eg11/2f7g30/effaffffffffefeg12/efffffffff7ff3ffffef7fffffffff2f7ffff3g34/eag25/e",
  "eg16/77f77g16/bbg43/effbag25/efffffefffeg11/bg25/effbag35/3ffffff7g16/77g66/7ffff7ffff",
  "ff7g13/eg91/effff3g29/7fffffbbf"]

/-- Packed bitset 10 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask10 : Nat := sunMask% [
  "g152/effffffbbfeffefffffffff6f2bffeg19/bbf6fea2g25/eeg14/6g14/effff77ff7g47/7ffffff7g1",
  "1/7fffbg47/afffffbfffffffffeg38/77g15/bfffffeg17/bfffff2g29/ebg10/237ffffbg17/77g25/7g",
  "25/eg18/bffff7g30/bg10/6ffffffbfffffffffeg10/eg185/7ff3g25/7fff37g28/bg11/77ffffbfffff",
  "ff7ffffff7fff7g162/effbffffffffeg14/abg55/eg14/abfffffbfffffffeg201/bff7g26/ag29/ag343",
  "/effffffffbffeg12/7f3bf77g68/eg25/eeffeg39/eg20/7g40/efefffffffff6g13/eeefff7fff7fe6ff",
  "eg327/effffeg119/7efeg22/eg51/efeg40/efeg589/effeffffeeg35/eg41/eg12/bg20/7ffffffefeg1",
  "90/ef7g18/eg32/eg203/afffffbbg22/eg20/effeag25/effeffefffeg11/bg19/efffeg41/3g18/7ffff",
  "bfffff77g60/7fff77g20/ebg90/eg29/7ffff7ffffffff"]

/-- Packed bitset 11 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask11 : Nat := sunMask% [
  "g27/bg35/bg41/bg23/bfffffbfffffbff6effffffff3ffefaabeefebf66f6fff7f33bg15/aff7fff3beff",
  "baf77fffbg18/eeffff66f66g10/bbg13/77fbffffffff66f66ffffffbg23/bffff7bfffffff7efffffff2",
  "bffff3bfffffff7fffbg22/bg11/7g33/efff7ffff37fff3fffff77fffffffffbfbfffffffffbfbfffffff",
  "ff77f7ffbf3g34/bf7ffffffff3f3ffffbg18/77ff37bfffffffefffbffeffff6g13/6g11/efbffeff3g11",
  "/bfffffff7fffbg21/eg11/6fbg36/efffff7fefffffeff3efffbfefffffffffb3effffbfffff3ffffbb7f",
  "ffb7ffffff7ffffbg22/ef7g10/7g18/7ffffb7fffabg11/b7fff7ff6fbe3ffffbffffffff7fffffefbf37",
  "7fffb7fff2ffffffffeffbbfffbfbg19/efffff6fff7fff33g22/bf376f32bf6fffbg154/bfffefefeffeg",
  "10/ebbfeffag17/bbfefefaffffbg20/effeefffffffeffabg27/efag12/7g10/33g21/bffffffff7ff33b",
  "g12/7ff3fbg24/7ffff7ffff3g28/3ffffff3bg15/bbbg16/bg12/bg15/bbbg28/bg38/7f7fbfffbbbg288",
  "/6efff76feffffffbfffeffffe7f3ffffe33f7ffbf7ffffff6g13/ebef77f3g36/7g25/7eeb2fffffffeeg",
  "19/efff6f2fbfff3fbfffeff76efff7ff7fffffff3fffbfb77fbfbg18/efffefffffffeff6f7fffbg14/77",
  "fbf3f6f2fbfeeafbg293/bffffbffffbfbfffffffffbfbfffbbbfeg56/bg57/ef7fffff6bfffffffeg11/e",
  "g21/bfeefeg26/eg39/bfeef6g22/b33g11/bfffbfffffff3fffffffff3fbg15/3fbg22/bffff777fff7f3",
  "fffbg19/3fff33bfffb7bg145/effff6fff7ff7ff2fefffffefffffffff7f6efffff6ffff6fff7g13/77g2",
  "2/efffaf67ff6g11/bg13/77ffff77ff2g156/36fffbff7eaf3eefebf77f7fbg14/effffffaaffffbb7fff",
  "fff7ffffbg19/efeffffffe7eff7b3g18/77fbf377eafb6fe6eg181/6ffef7g12/7ffff3efffff77fffbg2",
  "1/eg11/6f3g23/bg13/eeff3ffeg10/efefffefbfff7f33ffffaf3fffff7fff62bfffb3g34/eaffff777ff",
  "f233fffbbg20/eeaefffe2afffeg11/efeg19/eg23/eg29/efffffefffeg43/7fffff7fff3g11/bffffbff",
  "fff333fffbf3fffff37ffb3fffff33fffbfb7ffffbg54/7ffff7ffff3f7ff3fbffefffffef7ffffffffeff",
  "fff6g17/7eg19/eff7f7g24/effff76ffff77g20/7fffffee76fffefef"]

/-- Packed bitset 12 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask12 : Nat := sunMask% [
  "g144/6eg22/77f7fff7f77g19/7fffffefffeg25/eeffffeg42/7ff7g35/7ffffffff7ffffffff6g14/7g3",
  "8/7g33/efff7ffff77fffffffff7g37/7ffff7g45/7f7g24/7fff7ffffffffeg11/7g13/6g11/eg53/eg11",
  "/6g38/eg13/eff7g18/eg17/7ffff7ffffff7g40/7g52/eg20/eg14/effffffffeg35/eg41/eg180/efffe",
  "g65/eg46/7g42/7g17/7ff7g506/7ffff7g21/7fffff77g13/7g20/7g36/7g62/7f7fffff7fffffffff7g1",
  "5/7fffffff7g37/7f7g476/eg16/eg65/eg346/6g17/eg11/6efffff6ffff7fff7g13/7g23/efffefeg35/",
  "7fff7g157/efffffffeg36/eeg38/efeg46/eeeg181/6ffff7g17/7eg46/7g38/efffffeg32/7fffff7fff",
  "feg41/eg10/7g35/7g18/eg73/efffffeg53/7g26/7f7fffff7fffff77g103/eg34/7g23/7g38/7g29/7ff",
  "fefff"]

/-- Packed bitset 13 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask13 : Nat := sunMask% [
  "g154/3ffefabbeefeff77f7fff7f73bg15/aff7fffbbeffbag25/eeffffeeg28/77g11/7ff7g30/bffff7b",
  "g16/2bffffbbg34/bg11/7g33/efffffffff7fffffffff77g11/bg11/bg12/7ffbf3g34/bg10/3f3ffffbg",
  "18/7g20/effff7g13/6g11/eg53/eg11/6g46/efffffeff3eg16/3effffbg10/bb7fffb7g47/7g18/7ffff",
  "bffffeg305/bfffffefeffeg12/bfeffeg24/ag25/efffeg10/abg29/eg23/33g30/7ffb3bg52/3g28/7ff",
  "ffff3g16/bbbg16/bg28/bbbg28/bg38/7f7fffffbbg295/6ffffffffbfffffffff7f7fffff7bg13/7g57/",
  "7g26/effeg32/7fffbfffffbg27/bg41/7f7g19/7fffff7f7fffffbg300/bg18/bffffbbg58/bg66/bffff",
  "fffeg33/bg31/eg42/eg303/6fff7fffffbfefffffeg23/7fff7g37/efffffefffeg26/7ffff77ff6g157/",
  "efffbfffefffeefefff7f7fbg21/eeffffbb7g31/efeg12/b3g19/7fff3ffffffffeeeg181/6ffef7g12/7",
  "ffff3eg32/eg11/6f3g23/bg20/eg10/eg11/7ff7ffffff3fffffffff72bfffbbg35/ag10/33g26/eefeff",
  "ff7g38/eg23/eg29/efffffefffeg76/733fffff3ffffff7fff3fffffb3fffffbg60/7ffff7ffff7f7ff7g",
  "10/ef7g83/efffffeffff7g21/7g12/efff"]

/-- Packed bitset 14 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask14 : Nat := sunMask% [
  "g144/eeg11/effefeeffff66fefff7f7g17/eff7fffffeg29/eeffff67ff7g38/efe6g44/7efffffff6g53",
  "/7g33/effffffff77fff7g41/7f7ffff7g45/7f7g24/7fff7ffffffffeffffffeffffeg13/eg11/eg53/eg",
  "11/6g38/efffffffefffffefffeg17/eg22/7g34/eg12/7g88/eg267/efffeg53/efffefffffffeg46/7g4",
  "2/7g17/7ff7g26/7ffff7g479/7g27/7g14/7g17/7ff7g36/7g62/7g17/7g15/7g45/7f7g361/eg114/eg1",
  "6/eg35/eg29/eg68/7g82/77ffff7g36/7g151/7fff7ff7g10/eg11/6ffffff7ffff6fff7g13/7g23/efff",
  "ef67ff6g31/7fff7g157/efffffffefffeeg24/effffffeeg38/efeffffffefeg226/7g17/7g86/efffffe",
  "g10/eg19/ef7fffff7fffeeg40/eeffff7f7fff6g34/e6eg17/eg19/eg53/efffffefffeg49/7g26/7g14/",
  "7g17/7g71/7ff7g10/ef7g14/6g43/7g24/effff76fffff7g29/7fffefef"]

/-- Packed bitset 15 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask15 : Nat := sunMask% [
  "g105/bg29/bg21/efeffeeffff66f6fff7f77g16/eff7fffffeg29/eeffff66ff6g37/66f66g30/bffff7g",
  "17/2bffffbbg46/7g33/efffffffff7fff3ffffff7g11/bg22/7f7ffbf3g34/bg10/3f3ffffbg19/7ffb7b",
  "g14/effff7g13/6g11/eg53/eg11/6g46/efffffffffefffbfefffffffffbfeg22/7g47/7g28/ag13/7fff",
  "fffffbffffffbg16/bf3g10/ag11/bbg35/7fff3g25/bfffbbbfffffbg154/bg21/efbfeffag20/efefbg2",
  "5/efffefffffffeffabg27/efag24/3g30/7ff7fbg42/7ffff7ffffbg28/bg23/bfbg16/bg29/bbg28/bg4",
  "7/bbg296/effffffbfffffffff7f3ffffefbg13/6g13/eg43/7g25/7eeb2g32/6fffbfffffbg15/7ffffff",
  "f3fffffbg24/efffefffffffeff6f7fffbg19/bf6fafbg304/bffffbg18/bbfeg56/bg74/eg65/eg41/eeg",
  "303/7fff7ff7ffffeg15/7f6g11/6fff7g37/efffaf67ff6g31/77g481/ef7g17/7g33/eg11/6f3g55/eff",
  "fffffbg11/af3fffffffff62ffffbbg34/eaffff777fffffffffbbg20/efbeffff6ag17/eg19/eg23/eg29",
  "/efffffefffeg49/7fffbg11/bffffbfffff7b3fffbffffffff7ffbbfffffbbfffffbg70/bf7ff7fbfffff",
  "fffef7g83/effff76ffff7g34/efef"]

/-- Packed bitset 16 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask16 : Nat := sunMask% [
  "g10/7ffffeg13/bfffefbfffff7fffffffffe7fffff73fffefbg10/73g15/effffff77fffef3g23/3fffe7",
  "bfffefbffffffffef3ffefabb66f22b66e66ff7f3bbeefefbfffffffffaff7ffb3befeaabfffffffffbbg1",
  "3/eeefbf66ff6g19/76ffff77g10/77f33bffffff6fff3ff6fb23ffffff66e26bf6ef33f6fef7g10/33fff",
  "b33g13/7f33g13/eeeeef7ff7fffff237efebaffffffff6eg10/6f2fb6ee6afffffff7fffffffff777fff3",
  "g10/3f3fffefbg10/777ffb73fffabfffffff7ffb3g16/ebg10/233fffbbfffffff7g10/77ff27bg14/ef7",
  "ff7ff3ff7ffbfffe67ffffffff6feg18/3g14/7f73g15/eeaffffffff6f6fffeffag20/eee3ff7ffbg439/",
  "efffbfffffefeffaabfffffffffabbeffefbffffffefffefffffffefffabfffffffffbbbg12/effeefffff",
  "ffeffaafffffafffffffeg10/beffaabg19/7ff7777f777fffffff7ff7f7g11/7fff7g19/77f777g18/77f",
  "ff7f7ff7g14/7ffff77ffff77ffff77ff7g11/bfffffbbg10/efffffbff7fffbg10/bbg10/abg10/bbg16/",
  "ag38/7fffbf7ffabg294/6fefbffffbff77f32ff7f7fff6e3b777fff7ffffffeffff7fffffffeeg12/337g",
  "25/6ff6feeebeffffffff7g10/eeebaf77f77g26/eff6bfffbfbfffefbg10/77fffff3fffbfbffffff77f3",
  "73g14/efefe7fe67e7f667eefbefffffff66efff77fff3e6f27bfeeafbg301/7fbfffff3g10/ebfff6g13/",
  "3g21/7f3g21/6f7g21/7g17/ee3g12/7ff7ea2bfffffffeeafbfffffff7feg11/66ffffbbbg16/bbg13/ee",
  "ebffffffff6f6fffeffeg21/e22g301/6fff7ffeffbf6eg11/7ff7ff6g10/6fff6g19/77ff3g13/eeffaf6",
  "7ff6fffffffeeffafffffff6ffffff7ffff66ff2g157/efff3fffeeffe6f22bf7f77bf6f23g16/e6g20/7f",
  "33bg15/efffeffeff7ff3befefeffffffff7fffff7fffbefeafbefe66g163/77f3f3g12/eefefbffffffef",
  "ffff7ffbf3eeg11/7f3f3g15/efffffffff6f2f3g13/6fffffffffbffffff6ff2ffffffff6fef7ff6ffff6",
  "6f667eeeaeffeefbff6fef3ffffff6ff6237ffb3ffffeffffffff7ff3f3g12/efeeaff7f777g18/66effff",
  "fffff6eef2f6fe26bg10/bfffeabbfffbbbg12/effeg20/effeabfffffffffbbg13/efeeefefffefffffff",
  "efebafffffffeg11/effeffefeaafffffff7fff3g10/bbg10/333g12/7ffb337ffb33fffbfbfffffffffbb",
  "g29/3bg12/7fffff7ffff7ffffff7ff33bffffff6fef3fffffff77f33f76ef7fffffff6ffffbg16/3bg12/",
  "7fffbbg12/eeefef6ff76fe6fbfbg12/66efff7g12/eebaf"]

/-- Packed bitset 17 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask17 : Nat := sunMask% [
  "g154/3ffefabbeefeff77f7fff7f3bbg15/aff7ffb3beffbabg24/eeffffeeffeg25/77g10/77ff3g30/bf",
  "fff73fffff7g10/33ffff33g46/37ffffbg20/7ffffffefffffffff7fffffffff77g23/bg10/777ffb73ff",
  "fbg30/bg10/333ffffbg18/7g20/effff7g13/6g11/eg65/6g27/eeg447/efffbfffffffeffeg11/bbfeff",
  "eg50/eg14/abfffffbg47/77g18/7g15/7g53/7g25/7fffffffff7g17/bbg16/bg29/abg28/ag47/bg295/",
  "6ffffffffbfffffffff7f7fffefbbf7ffff7g11/7g52/7g26/effeg32/efffbfffbfbfffeg12/77fffffff",
  "ffbg30/efeffeefeff677g12/eeefff77fff7f6f77ffeeag322/effffeg101/eeg13/7fffff6ffffffffeg",
  "65/eg42/ef6g589/efffbfffefffeefefff7f7fbg21/eeg40/eg12/bbg19/7fffbffefffffe6eg186/bg12",
  "/7ffff3g47/3g23/bg18/6feg10/efefffffaffffffbffffef3fffffffff6a3fffb3g34/eag25/eeg11/ee",
  "fef7ff77g37/eg23/efffeg25/efffffefffeg19/eg57/3bg16/3fffff33fffffbg60/7ffff7ffffff7g13",
  "/ef7g80/effefffffeg43/"]

/-- Packed bitset 18 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask18 : Nat := sunMask% [
  "g52/7g99/effffefbfbeffeff77fffff7f3fffeg16/7ffb3befeaebg24/eeffffeeffeg19/76ffff77g10/",
  "77ff7g25/76eafbf7ff3ff6fef7g10/33fffb33g45/abffffbbffffffffeg17/ee6eg17/77g15/3fffffef",
  "bg10/7ffffb73fffbg29/ebg10/233fffbbg18/7fffafbg14/effff7g12/eefffffffff7feg18/3g35/bg1",
  "0/6g27/efebg445/eg11/eg14/abg55/eg14/affffffbfffffffeg15/bbg167/bg16/bff7fffbg10/bbg10",
  "/abg28/ag44/7ffbbg294/effffffffbfffffffff7fffff6f3bf77g68/eg25/eefbaf7ff7g27/efffbg23/",
  "7g40/efefffefffffe7g12/e6ffff7ffff7e6fffbfeeffbg320/ebfffeg13/3g87/ee3g15/7eeeffffffff",
  "eeefffffffff7feg11/eeg38/efeg40/e6eg589/efffffffeeffeffefff7fffffff6bg16/e6g40/eg12/3g",
  "14/7fffff7ffffefeaffffe66g186/bg15/bf7g47/3g23/bfffffffff3g161/bfbg21/eg20/effeag25/ef",
  "feffefffeg11/bg19/efffffeffabg35/3g17/337fff33fffffbg40/bg19/7ffff7ffffff7fff3ffffffff",
  "feg32/bg17/bg31/effffffffeffffbfbg13/6g17/eebaf"]

/-- Packed bitset 19 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask19 : Nat := sunMask% [
  "g154/3ffefbfbeefeef66f6fff7f7fbg15/aff7fffbbefffebg30/66ff6g25/77g10/77f77g14/7fffbfff",
  "fff77f2fbffff7ffffeg12/3bfffbbbg33/eeg11/3g26/7fbffffefffffffff7g10/7g34/7f7ffbf3g34/b",
  "g10/3f3g23/77ffb7bg14/effff7g13/6g11/eg53/efffffffffef6g27/eeeg450/bfffffefffffbg11/bb",
  "effefbg18/efffbbg24/effeefffffffeffabg29/abg23/7g78/7ffff7ffff7g35/7g18/bg16/bffffffbg",
  "22/bbg28/ag47/abg303/bfffffffff7f7ffffefbg13/effff7ffffffffeg40/eff7ffffbg21/eebag32/e",
  "fffbfffffbg17/7fffff3fffffbg28/efffffffeff6f7fffbffffffffeeffff77fff3f6fafbg309/bg138/",
  "7g14/eg65/eg42/ef6g301/7fff7fffffffeg15/7g13/6fff7g37/efffafefffeg19/effffff7ffff77g16",
  "0/efffbfffeeffeefeaff7f7g23/eeg40/effffffefffffbg20/7ffffffeaffefe6eg186/bg15/bf3g45/3",
  "f3g55/efeeffefag11/ef3fffffffff6afffffbg34/eaffff7f7g19/eg19/6eg15/eeg20/effeg20/efffe",
  "g25/effeffefffeg19/eg14/eg14/7fff3g11/bg11/33g12/7fff337fffbbfffffbg40/bg19/7ffff7ffff",
  "ff7ff7fbffffffffef7g14/6g68/effff76ffeg17/eg17/eefef"]

/-- Packed bitset 20 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask20 : Nat := sunMask% [
  "g15/eg42/7g17/7g16/effffff7ffffeg29/e7ffffeg12/7ffeffff66f66f66fefff7g22/7fff7feffeeg3",
  "1/66ff6g19/77ffff77g10/77g10/6fff7ff6fff7ffffff66eefff6ef7ffffeg18/77g16/7g13/eeeeef7f",
  "f7fffffeffeg24/6f6ffeeefffffffff7fffffffff77ffff7g10/7g38/7fff7g28/777g23/77ff77g616/e",
  "ffeg53/effeffffffffeffeg14/eg36/7fff7f7f777fffffff7ffff7g35/77f777g18/77fff7f7ff7g14/7",
  "ffff7fffff77ffff77ff7g95/eg44/7ffeg308/7f7fff7g10/7ffff7g33/7g27/6ffefefeg22/eefef7ff7",
  "g27/eg33/7g34/efeffeeff7f7f7g12/e6ffff7ffff7f6f6fffeeeg311/7g10/eg40/7f7g21/6f7g39/ee7",
  "g728/efff7fffeeffe6f66ff7fffff6fe7g38/7f77g16/efffffffff7ff7g14/7fffff7ffffffeeffefe66",
  "g295/6g11/e6f6f7eefeg11/ef7g21/effffffff7ff7f7g12/effffff7f7f7g30/7fffff7ff7g38/effeg2",
  "0/effeeg25/efeeffefffefffffffeg11/eg57/7g19/7fff77g46/7g13/7fffff7ffff7ffffff7ff77ffff",
  "fffffef7fffffff77f77f76efffffffff6g21/7g13/7g17/eeefef6ff76g19/66ffff7g12/eefef"]

/-- Packed bitset 21 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask21 : Nat := sunMask% [
  "fffffff5b8f0f1b0f0fff4f4ffb9f0f1b0fff1fff4f9bff8f3f2fff9b8f8f1bff2fffffff1bcf0f3b2fff1",
  "fff0f1b0fffffffff1bcf8f1b0f0f3b2f2f1b0fcf5f5f4f1b0f0f1f9f1ffffff66ee66f6e6e66fe666e6ee",
  "6666f6e6f6ff66fffffff6f666eeeefe66ef66ffffff66ee66eeeeeff6ff66e6e6e766fff6f6e66666f666",
  "6ee6fe66f66667f76e66e6f677ff77ffffff00af09f0a8f9effccf84880184800110f005988f89fff3338f",
  "88b920ff23ffffff00f821ffffff88ff89808081119111808419008001f18001108001c0a1310080f164e4",
  "65ffffff1fb9f1ffb1554fc444ffffff0f80001ff004df8f88fff23a8f89b80f80f2ffffff0f9a08afa22f",
  "8fffaf8f9481ffffff8fa4000f80300f8044ffffff0faf642fa2f20fa02ffffffff0a88ff1b1ffffc54ff6",
  "aa2ff1808ff0f00ffffffff2f62ff888bff2a40ffffffff08f0ffffffff0ff0ff0808ff0900ff1f40ff090",
  "0ff0800ff0800ffffffff888fff0a02g151/15bf11fcffccffffffc49f0010df0fffffff989ff8faff2f88",
  "9ff8009f02ffffff029f08a3ff2f00ff01ccdfdd22ffa280dff0029f1000bf0222bf2200fff1009ff102bf",
  "20g150/40a81ff0a5504ffc74868810a0a01098f89cf88f98f6f2728f89f899999bffffff0f8812a2af3f0",
  "0ff10cff091ffffff808410f080104cc45400821400b1340080f015f1f9g150/00ff80f1ff80ffffff84ff",
  "8018ff8032ffa798ff88f2ffa28fffb80fff82ffffff26ffa2faffbf00ff8080ff8988ff88f0ff8000ff80",
  "ffffffb9ff9900ffa0ffffff20ffe0g10/5ffff46f4ff4cfcffc4f4ffc4f5ff44fdfffcffff66fffffff4f",
  "f44g10/c4feff67f4fffffcff4cfcfffcfcff54g10/44f6ff66fffffff4ff4ff4ff66ffffffff8a842f0a1",
  "0fffe666f4cc6cf08f00f2f266f88f8af2f222ff8cb8f09402ffffffffcc44faa22ff8ff08f08081ffffff",
  "f0a4f0fffffff0a200f081f0f0a5a0ff80fff0a870ffffff00b880f0b0804fd4c485d98002908013f384f8",
  "9f88fffffffcdcfcg12/a49c82fabaafccffc5ffffff44d4c48094800f9f8004f08ff8988888bfa88898f8",
  "1fb1b1ffffffc4ecc4f0a08f4fc4cf849b808fa88810f084dccfccf2f2a2g18/44ced4a2a2af01ff81a2f3",
  "a32fb2a690848006f0800f90810080800fa1a08480f010a0e0ffffff0ff840fff0f24ff4648ff8400ff040",
  "1ff1469fffc8fffaebfffff80ff04fffffff0ff844eff66f1fff5f8ff0c18ff8d88ffc400ff0420ff2406f",
  "f4440ff1608ffff88ff860ffffff2faf40ffe0806fe444af8f003f80f03ff004fffffffffaaaaffab8ff80",
  "86ffffff2f8800afa23fafff82af90813ff111bfd511fff0f06fc4452fa222ffa32f2fa0f03fa0f0ffffff",
  "55aa00f0e2404ff644c69a00c88a8858f244faafabfff222cfcefc40820fffffff408a00ffffff73ff3fc0",
  "8a8144d6c4ffffff4482004f8200ffffffc8eba8c8a2f140a221fffffff5fd75f4ecc4fffffff4ccf4ffff",
  "fff4f444fccfccf6f666fcccfcg13/4cd44f6e66ff5ff45f4c4c5fffffff4c44ff4c444f4c444ffeeeef4e",
  "764ffc4f4f4e474ffffff1fb953f1b1515fd55595bd5131915111f1d5999fddffffff99f9f9g12/11f951b",
  "3bb7f11ff519191d1319f539995f515995f91915111915133b3731391f111b171ffffff2fff22ffffafeff",
  "feeafff222fff223fff26bfffaaffff22ffffff6fff22ffffff2fff62bfff3f2fff22afffa32ffff2afff2",
  "22fff62efff222fff266fff6f2ffff22fff22g150/88f9fcf8f8fcffffff8cf8fc88f9fc98f8fcb8g10/88",
  "f8fc8ff8feffffff88fafcfafaffaafffe88f9fd88f8fc98fcfca9f8fceff8fcffffffc8fffc8cfffc88f8",
  "fcffffff40f808fce44c6fe66ec4cd4c0fa00a10f40c989fc8f6f66f8888f800840affffff008888a2b22f",
  "8fff88809089f0908880cf0801802a008409119119f0a1f801a0f8c4e46efffffffff8f0ffffffffc564ff",
  "ccf4ff8f00ffff04ff8f89fff6afffffb9ff8002ffffffff8810ffa22fffff00ff8481ff9010ff8440ff80",
  "00ff8000ffffffffa132ff8ff0ffa0f1g294/9ff888ffb111ffffff8f8d10ffffff1ff0449f8f88fff2ff8",
  "f88g14/3fbb3fbfa62fffff00cfc4cf8f9fa8ffffff0ff0100fa1002f80015ff5750f8ff00ff030ffffff1",
  "fa801f0aff1ffeeefff8f011080f110f005999fd9f2f2339999b990b003ffffff32aaa3b2a23f10ff05928",
  "0c154d44f9085011080011ff001109f0554f121108ff133b333ffffff10a8f0ffffff5fc454f48f00fffff",
  "f10f104f99f99f2f222de88f8g12/108800b2b22ff4ff009081f11090009a8c881188001080fa1080825cf",
  "7641ff0f010a020"]

/-- Packed bitset 22 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask22 : Nat := sunMask% [
  "fffffff1b8f0f1b0f0fff4f4ffb8f0f1b0fff1fff4f9bff8f3f2fff9b8f8f1bff2fffffff1b8f0f3b2fff1",
  "fff0f1b0fffffffff1b4f0f1b0f0f3b2f2f1b0f0f5f5f4f1b0f0f1f1f1ffffff66ee66f6e6666fe666e6ee",
  "6666f66676ff66fffffff6f666eeeefe66ef66ffffff66ee66eeeeeff6ff66e6e6e766fff6e6e66666f666",
  "66e6f666e66666f76666e6f677f777ffffff00af01f0a0f1cffccf84880100800110f005988f89fff3338f",
  "88b900ff03ffffff00f801ffffff88ff89808081119111808401008001f0800100800100a1210080f144e4",
  "65ffffff1fb9f1ffb1114fc444ffffff0f80001ff0049f8f88fff2228f88b80f80f2ffffff0f8800afa22f",
  "8fff8f8f8081ffffff8f84000f80000f8000ffffff0faf202fa2f20fa02ffffffff0a80ff1b1ffffc44ff6",
  "aa2ff0800ff0f00ffffffff2f22ff888bff0800ffffffff08f0ffffffff0ff0ff0808ff0900ff0f40ff080",
  "0ff0800ff0800ffffffff888fff0a02g151/11bf11fcffccffffff849f00009f0fffffff989ff8f2ff2f88",
  "9ff8009f02ffffff009f00a2ff2f00ff00ccdfcd22ff22809ff0009f00009f0022bf2200fff1009ff100bf",
  "20g150/00a81ff0a0104ff45484881000801098f89cf88f98f2f2328f88f899999bffffff0f8810a2af3f0",
  "0ff108ff091ffffff808410f0801044c45400801000a1300080f011f1f1g150/00ff80f0ff80ffffff84ff",
  "8000ff8032ffa698ff88f2ffa28fffb80fff82ffffff22ffa2faffaf00ff8080ff8188ff88f0ff8000ff80",
  "ffffff99ff9900ffa0ffffff00ffa0g10/4ffff44f4ff44fcffc4f4ff44f5ff44fdfffcffff66fffffff4f",
  "f44g10/c4feff66f4fffffcff4cfcfffcfcff44g10/44f6ff66fffffff4ff4ff4ff46ffffffff0a800f0a0",
  "0fffe666f4cc44f08f00f2f226f88f88f2f222ff88b8f08002ffffffffcc44f2a22ff0ff00f08081ffffff",
  "f084f0fffffff08000f080f0f0a120ff80fff0a020ffffff00b880f0b0804fd4c484988000908010f084f8",
  "9f88fffffffcdcfcg12/009880fabaaf44ffc4ffffff44d4c48094800f9f8000f08ff8988888bfa88898f8",
  "1fb1b1ffffff44ecc4f0a08f4fc4cf8488808f888810f084dccfccf2f2a2g18/44ccc4a2a2af00ff80a2f2",
  "a32fb2a280848000f0800f80800080800fa1a00080f000a0a0ffffff0ff840fff0f04ff4448ff8400ff040",
  "1ff0449fffc8fffaeafffff80ff04fffffff0ff840eff66f1fff5f8ff0c18ff8c88ff4400ff0400ff0404f",
  "f4440ff1608ffff80ff060ffffff2faf00ffa0006fc444af8f002f80f03ff004fffffffffaaaaff8b8ff80",
  "02ffffff2f8800afa22f2fff00af80813ff111bf9511fff0f06fc4452fa222ffa32f2f80f02fa0f0ffffff",
  "40aa00f0a2004ff644c48a00c88a8850f204faafaafff222cfcefc40820fffffff408a00ffffff73ff3fc0",
  "828144d644ffffff4082004f8200ffffffc8aba84082f140a221fffffff5fd55f4e444fffffff4ccf4ffff",
  "fff4f444fccfccf6f666fcccfcg13/4cc44f6e66ff4ff44f4c4c5fffffff4c44ff4c444f4c444ffeeeef4e",
  "564ffc4f4f4e464ffffff1fb951f1b1515fd55595995111915111f155999fd9ffffff99f9f9g12/11f951b",
  "3b37f11ff519191d1119f519195f111915f11915111915133b3731191f111b171ffffff2fff22ffffafeff",
  "feeafff222fff223fff26bfffaaffff22ffffff2fff22ffffff2fff22afff2f2fff22afffa32ffff2afff2",
  "22fff222fff222fff226fff6f2ffff22fff22g150/88f8fcf8f8fcffffff8cf8fc88f8fc98f8fc98g10/88",
  "f8fc8ff8feffffff88f8fcfafaffaafffe88f8fd88f8fc88fcfc88f8fc8ff8fcffffff88fffc88fffc88f8",
  "fcffffff00f808f4e44c6fe66ec4cc4c0f800810f00c988f88f6f66e8888b800800affffff008808a2a22f",
  "8fff88808089f09008808f08008008008009119119f0a1f80080f844e46cfffffffff8f0ffffffffc444ff",
  "ccf4ff8f00ffff04ff8f88fff22fffffb8ff8002ffffffff8800ffa22fffff00ff8081ff9000ff8400ff80",
  "00ff8000ffffffffa120ff8ff0ffa0f1g294/8ff888ffb111ffffff8f8800ffffff1ff0049f8f88fff2ff8",
  "f88g14/3fbb3fafa22fffff00cfc4cf8f9f88ffffff0ff0000f80000f80015ff5750f8ff00ff020ffffff1",
  "fa801f0aff1ffeeefff8f011080f110f005999f99f2f2239999b9108003ffffff32aa23b2a22f10ff01908",
  "08154d44f9084011080011ff001108f0110f121108ff133b333ffffff10a8f0ffffff5fc444f48f00fffff",
  "f10f004f99f99f2f2229888b8g12/108800b2a22ff0ff009080f1109000988c881080001080f010800054e",
  "5641ff0f010a020"]

/-- Packed bitset 23 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask23 : Nat := sunMask% [
  "g17/bg11/bg29/bfffffbg23/bg17/bfffffbg23/bg156/affffbfffbfbfffffffffafbg11/7fffffffff3",
  "f3affbfb7ffff3ffffff6ffeffffffffaffffbg15/6fffffffbffffffbffbfffffff7g27/777ffff6fffff",
  "ffffe32fbffeaeg10/baafebbaffe2f3ffffffeffefebfebffffffffaffeabfffffffff622bff33g17/77e",
  "ffafag19/7f7ffffff6fffeeeff7e6fffff62g14/bfffffff7fffffffff6g11/bg19/66ff3f7fffffffff2",
  "e73g169/bg22/bf3ff3g17/bfffffff7fff33g12/b7g27/733ff3bffffff33ff3ff3fff3bg161/effabfff",
  "ffffeffffeaffafafafabffffebg34/efeeefffffafffeeffafbfffffffffebffbfbbbffffffabfbbfbbff",
  "bg170/7fff7ffffffefffebfbffef33ffe7g11/3ffffff7fffe7fffffff7fff7ffffff23fff3ffffeg13/3",
  "ffffbfffffffbg37/66g11/effffefffff7eg22/66g10/eg24/effff76g16/77g10/6g19/efef32ffff6e6",
  "fffeeefeff6ffaf666fffffffff3b2fffffefef62afffffffffefefefffffbfffafafbg13/3g13/afffffb",
  "ffb3fff2g14/efffeffff7ffefffeg10/3af73f7bg31/e6fffffeffffeeg20/eg14/afbbfffffffeefbg14",
  "/effffeg12/affffaffefff32fffeg11/3g18/66eff6ffffff23fffbaafffbaffff6fffffab7g16/bfffff",
  "a6eff2g156/bffffbfff3b3fffff7bffffbfff3g19/bfffffffffbb7g12/bfffffbffffbbffbfb3ffb33g2",
  "8/3g22/bbfffef6efff77ffffbfffaebaffeffeefffffffff3b6ffeffff6f32g20/3fffffbfbbg16/b3g20",
  "/ae3g21/7efeefffffffffefefffffffff6fefffffffffefeffeffeg13/eeffef6fefff7fffffeg13/6fff",
  "7ff7g21/e6feg588/effaaaffe6feffffffefeffeffe2ag16/eg10/eeaaffffffe6fefea6faffaffffaaef",
  "afbg10/3bb3f33bffffffb3f33ff3fffbffeffag15/efeg10/66fffefeg10/6eg21/6e7fffffffffef6g11",
  "/efffeeg10/e66fff77g18/7fffff6g300/bffaaafffb33g11/efffffffffeeeg12/afeg15/7fffffbfeef",
  "ffffff2effeeg13/3fff3bffffff3ffb3fffff772ffff6g35/bfbffff77ff77g10/b3fffffff7ff33fffff",
  "f7ffff7f7g11/bg14/3377g10/33ff3fffff33g18/bffbfafffffffff77g13/3ff72efffffffffbbaffeff",
  "bg12/77effeb7fbg14/bffb6affffff37ff3bg16/7f3ff3faffffff"]

/-- Packed bitset 24 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask24 : Nat := sunMask% [
  "g294/affffffffbg25/7g11/7bffbff7g23/ag20/7g14/bffbfffffff7g28/77g14/ef7fbg17/bfebfffff",
  "3g26/bfffbg10/737ffff3g94/7g41/7fffff7g11/77g197/7g25/7fff37g12/b7g27/7f3ff3fffffffb3f",
  "f3ff3fff7g162/effbffffffffeg71/eg15/bffffbbfffffffabfbbg176/7g20/ef33g22/7fffeg19/33g2",
  "2/7g329/eg11/eg14/7ef73g46/eg21/eg14/bfbg26/eg25/efff33g15/7g30/33ffffabfffffffff7g24/",
  "bg319/eg17/eg23/eg28/3fffffbg42/eg22/7ffeg62/7fffff7g23/7ff7g613/efffffffeg64/7fbffeg2",
  "1/3ff3f33ffffffff3f33ff3ffffffeg447/bffbfffffb37g36/afeg32/7eg17/7fff3fffffff3ffbfffff",
  "f77fffff7g201/bg27/7fbg17/b6g34/7ffffffff"]

/-- Packed bitset 25 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask25 : Nat := sunMask% [
  "g17/bg41/bg29/bg17/bfffffbg180/bffffbfffbfbg23/7g12/affbff7ffff7g18/affffbg23/bffffffb",
  "ffbfffffff7g27/77fffffefffffffffefffbfffeg13/affbfafff7ffffffffeg21/eg11/22fffb3g24/eg",
  "21/7g16/e7ffffff2g22/7g41/76ffff7g11/73g169/bg102/3ff3bffffffb3ff3ffffff3g162/effbg14/",
  "affbg65/bg12/bffffbbfffffffabfbbfbg174/7g10/efffefffffff33ffeg19/7fffeg19/23fffbg18/7g",
  "51/eg83/eg54/efff32g11/effffffffbff6g18/efff76g24/eg17/3g13/bffffffffb3g18/eg27/ef73ff",
  "bg31/eg11/eg21/eg43/effffeg12/afffffffefff33g46/23fffbfbfffffffffefffffag18/bg167/bfff",
  "fffffbffffffffbffffffff7g59/bff3g61/efeeg16/efffffeg44/3g26/3g47/eeg67/7g19/7fff7ff7g2",
  "4/eg588/effbfeffe7feffffffffeg35/efffffffffeg11/effffeg17/bf3f33ffffffff3fb3ffffffbffe",
  "ffeg28/eg17/6g23/eg29/eg11/67ffff7g325/bffbffffff3g23/eg13/ag39/eg13/7fff3fffffffbffbf",
  "fffff7g193/7fff6g59/7fffffff77ff3g17/7g13/"]

/-- Packed bitset 26 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask26 : Nat := sunMask% [
  "g59/bfffffbg47/bg180/affffbfffbfbg23/7g11/3bffbfb7g14/eg29/efffffffbffffffbg39/77g14/e",
  "37fbg15/bbbfebfbffe3g26/bfffbg10/733bffbbg17/77g25/7g25/eg23/7fffffffff7g31/6g476/effb",
  "ffffffffeg14/abg55/eg14/efffffbbbffffffaffbffbg174/7g20/efb7g15/bffffff7fffeg29/eg13/b",
  "g329/efffefffffffeg14/3af77g34/eg33/eg16/bffffffffeg17/eg25/efff3g16/3g19/7fff7g12/bg3",
  "5/bfffffefeg329/eg23/eg100/7ffeg22/eg11/eg53/6g29/eg590/effeebffeeg17/7bg16/eg20/e7g19",
  "/eg12/3bbg11/b7fbfff7fffbffeg450/aebffff73g21/eg14/efeg15/7g17/effeg18/bbffffff7ffbfff",
  "fff77eg63/b3g10/73ffffff7ffff7g28/bg13/bfffffffff33g18/bffbfbg24/7g14/bbbfffffbg12/7g2",
  "3/bfff6bg28/7g13/"]

/-- Packed bitset 27 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask27 : Nat := sunMask% [
  "g29/bg77/bfffffbg23/bg156/bffffbfffbfbg11/bg11/7g12/affbfb7g52/bffffffbffbg35/77g15/e3",
  "ffbfffbeg12/bfebbaffeff7g40/32bff33g22/bfag588/effbbg13/affbfafbfbbfffffbg68/bfbbbffff",
  "ffabfbbfbfffbg170/7g10/efffeffbffffbbg22/7fffe7g42/3g50/76g46/77g35/efffff6g16/7g31/ef",
  "ff37g11/eeffff6ffff77eg17/efff76g12/eg29/7g22/b7g18/efffeg22/baf73ffbg65/eg28/bg14/eff",
  "ffeg12/affffaffefff3bfffeg30/e7fff6g13/bfffffffffefffffag26/effag156/bffffffff3fffffff",
  "fbg71/3g61/eg12/bg28/eg78/bg737/bbfffe7feffffffefeffefff3bg37/effffeg28/3ffff33fffffff",
  "bffb3fffffffffeffeg444/bffbaaffff7bg23/eg12/afeg37/eg13/3fff3bffffffbfff3fffffffaffffe",
  "g35/bffffff7fff77g22/77g11/7g28/33g12/bfff3fffff33g18/bg29/3fff7g15/eg16/7g22/bfff7fff",
  "ffff77ff7g17/7fbg11/"]

/-- Packed bitset 28 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask28 : Nat := sunMask% [
  "fffffffdfffffdfffbffffffffbffbffbffffbg35/9fffbfffffffdfffbg14/bffbf9bffbfbfffbg13/9g1",
  "60/bfbffbfffbfbffffffffbffbbfb7fffffff7g12/affbfb7ffff7ffffffbffff3g32/bff3ffffffbffbf",
  "fefbff7g18/9fb9fbfff57fffdf77ffffffffa3ff9ff52eg12/8fc9baffe7f7ffffff8ffbg17/5a7ffffff",
  "ffbf228fa53fafafffffffffcfefefbffbfag300/bdbfbg15/9ff9g54/3ffff1g18/339f3133ffbfb3ff33",
  "g168/ebfbbffffffbffffffaffbbaffffffbfffbeg35/eg15/bbg11/bafbffbag12/afffbg163/dffff9f5",
  "fffdffffffefffefbfffff3bffeg19/7fffe7g18/31fff3ffffff99ffe9ffffe909g11/bfffbg33/56ffff",
  "fffdfffffdffdff5g26/77g10/dg20/dfffeg17/effff7g11/dg15/9ffeafdf16g11/ecffff6ffbf76eg16",
  "/b8fff76g10/dfcfffffffbfffafbf3f7g11/1g10/a3fbf1f2ffffa1g18/efffeff7g10/9fffff7ffbaf53",
  "ffbg44/dg10/5dfdefffffefffffff6g17/abf9g14/effffeg12/affffabfafff33fff6g30/e7fff6fffff",
  "f33fffbfbffffffbffeffbffaffffff3ffff3ffffffffafffffaffag156/afaff8ffebff7fff7daf8faa3f",
  "ffffbfffecg22/eefffffffffbfag11/efffbfd3ffff9ffd779ffffff6fefeg31/ddfffdffefee5ff77fdf",
  "9ba8ffffffddffecg12/dfcfff7g12/3fbfafffffff3fffff7ffefddfffdffffff55c72f7fafebg10/abff",
  "bbf9g156/dffdffffffff5ff7fffffffd7ff5ff55f5fdg31/5fdfdfffffff7fffff5f5ff7fdfffffd7fd55",
  "g328/8ff9g14/dg11/9ffdg14/9ff9g14/8ffbffffffffbffffffffdff9ff9ffffffffbg44/bbfffe57cff",
  "ffffdfcffcffffff3fff3eg12/cfcdffffe77fffffffebfbfaffffffbffff8g14/dff843e53af3bfbf9bf9",
  "bbfffff9ebaff8g15/dfdffffffffdf75ffcffdffdfffffff3dg16/bdffeg12/dfdg15/7f7ffffffffd775",
  "ff8535g14/aff7ffbffdg300/bffbafffff7g19/dffdeg13/afe9g17/bg17/5eg13/afffbf2fefafbff13f",
  "ffffffafeg15/9fbff9ffbffbffffffff9ffb9f9fffddg34/bffffbg13/bffffdddfffff9fb9g10/bb9bff",
  "ffdfffbbg30/5fdg15/15ff6g13/dfcg40/dbf7fffffff37af2fffffffd7ffbfdfff6g13/"]

/-- Packed bitset 29 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask29 : Nat := sunMask% [
  "fffffffdfffffdfffbffffffffbffbffbffffbg35/9fffbfffffffdfffbg14/bffbf9bffbfbfffbg13/9g1",
  "60/bfbffbfffbfbffffffffbffbbfb7fffffff7g12/affbfb7ffff7ffffffbffff3g32/bff3ffffffbffbf",
  "fefbff7g18/9fb9fbfff57fffd777ffffffbfa3ff9ff526g12/8fc9baffe7f7ffffff8ffbg17/5a7ffffff",
  "ffbf228fa53fafafffffffffcfefefbffbfag300/bdbfbg15/9ff9g54/3ffff1g18/339f3133ffbfb3ff33",
  "g168/ebfbbffffffbffffffaffbbaffffffbfffbeg35/eg15/bbg11/bafbffbag12/afffbg163/9ffff9f5",
  "fffdffffffafffefbfffff33ffe7g18/7fffe7g18/31fff3ffffff99ffe9ffffe901g11/bfffbg33/56fff",
  "f7ffdfffffdffdff5g26/77g10/dffffffff7g11/dfffeffff7g12/effff77g10/dg15/9ffeafdf16g11/e",
  "cffff6ffbf766g16/b8fff76g10/dfcfffffffbfffafbf3f7g11/1g10/a3fbf1f2ffffa1g18/efffeff7g1",
  "0/9fffff3ffbaf53ffbg44/dg10/5dfdefffffefffffff6g17/abf9g14/effffeg12/affffabfafff33fff",
  "6g30/e7fff6ffffff33fff3fbffffffbffeffbffaffffff3ffff3ffffffffafffffaffag156/afaff8ffeb",
  "ff7fff7daf8faa3fffffbfffecg21/7eefffffffffbfag11/efff3fd3fff79ffd779ffffff6fefeg31/ddf",
  "ffdffef6e5ff77fdf9ba8ffffffddffecg12/dfcfff77f7fffffffff3fbfafffffff3fffff7ffefddfffdf",
  "fffff55c72f7fafebg10/abffbbf9g156/dffdffffffff5ff7fffffffd7ff5ff55f5fdg31/5fdfdfffffff",
  "7fffff5f5ff7fdfffffd7fd55fffff7g322/8ff9g14/9g11/9ffdg14/9ff9g14/8ffbffffffffbffffffff",
  "dff9ff9ffffffffbg44/bbfffe57cffffffdfcffcffffff3fff3eg12/cfcdffffe77fffffffebfbfafffff",
  "fbffff8g14/dff843e53af3bfbf9bf9bbfffff9ebaff8g15/dfdffffffffdf75ffcffdffdfffffff35g16/",
  "bdffeg12/dfdg15/7f7ffffffffd775ff8535g14/aff7ffbffdg300/bffbafffff7g19/dffdeg13/afe9g1",
  "7/bg17/5eg13/afffbf2fefafbff13fffffffafeg15/9fbff9ffbffbffffffff9ffb9f9fffddg34/bffffb",
  "g13/bffffdddfffff9fb9g10/bb9bffffdfffbbg30/5fdg15/15ff6g13/dfcg34/7ffff7dbf7fffffff37a",
  "f2fffffffd7ffbfdfff6g13/"]

/-- Packed bitset 30 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask30 : Nat := sunMask% [
  "g17/bffffffffbfffffbg56/bg17/bfffffbfffffbg174/bfbffbfffbfbffffffffbfffbfbg21/affbfbg5",
  "0/bffbffffffbffbffeg49/bfffbfffag13/affbbeg12/eg21/eg11/aaffbfbg24/eg300/bfffbg98/bffb",
  "bbbg178/effbbg13/ag68/bg18/bbg12/afffbg187/bfffffbbffeg23/eg19/bbfffbg10/ebg19/bg38/eg",
  "83/eg53/eefffbeg11/effffffffbffeg18/affffeg24/efbfbg13/bg11/bfbffffffffebg18/efffeg22/",
  "bbffbffbg59/efffffefffffffeg35/effffeg12/afffffbfbfffbbg34/eg11/bbfffbfbffffffbffeffff",
  "faffffffbg13/ag165/bffffffffbffffffffbfbfffbg62/bffbg61/efefffffffffbg13/eg44/bg26/bg7",
  "60/bbfffeffeffffffffeg13/bg21/efffffffffeg16/eg17/bfbffbbfbbffffbfbbffffffbffeffeg444/",
  "bffbag29/eg13/ag39/eg17/bfefefffbffbg46/bfffbfbg58/bg14/bbg11/bbbffffffffbbg48/bfffeg5",
  "7/bg13/bg17/eg13/"]

/-- Packed bitset 31 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask31 : Nat := sunMask% [
  "g13/dfffbffffffffbffbffbg40/9fffbfffffffdfffbg17/bfdfffffbfffbg176/bffbfffffbffffffffb",
  "fffbfbg21/affffbg17/bg42/bfffffeg26/dfbg24/dg17/9ffdbg13/9g20/dg13/bfffdg328/bfbg15/9f",
  "fbg80/dffffbg471/9g18/bfffffffffeg23/eg32/9ffe9ffffffcdg15/bg33/dg59/dg24/eg34/dg18/ee",
  "fdfdg43/8ffffeg24/efbg15/9g11/bg10/e9g22/eg13/dfffffffffbfdg48/dg11/dffeg54/eg12/effff",
  "ag42/eg12/bfffbffffffffbffefffffbg11/bffffffffag183/af8fafbg33/eg31/bg17/efeg38/dg12/d",
  "f9ffaffffffdfffeg13/dfdg28/bffffffffeffdfffdffffffdfffeffffffbg14/bg162/dg26/dg38/dg17",
  "/dffffdffffffffdddg331/dg14/dg11/dg17/dffdg14/8g11/bffffffffdffbffdg54/bffffdfdfffffff",
  "feffeg24/cfddffffefffffffffebfffbg11/cg17/9fffdfffbbfff9fffbbfffff9ffbff8g15/dfdg14/df",
  "ffffdg26/dffeg12/dfdg32/cdfdg23/dg304/ag25/dfffeg13/bffdg35/deg19/efffffbffdbg27/bffff",
  "fbg15/9f9fffdg54/bfffffddg21/9g63/eg57/bg11/efeg17/eg13/"]

/-- Packed bitset 32 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask32 : Nat := sunMask% [
  "g17/bffffffffbffbffbg44/bg29/bffbffbg180/bfbffbfffffbffffffffbffbffbg21/affffbg12/bfff",
  "fbg32/bffbffffffbfffffefbg47/bfffffffeeg20/efffffffffbg21/efffffffffbfbbefffbfefefffff",
  "ffffefefeffffffag588/efffbg13/affffag47/eg31/bffbag12/afffbg181/efffeg11/eg23/eg31/bff",
  "febffffffag51/eg83/eg53/eeg16/eeg10/eeg16/beffffeg12/eg40/bg11/ag19/efffeg23/bg65/eg49",
  "/effffeg12/affffag11/eg30/effffeg13/bffffffbffeffbffbffffffbg13/ag165/ag17/afbfeg11/eg",
  "23/eg31/bg17/efffeg39/eg11/bg29/eg16/bg36/efffffag17/bg739/bfffeffeffffffffeffeg11/eg2",
  "0/efffffffffeffffeg30/efffbfffbfbfbfffbfffffffefaffeg32/eg35/eg47/eg17/eg309/bfffag29/",
  "eg13/ag39/eg13/afffbfefffffbfffbfffffffag25/bffbffffffffbffbffbg39/bffffbg13/bg12/bfbb",
  "g10/bfbfffffffffbg53/eg15/eg41/bg13/eg11/bfffffeg13/"]

/-- Packed bitset 33 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask33 : Nat := sunMask% [
  "g13/dfffbffffffffbffbffbg40/9fffbfffffffdfffbg17/bfdbffbfbg17/dg304/9ffdg10/dg15/dffdg",
  "53/dg10/bfffdffdbg13/dg311/bfbfbg15/9ffbg59/bg18/bb9fbbfbffbg175/efffbffffffbffffffaff",
  "ffbg77/bfbffbbg12/afffbg163/dffff9g18/bfffffffffeg23/eg32/9fff9fffff98g16/bg33/deg19/d",
  "g38/dg42/eg16/dg18/eafdfdg24/eeg17/cffffeg20/bfffafbg15/9g10/effffdfaffffe9g18/efffeg1",
  "3/9fffffffffbfdg48/dg64/effffeg12/effffag11/eg43/bfffbffffffffbffeffbffbg20/ag165/afef",
  "ffffeffffffffdafcfefbfffffffffecg35/bg17/dbffff9g14/efeg31/dfffffffefffffffffdf9ffffff",
  "fffdg17/dfcg16/bg11/bg11/dg10/dfffffffeg17/bg162/dg26/dffffdg33/dg17/dffffdfffffdffddd",
  "g476/bffffdfcffffffffeffeg11/eg20/eg26/cg14/dffdffffbeffffbfbfffbffffffdefag18/dg10/df",
  "fdffdfffffdffffffffdg17/dffeg12/dfdg26/dffdff8dfdg14/afffffbffdg300/bfffag25/dfffeg13/",
  "bffdg35/deg13/afffbfffffffbffdbfffffffag17/9fbffdg18/9f9fffdg40/bg13/bffffffdfffff9ff9",
  "g10/bf9g63/eg15/eg41/bfffffffffbfafag11/bfffffeg13/"]

/-- Packed bitset 34 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask34 : Nat := sunMask% [
  "fffffffffefffbf2fffff7fffffbfbfff2g15/bf2fffbfafbfffffbfffffffbfefbg13/bf6g11/efbfbfff",
  "ffbf3fffbf3g11/2fbfbfbfbffffffffee7ffeffff6ff667e6ee67f6f7ffffff77fffffff7f667efeeff6f",
  "ef67fffffffefeg15/7f7fffffffff6e667eefeff6ef6ff76ff6f77ff7fffe6f7g12/2fef2bfffbfbfffff",
  "fafea63ffef2ffff637fffffffff333afebbbg15/af3g12/bff7ff3ff7fffffebfafefaffffeefbffbafff",
  "ff3f2ff2ff6fe66fffffff3ffbfbfffb77fff77fffffffffe33f3ff637fffffffff23bbffbbb3fe7f3ffff",
  "ff3ffag14/bffebfffffffffe633bffabf3ff2g12/773ff2f37fe67g583/effa3ff3ff73efffffa7fa73f3",
  "fa3fbfffbffffffff7fe7faffffbbffbbbffffffbffbf3g12/effefffffffff7fe7ffbfabfffffffabfb3f",
  "bfff3fb3fbfbg156/3ffffbf3fff3ffffffaeffe7faffefbffff7fffffff3fff3bffffb2fffe3g24/aaffe",
  "faeffebffffffag30/2fffbg10/7ffff66f7ff7ffefff6ffffe7f7g15/7fffffff6ff66g10/eg17/6efeff",
  "fefffff6g10/6ef6ff76g13/6ff66fffffffffeaffffe37ffff6e7ffee6fffef2ffff677fffffffff237ff",
  "febffff62g10/ef7g14/e7ag10/7f7fffffffff2a7fff3ffffffb7ffe2g14/2ffbaffffbff7fffeff7ffff",
  "f2fbaf3fffbg31/a6g22/e6ffeff2ffafafffaf26fbaffafbafffffffaefbff7ffbffffffffefeg15/aeff",
  "f3ffefff3g12/3fff3g18/66fff7g12/b2ffffaffffff3fff3ffffffag11/3ffff3a6eff376effbg15/2f3",
  "fff677fffe73fffa7ffff777fffffffffafbfffffffff27g10/af7g15/6g11/e73fffbfffff2g23/e7ffff",
  "fff2ffffffff2ffffffffafffeffff6ffbff67g10/eeg19/6ffag14/bffebf3ff73g13/6ff6ef2ff32ffff",
  "fff3ff2ff7ff3ffffffff7feafffff3ff6ff6fffffffffaeafffffeg11/3ffefeeff6ff2ffffffff73fbg2",
  "0/66g13/bffeffag15/af2ff6ae2g296/efffefffffefefffefefff67ffff2f7g16/7g18/3g23/2ffff7ff",
  "ff27afffffefffe72fff6f7fff7fefffff6fff2g295/6ffe2fffe66g11/7ffff33f3ff73g10/e7g19/2ffb",
  "g14/aff6eg11/3fafeeef2ffeaf3ff33fffffffafeaffefe66g439/bffaabffff73g21/677g12/bfebg14/",
  "bffbg14/efe6efafffafffffffaffabfaff3f7eff72fffff77afefffeff23bffffff3fff3ffffff3g15/bf",
  "fbff73g10/333bffbbbbfff33ffffff3ffbf7g15/7ff7fff7fffff33bffbbf7ff3b73fff3f7fff33ffffff",
  "7ff33bffffff3fefffffffff7fff7ff6ef6fffffff3fff7ffffffffbffafffeg15/32g17/2efff3fff2fff",
  "ffffffefefffffff32ffaf7fff7ffffffffaefaf"]

/-- Packed bitset 35 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask35 : Nat := sunMask% [
  "g29/bg29/bfffffbg71/bg14/eeg11/effffff7ff6f7g17/effffffff7fef6g40/e6g13/76ffff77ff7g19",
  "/afeffbfffbfbffffffffeafbffeffffffef7g11/3bffbfbg45/effffefffffffffbg29/bffbfbffff77g1",
  "4/e37fbffeg12/bbbffbfbffe7g26/bffebg10/633bffabg17/77bffafbg588/effbbg22/abfbg53/effeg",
  "11/efffffabfffffffafffffbg167/bffffbfffff3ffffffefffefffffffbffff7g11/3ffffff7fffe7g28",
  "/eg13/ag329/effbfffffbg15/6fbbf7g69/eg25/eefbg14/eg17/affffbffffff3g16/7g18/77fff7g18/",
  "ag29/3fffffaefffbg303/bg22/ebg17/3g21/7g23/7g35/eg736/effebfffeeg12/7ffff3bg16/eg38/af",
  "feg12/3fafeeefffffffbg11/efeag449/abbfffffbg21/eg50/effeefefffafffffffeffabg19/eg63/b3",
  "bfffbbfffff3ffffff7ffff7g28/3bg12/3fffff7fff73g18/bg21/7fffffff3g15/bg19/7g18/effffbff",
  "f6g19/36ffff7fff7g13/"]

/-- Packed bitset 36 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask36 : Nat := sunMask% [
  "g29/bg47/bg29/bg29/bg156/bfeffbfffbfbffffffffeaf3ffeffffffef7g12/afebfbg15/eg34/efffff",
  "ffffbffbg26/bffbffffff7fffff7fffffffffe3ffbff73g13/bffbbfffeg12/bg18/bg11/3fbfffbg17/7",
  "fbffbg590/effabg13/affafbfbfabfbfffbg34/bfbg15/eg15/bfebfffffffaffbbfbfffbg163/bffffbf",
  "7g10/efffeffbffffbg23/7fffe7g28/efafffebffffffag50/66g11/7ffffeg29/66g10/eg24/efffff6g",
  "16/77g34/37ffff7fffffe6fffff2ffff67g16/efffff66g10/eg47/3ffffffbg19/efffefffffff7fffef",
  "fffffff3ffaf7fffbg32/7g22/e7ffefffffeg25/ag17/eg17/affff3ffefff3g35/e7fff7g13/bffffag1",
  "0/bg24/afeffbg156/affffffff2ffffffffafffefffffffbg35/effag17/effbff7g65/7g34/eg16/3fbg",
  "59/bg302/efffefffffeg11/77ffffeg61/2ffff7ffff67g12/afff7fffff7g311/bfffe6eg11/7ffff3bg",
  "37/effbg30/3faffeefffffffbffb3fffffffefeag446/bffaabffff7bg21/eg14/bfeg18/bg17/eeg13/a",
  "ffebg10/73fffffffafeg49/7g23/77g11/7g28/33g12/bfff3fffff3g19/bg11/7fffffffff7fffffff3f",
  "ff7g15/eg16/7g22/bfff3g11/effffffff7ffbfffff7g13/"]

/-- Packed bitset 37 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask37 : Nat := sunMask% [
  "g152/effffeffff7ff67fe6ee6ff7f7g26/efefeg49/6effff76ffff77g22/efff6g15/ee6fffef7ffffef",
  "7g54/7ff7ffffffffefffeg11/efffffff7ff6ffefe66g17/7fffff7fffffffffeffffffeg22/effffffff",
  "f7g20/eg12/7ffffeff7g17/7ffeg611/efffffeg56/effeg17/effffffffeg184/7fffffffeffeffeffff",
  "fffff7g49/effefffffeg38/6g298/efffefffffff7ffffff7g10/7g66/6ffefefffef66g17/effff7g11/",
  "eg17/eeg10/7g35/77fff7g18/effffff7fff7g18/7ffff7f6ffff76eg18/ef7fff677ffff7ffffe7g28/e",
  "g13/7g15/eg12/77fffffffff7g191/7g10/eg40/7g23/6g41/ee7g296/efffeg13/efff6fffff7f7g35/7",
  "g23/7ffff7ffff77ffffffefffff6fffff7g15/7g295/efffffffeeg17/7g56/effeg14/effeffeg19/eef",
  "fefe6g444/eg28/eg50/efeeefefffefffffffeffeffefffffefffeg13/effeg41/7g32/7ffff7g28/7fff",
  "ffff7ff7ff7fffff7g11/7g149/"]

/-- Packed bitset 38 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask38 : Nat := sunMask% [
  "g17/dfffffdffbfffffbg10/9g29/9fffdg13/dbg10/bfffdf9bffdfbg15/df9bffff9g298/9fbdg10/dff",
  "fffffffdf9fff9ffdbfffdg27/9g20/dbg13/9ffdbg13/9fbfffffbfffffbdg584/dffdbffdfff9ffffffb",
  "ffffbfffffdbfffbdf9fff9ffffffdffff9g12/9ffdfbg15/dfffffffffdfffdf9ffb9g12/9ffdbg168/9g",
  "12/bfffffbbfffbbfffffddg10/9ffff9g36/b9fffdf9fff99g16/bg13/bg19/dffdg11/dfffffdg38/dg5",
  "9/dg23/dg16/dfbfffffffffdg11/ddbg35/bg23/bffffdfffffdbg10/dffffffffdg17/bffffffbffbfff",
  "ffbg62/dffffffffbg20/9g34/bffffbffffffbg59/bfbffffbbffbffffffbg13/bffbffbffbffbg18/dfb",
  "g11/bfffffdg11/dg11/9g15/dfdg21/dfdfffffffffdfbfffffffffdg13/dg12/bffffffffdfffffffdbf",
  "fffbbfdff9bffdfdg12/bfffb9g15/df9g15/dbfbffdf9ffdfb9ffffffffdfffbfffbbg11/bfffdfffffff",
  "fdg11/dg17/dffffffbg10/dfdg15/d9g23/ddfffffffffdfbfffdfdg17/bffff9g156/bdfbffbdf9fffff",
  "fbfbffbffffff9fffff99dfffffffff9ffff9g12/d9fdf9g13/9bdffb99ffbfddffd9dbdg14/bfbffbfb9d",
  "f9fdfdg440/dffdbdfffdfdg12/9fffbfbfffbfdfdffdg24/bffdfdg14/bdbfff9dfdffdfbd9ffdbf9fdfb",
  "f9fffbfffbdfdffbg18/dg10/dffdffffffff9ffdffffbdffdffdg27/dfdg14/bfffff9dbdff9ffdffddbd",
  "g14/bdbfffbffdfffdg296/9ffdbbfffff9g18/9ffffd9fdff9ffffffbfddg14/bg20/dffbfdfb9ffffff9",
  "ffdb99fffbfbffdbbffffffffdff9ffffbfffffff9fbff9g18/bf9ffb9fffbf9fdff9g24/bffffbg20/dff",
  "fff9fb9ffffffdfffbf9fffbfdfffbfffbffbffbfbg145/"]

/-- Packed bitset 39 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask39 : Nat := sunMask% [
  "g26/bfffffbg40/9g35/9bffffbg322/9fbdg10/dg11/bfffbffdg32/bg20/dbg13/dffdbg13/dg599/dff",
  "fbffdfff9ffffffbffffbffffffbfffbdg30/dffdg17/dg15/9ffb9g12/9fffbg168/9g19/bffffbg17/9f",
  "fff9g36/bdfffdfffffd9g50/dg20/dg38/dg59/dg23/dg18/bg23/bg59/bffffdffffffbg37/bffffffbf",
  "fbfffffbg92/bg34/bg11/bg59/bfbfffffbfffffffffbg13/bg165/bg17/bg11/bg59/bg103/dg16/9g23",
  "/dg36/bg739/bffffdfdg16/bfffffbg63/dffddffdbfffffbfffffbffffffdffbg18/dg30/bg34/dg35/d",
  "bg15/bfffffbg303/bfffbbfffff9g18/dffffdg12/bfddg35/dg14/bfffbbbfffbffffdbg25/9fbff9g20",
  "/9fff9g35/bg25/dfffff9fb9g10/bf9fffbfdfffbg157/"]

/-- Packed bitset 40 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask40 : Nat := sunMask% [
  "g26/bfffffbg10/bg29/bg17/dbg10/bfffff9bffffbg17/dg304/dfbdg10/dg15/dffdffffdg48/dbg13/",
  "dffdbg13/9fbg597/dfffbffdfff9ffffffbffffbg11/dfbfff9g27/dg17/dfffffffffdfffdf9ffb9g12/",
  "bfffbg168/dg30/ddg10/9ffff9g37/9fffdfdfff99g16/bg33/dg20/dg38/dg59/dg23/dg18/bg23/bg59",
  "/bffffdffffffbg37/bfffffffffbg68/dg143/bbfffffffffbg13/bg165/bg17/bffffbg47/bg28/bbg29",
  "/bg12/dg36/bg10/dfdg16/dg23/dg10/dg25/bg161/bdg16/bffbffffffdffffff9dfffffffffdffff9g1",
  "3/9g18/bdfffffffffddffdddbg17/bfffffddfdg591/dg10/dffdffffffffdffffffffdfffffdg27/dfdg",
  "14/bg11/9ffdffddfdg14/bfffffbffdg300/bfffbbfffff9g18/dffffd9fdff9ffffffbfddg35/dg14/bf",
  "ffbbbfffbfbffdbbg11/bg12/9fbffbg20/9fffdg40/bg26/9fbbg10/bf9fffffffffbg157/"]

/-- Packed bitset 41 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask41 : Nat := sunMask% [
  "g17/dfffffdffbfffffbg40/bfffdg13/dbg14/df9bffdg17/dffbg303/dfbdg10/dg11/9fffbffdg54/bg",
  "13/9ffdbg15/bg597/dfffbffffff9g11/bffffffbfffbdg33/dg36/bdg12/9ffdbg188/bg65/9fffffdff",
  "fddg30/bg22/dg17/dg38/dg100/dfbg59/bg23/bg11/bg19/dg17/bffffffbffbfffffbg62/dffffffffb",
  "g20/9g34/bg11/bg59/bffffffbg24/bfffffbfffffbg18/dfbg11/bg45/dg23/dg11/dg11/dg26/bg17/b",
  "g11/bg57/bfbg23/bg120/dg12/bfffffdg17/bffff9g734/bg23/bfffffbg51/bg11/dfbfffffffdfffbf",
  "ffffffffbfffffbg41/bfffffffbg51/bg11/bg23/bfbfffbg303/9ffdbffffff9g18/dffffdg54/bfffbd",
  "ffffffbfffbf9ffffffffdg10/dfffffffbfffffff9fbg23/9fff9fffbg63/9ff9g10/bf9fffffdfffbfff",
  "ffffffbg147/"]

/-- Packed bitset 42 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask42 : Nat := sunMask% [
  "g17/dfffffdffbfffffbg10/9g29/bfffdg13/dbg10/bfffdfbbffffbg15/df9bg303/dffdg10/dg23/dg4",
  "9/bg13/dffdbg13/dfbfffffbg591/dfffbg13/bg50/dg50/bffdbg187/bg12/dg10/bg42/9fffffffffdb",
  "g16/bg13/bg19/dg14/dg44/dg59/dg40/dfbg23/bg59/bg11/bg37/bffffffbffbg68/dffffffffbg20/9",
  "g113/bbg35/bg20/bg11/bg69/dg11/dg11/dg26/bg17/bfffffbg23/bfffbg47/bg43/dg11/dg78/dg12/",
  "bfffffdg17/bffff9g156/bdfffffffbffffffffbffbg12/d9g29/dg17/9bffff9fffffdfffddg19/bffbf",
  "ffffdg602/dffdffffffffdg14/dg29/dg14/bg11/bfffffdffdg14/bfffffbg303/bfffbffffff9g24/9f",
  "dff9ffffffbg45/bfffffffbffdbb9fffffbffdg10/dff9g12/9fbg21/bf9g44/bg26/9ffbffffffdfffbf",
  "9fffffdfffbfffbffbg150/"]

/-- Packed bitset 43 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask43 : Nat := sunMask% [
  "f6cdf6f6cffff7dd57fedfcefffffffffc56ffcc46f7ee66f6cc46fece47f7ced7fffc46fffd77f6ee66f6",
  "dc56f6cc46fedd46f6dc46fecccef6ff56fffffff6ccf6f6cc4ef6cc46ffffff77df5ff6d44e66d44666d4",
  "4ef7d557ffd44767fcf666dcff66d4576fdcd7ffd44677fdf76efe6766d45666f54666d446ffffffeefece",
  "e6ff56ffffff66d4ce76d45e66d446efcffeefffdffedcceeefeeeeececefeccfeefccceffeeeeeecccefe",
  "eeefffdddfefcccefffdffeeeeeeeecfdeeeccceeedcdeeedfceeeecdeeeffdeg13/eccceeeccfeefddf67",
  "fdf5ffed4466ed4466ed44efef6766ff4d66fd456eed4466fd5476fdcd76ff4cf7ff77f7eff667fd55f6ed",
  "446ffffff6ed446eedcce7eff56ffffffeed4c67ef44eg150/e6c5fff6cf5ffefc4fe6d44feeccdff6c45f",
  "efc64fffd55ff6c54fe7c44fffffffeff44ff7f57g13/e6d44ff6df4fe6d44feecdcfe6ff5fffffffe6f4d",
  "ff6e44fe6cfffffc5fe7fdfffffc4f66ff4f66fc4feffc4f66fc4f67fc4f66fc4f66fcff7efccff6fc4f67",
  "ff7f76feef66ffff7ffc4f6ffffff6fd4feefddfe6ffff6ffffff6fc6f67fecfeefcff6efcff666cf7ffff",
  "fff6ff466eeccfef6c4766fc46677d5f7f6c566efefef67dcf7ffffff77f57766ee6666c47f66c46e66f4f",
  "667d466fffdff6fff76ffffff66c4ee76c46efffffff7ddff77df5ff6cf4e77d55feefcfefeeefeefccce6",
  "7c44ef6c44e66f44fefccdfffc46e77f57f66fe7e76cf5e6fc45effffff66d44ffeeeee6fff7effffff66f",
  "4cef6c44e6fc55ef6e5f766cf5ff6c44666d44666c44ef6c4df6fc4c6f7c44f66c44f66f447efccdf7fc44",
  "677f57766ee66eecefe66f44667f466f6df4feeeeeef6fff6ffffff66c4c6ffe44eeefccef6f5f6f6fffff",
  "fd5d6fedddeffddcff6d5d6ffddceffd5c7f7d5d7fffffff7ddd7ffd5cffffdfff6ffeffffffff6dfcff7d",
  "5c6f7f5d7fffffff6fff6fffffff7f5f6fffffff6d5c6g288/e6c7f6f6df5fffc646f6d64e66c64effffff",
  "6fc64667e74f66c657eececff7ced7efcece77f7f7eeffee66c6566ec64666d64666d64eeecece66ff56ff",
  "ffff66c6c67ee66f76c656f6fdf6eeefdff6e4c666f5c666f4ceffffdf6fe5c667e4c666e4c6e7e4c767ee",
  "f76feff677fff766eee667e4d76fe4ceeefcce66f4d6fffdff66ffd6ffffff66e4c676f6feg294/eeddfe6",
  "edfdfffd5c66ed4c66ed4cefedcde6fd4c66ffcc6ffffff6ed4c7ffffff6fd4d67ff5f7eefef66ed4d66ed",
  "4e6fed4cefed4c6ffffffefffdfffffff6fdec6ffffff6ed4c6f6cffe66cf7fffcfceffffffeecfcfffff7",
  "fffffff67cf4e6ecf4e66ffffefcfdf6fcf4effff7f66ef6e76cf7e66cf4e6fdf4effffffffdfdff6ff5ff",
  "ffffff6cfcef6cf4e66cf4eg145/7f7f7fffffff6f44666d6e666c44ff6c5566fc46fefcccf66c646fffff",
  "f6fecd7ffc45677ff7766ee6666c45666c4466ef6666ed456eececeeeffdeffffff6ff4c676c4ce66c5feg",
  "145/6fdff66fffffef6ff7ef5ff66f6fff6f4ff6ff6ff67f4ff66f4g14/6ff4ff77f5ff76feff66fcff66f",
  "4ffffffff66f4ffeefcff6g11/66f4ff77f5ff66f6g147/effffffcfdfffdddfffdefffecccffeccdfffcc",
  "cfffcccffecccg15/cccffffdfffeeefffecfdffecccffedcdffedccffeccfffeffdffffffffeffdffeccc",
  "ffecceff7d5f6f6df5ff7d446f7df57fffffffed456ffd446f7d446f6d447f6d447f7ddd7fff666f7f577f",
  "6ff66f6f65ff6d4f6fffffff6f446fedccg14/6f6eff6f66ef7d557f6d5f66edfffffffff66dc4766d44ff",
  "fffff6fd4466fd44666d64f6ff4476fdcf77fd55777f7f7fefeef66dc5f67d446f7d55767d446eedece66f",
  "ff6g12/76d44e6fd646ffc5f7ffcf5fffcc46eff446fff55fffffffefc446efd446efc54fefcc47efccd7e",
  "fcc47fff777efee6fefc556efec46efdcc6efd4f6efceceefff5g15/d4feffd5f7ffd5f77fdf5fffffff7f",
  "d577ffdddfffd557ffd5577fd5577fd5577fd55f7ffff7ffffff7ff577ffff777ff7577ff5577fd5577ff5",
  "7fffdddf7fff57ffffff7ff5d77fd55f7fd557e6c5f6f6cf5ff6f44667f45666e66ff6e4f66ff4f6f7c4c6",
  "ffffffe6ef6767fcd76fc4467ff57766fe6666c45666c4466ed44666d447efccce66ff76ffffff66c4c676",
  "c44f6eccc6"]

/-- Packed bitset 44 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask44 : Nat := sunMask% [
  "f6cdf6f6cffff7dd57fedfcefffffffffc56ffcc46f7ee66f6cc46f6cc47f7ccd7fffc46fffd77f6ee66f6",
  "cc56f6cc46f6dd46f6dc46fecccef6ff56fffffff6ccf6f6cc4ef6cc46ffffff77df5ff6d44666d44666d4",
  "4ef7d557ffd44767f4f666d4ff66d4576fdcd7ffd44677f57766fe6766d45666d54666d446ffffffeefcce",
  "66ff56ffffff66d4c676d45e66d446eecdfeeeffdffeccceeefeeeeecccefeccdeefccceffeeeeeecccefe",
  "eeefffdddfefcccefffdffeeeeeeeecfdeeeccceeedcdeeedfceeeccdeeeffdeg13/eccceeeccfeefd5f67",
  "fdf5ffed4466ed4466ed44efef6766ff4566fd4566ed4466ed5476fdcd76ff44f7ff57f6eff667fd5576ed",
  "446ffffff6ed446eedcce6eff56ffffff6ed4c67ef44eg150/e6c5fff6cf5ff6f44fe6d44feeccdff6c45f",
  "efc44fffd55fe6c54fe6c44fffffffeff44ff7f57g13/e6c44ff6df4fe6d44feecdcfe6ff5fffffffe6f4d",
  "ff6c44fe6cfffffc5f67fdfffffc4f66ff4f66fc4feffc4f66fc4f66fc4f66fc4f66fcff7efccff6fc4f67",
  "ff7f76feef66ffff7ffc4f6ffffff6fd4f6efcdfe6ffff6ffffff6fc4f67fc4fe6fcff6efcff666cf7ffff",
  "fff6ff466eeccfef6c4766fc46677d577f6c566efcfef67ccf7ffffff77f57766ee6666c47f66c46666f4f",
  "666d466fffdff6fff76ffffff66c4e676c46efffffff7d5ff77df5ff6cf4e77d55feefcfefeeefeefccce6",
  "7c44ef6c44e66c44fefccdfffc44e77f57f66ee7e66cf5e6fc45effffff66d44feeeeee6fff7effffff66f",
  "4cef6c44e6fc55ef6c5f766cf5ff6c44666d44666c44ef6c45f6fc446f7c44f66c44f66f447efccdf6fc44",
  "677f57766ee66eeccfe66f44666d446f6df4feeeeee66fff6ffffff66c4c6ffc44eeefccef6d5f6f6fffff",
  "fd5d6fedddeffd5cff6d5d6ffddceffd5c7f7d5d7fffffff7ddd7ffd5cffffdfff6ffeffffffff6dfc7f6d",
  "5c6f7f5d7fffffff6fff6fffffff6f5f6fffffff6d5c6g288/e6c7f6f6cf5fffc646f6d64666c64effffff",
  "6fc64667c64f66c657eececf67ced7efcece77f777eeefee66c65666c64666d64666d646eecece66ff56ff",
  "ffff66c6c676e66f66c656e6f5f6eeefdff6e4c666f4c666f4ceffffdf6fe4c667e4c666e4c666e4c767ec",
  "f76feff677f5f766eee666e4d76fe4c6eefcce66f4d6fffdff66ffd6ffffff66e4c676e6feg294/eeddfe6",
  "edfdffed4c66ed4c66ed4cefedcde6fd4c66fd4c6ffffff6ed4c7ffffff6fd4d67ff5f76efef66ed4d66ed",
  "4c6fed4c6fed4c6ffffff6fffd7ffffff6fd4c6ffffff6ed4c6e6cffe66cf5ffecfceffffffeecfcfffff7",
  "fffffff67cf4e66cf4e66ffffefcfdf6fcf4ef7ff7f66ef6e66cf5e66cf4e6fdf4effffffffdfdff6ff5ff",
  "ffffff6cfcef6cf4e66cf4eg145/7f7f7fffffff6f44666d44666c44ff6c4566fc44fefcccf66c446fffff",
  "f6fccd7ffc45677ff7766ee6666c45666c44666f66666d456eeccceeeffdeffffff6ff4c676c44e66c5f6g",
  "145/6f5ff66fffff6f4ff66f4ff66f4fff6f4ff6ff4ff67f4ff66f4g14/6ff4ff77f5ff66feff66f4ff66f",
  "4ffffffff66f4ffeefcff6g11/66f4ff77f5ff66f4g147/efdfffecfdfffdddfffdcfffecccffeccdfffcc",
  "cfffcccffecccg15/cccffffdfffeeefffecfdffecccffedcdffedccffeccfffeffdffffffffeffdffeccc",
  "ffecccff6d5f6f6df5ff6d446f7df57fffffff6d456ffd446f7d446f6d447f6d447f7ddd7fff666f7f577f",
  "6ff66f6d45ff6d4f6fffffff6f446fedccg14/6f6eff6f66ef7d557f6d5f666dfffffffff66d44766d44ff",
  "fffff6fd4466fd44666d44f6ff44767dcd77fd55777f777eefeef66d45f66d446f7d55766d446eedcce66f",
  "ff6g12/76d44e6fd446efc5f7ffcf5fffc446efd446fff55fffffffefc446efc446efc54fefc447efccd7e",
  "fc447fff577efee6fefc556efc446efd446efd4f6efccceefff5g15/c4feffd5f7ffd5f77fdf5fffffff7f",
  "d557ffdddfffd5577fd5577fd5577fd5577fd5577fddf7ffffff7ff577ffff777fd5577ff5577fd5577fd5",
  "5fffdddf7fff57ffffff7ff5d77fd55f7fd557e6c5f6f6cf5ff6f44666d45666e66ff6c4f66ff4f6f7c446",
  "ffffff66ef6767fcd76fc4467ff57766fe6666c45666c44666d44666d447eeccce66ff76ffffff66c4c676",
  "c44f66c446"]

/-- Packed bitset 45 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask45 : Nat := sunMask% [
  "g22/dg35/dg41/dfffffdfffffdg23/dg20/edccf66ff6f77fd7ff7d55ffffcff67ffffeedfff7ff5dfefd",
  "cffffff5f77g22/66f66fffffffeeffdg16/ddfffffff66f66g11/dg21/ccg10/efffefdfcg13/efdccg27",
  "/dcffffffcg28/cffefefffffffff7fff5ffffdd7ffffff7fff7ffff7f7fffdg12/df7ff5f7fffddffffff",
  "f7ff77g28/5f7g24/7ffd5g151/eedffff7cfdffeg13/dfff6c7dfeffeffffdfffffdfdff7ddffffffffef",
  "f4fff7g23/6dfffe6d4cfffcfdg22/ccff6efffffcfff7fdfffffcdff7fffff7ffdffffcff7effff77ffff",
  "fefdfffffffffefedffffddfffff7g26/efd5ffefdg23/efffefffffffcff7ffdf7g11/6ffffffff6fffff",
  "ffff7f7dffffedg11/dg13/7g57/df6g15/dfdfffffffffdfdfffffffffeeffeffcffefcg15/efcfdffffe",
  "effffdg26/efdecfffeg18/dffffcfcfeffffffefff7ffffffffdeffffdg23/dffffedg11/dcffffd4ffff",
  "fdg25/7g33/eg15/7ffffffdddfffdfdfffffffffdfdffffdffffdg30/dg356/e6fff7ffff7fffdfcff6df",
  "4fffff7g13/77ffffeedfdfffdfdfffcfffefffef7ff7g21/7df57f6df4feecfdg17/df7fef6g13/efefdf",
  "fffcc77effcff7ffffffffdf6ffff767efffeeffcffff7d7ffffff6g35/e7f4d7g27/eg298/dg12/dg16/d",
  "ddg21/dddg16/dg22/dddffedfeg43/6fef7g37/eedfff7fffffefcg13/7g33/dg23/cf6g156/7g12/eedf",
  "ef77fd7ffecf576ffdffffcfffefdg11/eddffff55ff7ff7g19/6ff767eedf57eecfdg19/7fcdefffe7g14",
  "7/6ffff67fffffffeff7fffff7ffffffef4ff6ffefff7ffffeeg16/6ffeff7ff5g26/eef4ffeeg19/dffff",
  "ffff6ef6g154/cfffffffdfffdg11/ccdg15/dfcg15/dfcffffdg22/dedfffdccfffcg19/dfffcfefffeee",
  "ffffffff7g11/7g12/d6fffffef7g13/7f7f7ffdg10/7g29/7f6f7ffdg34/efff7g13/6fffff7g13/ef7ff",
  "fff7feffeffff7g17/7g23/7f7f7f6e7feg25/eeffff6efffcfffffcfdfffcccfffffdffffdffffffffeff",
  "cffefffffefdfffffdfdfffccffeffcdg25/efdfcffffcffefeg39/7g26/7f7g11/7ffffff7g17/7g65/7f",
  "f7ffffefffffcf5ffefccff7ffdff7ff7g12/7f7cff7g15/cdfffd46ffff57g22/547f7f757g21/ddfffcc",
  "4fffeeef"]

/-- Packed bitset 46 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask46 : Nat := sunMask% [
  "g157/effef66ff7f77fffff7f7ffffffff77g10/7fffffefffffffff7f77g23/7f67g37/6efeg46/efffef",
  "ffeg13/eg71/efefffffffff7g10/7g54/7ff7g56/7g224/7g80/7g17/7g10/7fffff77g19/eg12/7g58/e",
  "g19/7g11/7ffffffff7fffffffff7f7g32/7g59/6g43/effeffffeg15/efeffffffeg32/effeg28/efefff",
  "fffffefff7g63/6g31/7g33/eg15/7g425/eg17/eg42/eg71/efeg23/eg27/efffefffeg13/eg68/eg448/",
  "eg53/eg230/7g18/77fffffffff77g32/77ff7ff7g55/7ffffffff7g147/effff6g11/7g12/effffeffeff",
  "ffffffeg17/6ffeff7ff7g26/effeg32/6ef6g179/eg65/eg36/effffeeg20/7g21/7g13/7g17/7g89/6g1",
  "9/ef7g10/eg22/7g23/7f7fffeg29/efffff6eg17/eg19/eg11/eg17/eg29/efffeg49/7g26/7g38/7g65/",
  "7ff7ffffefffffef7g14/7g15/7fffff7g21/77ffff77g22/767g34/6fffefef"]

/-- Packed bitset 47 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask47 : Nat := sunMask% [
  "g106/dg29/dg20/efeef66ff6f77fffff7ff7g19/7fffffefffffffff7f77g22/66f66g37/66f6g34/cg33",
  "/efdfeg35/dg28/dffefefffffffff7fff5ffffdf7g21/dg14/7ffdf7g12/7ff7g29/5f7g24/7ffd5g159/",
  "cfdg16/dffffffdfeg19/ddg11/5g28/dfffffdddfffdg25/cfffefffffffff7ffffffffdff7fffff7ffdg",
  "13/7g20/eg42/5g28/eg19/7g11/6ffffffffefffffffff7g34/7g59/6g27/dg11/efffeffcg20/efcfdff",
  "ffefffffdg26/efdedg22/dffffcfcg22/effffdg41/ddffffd4g31/7g33/eg15/7ffffffddg18/dffffdg",
  "35/dg370/dffff6dg35/dfffffcfffffffef7ff7g27/6df5fffdg19/df7fef6g22/df7feffcg11/dffffff",
  "7g17/7ffffff6g35/e7f4d7g27/eg311/dg16/dfdg21/ddg17/dg22/ddg52/ef7g51/eg13/7g57/cf6g445",
  "/6ffffffffeffffffff7ffffffeffffeffeg26/6ffeff7ff5g26/eeg34/6ef6g309/7g53/7g29/7fff7g75",
  "/ef7g33/7g23/7f7g34/effff6eg11/dfffcdefffffdffffdffffffffeffdg16/dfffffddffeffddg25/ef",
  "dfeffffdg44/7g26/7g20/7g17/7g65/7ff7g10/cf5g11/dff7g37/ddffff46ffff57g22/56ff7f7dg22/d",
  "dfffffffffeeef"]

/-- Packed bitset 48 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask48 : Nat := sunMask% [
  "g157/efeefeeffeg19/67g10/7ff7ffeg11/77g23/efeg38/7g49/efffefffeg13/eg83/7g10/7g114/7g1",
  "62/7g25/7g21/7g13/7g27/7g41/7g10/7g25/eff7ffffff7fffffeg11/efeg71/eg19/7g11/6ffffffffe",
  "g11/7g32/7g59/6g40/effefffffefeg15/efeg39/effeg28/efeffffffffeg13/eg33/eg19/6g31/7g33/",
  "eg441/eg14/effeffeg26/eg12/eg71/efeg22/eefffffeg19/efefffffffeg13/eg68/eg446/6feg45/7f",
  "ffffffeg71/eg188/77g32/77ff7ff7g22/777g187/6ffff67g10/7g17/6g11/eg17/effeff7ff7g26/eff",
  "eg32/7g312/7g21/7g31/7g71/eg39/7fffffffeg51/7fffeg29/eg10/efffffefffffefeg19/eg29/eg11",
  "0/7g38/7g65/7fffffffefffffeg32/7fffff7g21/7fffff7g24/eg35/efffffff"]

/-- Packed bitset 49 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask49 : Nat := sunMask% [
  "g157/edcefeeffef77ff7ff7dd5ffffcg14/7ff5dfefddffffff5f77g23/efeffffffffeeg28/77g36/ccg",
  "32/efdcdg28/cffffffeg28/cg14/7fff7ffffdffffffff7fff7ffff7fffffdg17/5g14/7ff7g29/7g29/d",
  "5g301/7fdfffffcfffffffff7fffffffcff7fffff7g18/efedffffddg35/7ffefdg23/eg19/7g11/6fffff",
  "fffefffffffff7g34/7g59/6g15/dg11/dg11/eeffeg23/efcfdg10/dg34/eg18/dffffcfcg21/deffffdg",
  "41/ddffffd4fffffdg25/7g33/eg22/ddffffdg18/dg35/dg370/dffffedg37/dg41/dffeffeffeg24/efe",
  "g22/deffeffeg11/df6g29/eg36/7f7g29/eg311/dg16/dddg21/dddg16/dg23/ddffeffeg43/6fef7g43/",
  "7fffffefcg13/7g33/dg23/cf6g170/edfef77ff7ffffff77ffdg22/eddffff77ff7ff7g22/777fffffffe",
  "cg23/cdg170/7fffff7ffffffffdff6ffeg26/effeff7g29/eef6fffeg28/7ff7g309/7g12/dg29/dg10/7",
  "g33/7g75/ef7g33/7g25/7fffffffeg26/effff7g10/cfffffcceg39/dfffffcdffeffcg26/efffeffffef",
  "fefeg39/7g47/7g17/7g65/7ff7g10/cffffefefffffffff7g15/7g21/ddfffd4effff5g24/eff7f7f7g27",
  "/ccfffffff"]

/-- Packed bitset 50 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask50 : Nat := sunMask% [
  "ffffffffefffffdf7fffdg13/7ffffeg16/df7fffcefffffe7fffff7g15/ceffffdf7fffde7fffcg23/cf7",
  "fffeeffffffff77df7ffeddcf66f66766d44ff7dd5ffffcf7g12/7fd557efdcdfffff5f77fdf7g15/ddfee",
  "dccfffffffeeffffe6g22/66f6ffffffffeffffffefeffffffffeeeeeffeeeg32/effeg20/eeeeefeefeff",
  "eeffffeefffffeg17/efeffeeefffffffff7fdf7fffdd5fffffff7fd55ffff7ff7ffdg14/7fd5ffffffff7",
  "ff7ff7ff77g15/dddfffffff7fd55fffdfff7g14/5ff7ff55g446/6ff7g10/e67fefdfffefcfffffef7g21",
  "/cg11/577g13/efceffefdfff7fc77g19/7f5fff6ff6g15/df7fffcfcfffffffeffcffffeeffeg20/d5fef",
  "cedfffeefffffd7g13/effcdfffffffefde4fffefffeg14/ddfffcc4g14/6ef7ff6ccf766d647fffffff6c",
  "4df6ffcg22/ccdfffccff77f777g13/efccf67f567f6df4ffffffff6fff7ffffff7ff5d7ffec4fefffefff",
  "fffff6ffffffffd7g10/cffeffdg35/cg20/effcff7ffc7g13/eg23/6ffeg297/df7fffdfdff7d6g34/dfd",
  "fffcfffffeefffff7f7g12/eececff7df5776de4feecfff66fff7ffffff77f7df7ee66f7ee67fffffffeee",
  "ffff6edc7feffefeef4cfffffdf6ffdf7g13/7fff7ffffff7feg23/eccfeefeef77f5d7fffffffeg10/77f",
  "7d7f6f6g303/edffffffdfffff7g10/ddfffffdg16/d5g10/ddfffff5g16/ddfffed5fffedg45/77df7g13",
  "/eecfcg25/77ffffefcfdf7fffffffff7g14/ecfcf6fff4fffffffffdffff6g17/6cf4g164/6fc4ffedeef",
  "76d44fffff777ffcg29/67fffff7g14/edccf7ff6677fdf57fedffffeg10/7ff7f7fedcfff7f7g153/6fff",
  "ffefeffffffff67fffff7fdff6ffeg26/6ff6ff77f5g14/eefcffffffff66f4fffeffff6g11/77f5ffffff",
  "ff6ef6g297/eff7ffffffff7df57fffffffed457fffeg22/dddffff66ff7fd77g14/ddg11/447g19/7f7ff",
  "f6ff6g13/6fdfffffffffe6fef7eefccfffffff6ffcf7g20/dcffffffff77f7f7g12/efddfff7f5d7fffff",
  "fefffff66fff7g12/76dfdf6ff6eg15/cccg10/ddfffffffeffcg16/dfdfefccdfefccdg22/ddfefdccfff",
  "ffffefefffeg19/dcg14/7fff7g15/dddfffdd57fffdg14/7fd57g13/7ff777g15/ddf7ff5577fff7fffff",
  "ff7g11/7ff5d7ffffff7ff7fffffffff6cf7ff7fdf777f75766e66ff6ffff6ffef7g16/7feffcdf6fc46f7",
  "ff577g12/efcfcf6fd64767f4f7ffffff66fff7g19/eeeef"]

/-- Packed bitset 51 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask51 : Nat := sunMask% [
  "g157/edfef66ff6f77f77ff7dfdffffcg14/7fd7ffefddffffff5g25/eefeefffffffeeg28/66f6g34/eg6",
  "6/eg35/effefefffffffff7fdf7fffddg11/dfffff7fffffdg14/7fddg14/7ff77g27/d5g26/7ffd5g449/",
  "7g11/6ffffffffefffffffff7g34/7g26/7ff77g25/7ff6g39/efffeg23/efcfdffffefffffdg26/efdedf",
  "ffeg23/cfcg17/7ffffeffeedf4ffffffffedg29/dddfffdcfffff77g24/7feffdg28/cg42/dg411/dffff",
  "7dg35/dfffffcfffffeffffff7g27/6df5feecfff77g14/df7fef6g22/df7feffeg11/dg24/7ffffff7feg",
  "34/7f5d7g22/dff7feg304/dffffffdg16/dg23/ddg17/5g22/d5g52/dg53/cfdg69/cfcg170/effef77f5",
  "7fffff777ffdg29/77fffff7g19/7ff767ffff57feg25/dfffff7g161/effffffff7g11/effeg26/6ffeff",
  "7ff5g26/eefffffeffff7g23/7ff7g309/7g19/eg33/7g31/6f7g55/6g19/ef7g33/7g21/7f7f7g13/7g17",
  "/7fffffff6eg15/ccg11/dffffffffeffcg16/dfffefddffefccg26/efdfefffffffefeg24/dg14/7fff7g",
  "23/77g18/7ff7g14/7fff7g29/7fffffff7g23/7ff7g10/cf7ffffffff7ff5ff7f77g34/dfffff56ffff57",
  "g22/76g14/7g24/efef"]

/-- Packed bitset 52 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask52 : Nat := sunMask% [
  "g34/7g28/eg12/7g16/effffff7ffffe7g29/7ffffeg15/effff66ff7f66f66ff7fffffffeg14/7ff77fef",
  "feg32/eeg10/eeffffeeg22/66f6ffffffffeffffffeg11/eeeeffeeg57/eeeeefeefeffeeffffeffffffe",
  "g17/efeffeeefffffffff7fffffffff7g55/7fff7g37/7g17/7fff7g599/eg10/effffeeffeg53/effefff",
  "fffffeffeefffeg23/eeeg17/7ff6fef766ff77fffffff6efff6ffeg22/eeffffffff77f777g15/eff77ff",
  "f7f6ff6g19/7fffffffff7fefffeg18/7g10/eg62/effeff7ffe7g37/6ffeg308/7g42/eg12/7g21/7ff77",
  "f6ff6fefefff76g17/eefef7ff77fffffffefeg10/efffffeffeg65/efefffeff7f7f7g18/7ffff7f6f7g3",
  "71/7g21/ef7g345/6fe7ffeffff76f66fffff777ffeg36/7g14/efeef7ff667ffff77fefffffeg17/efeg7",
  "34/6g11/e6fff7eefeeg10/ef7g21/effffffff77f7f7g12/effffff7f7f7ffffffefffff66g22/6ff6eg1",
  "6/eg44/efeeg32/effeefffffffefefffeg20/eg14/7fff7g43/7ff77g13/7fff77g36/7g11/7g11/7ff7g",
  "10/ef7fffffff77ff7f76ef6fffffff6g21/7g13/7g17/efefefefffefeg36/eefef"]

/-- Packed bitset 53 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask53 : Nat := sunMask% [
  "g157/eddcfeeffef77ff7ff7dd5ffffcg14/7fd5dfefdcdfffff5f77g22/eefcffffffffeeg28/77f7ffff",
  "ffffeg25/eeg35/eg29/effeg32/eg14/7fff7ffffddfffffff7fff7fffffff7ffdg32/7g56/dfffffd5g4",
  "49/7g11/6ffffffffefffffffff7g61/7fff7g28/6g15/dg23/eeffeg21/dfefcedfffeefffffdg34/eg18",
  "/dffffcccg15/efffffceffffdg41/ccffffccg31/7feg25/dffffecg15/7fffffffff7g79/7fff7g340/7",
  "fffdfdff7dg37/dfffffffffeefffff7g21/7ff57f6feefeeefff77fff7g12/7fee6f7ff77fffffffefeff",
  "ff7fddffeffeg11/df6g31/eg34/7f7g29/eg311/dg16/ddg22/d5g17/5g23/dg52/dg51/efcg47/dg23/c",
  "g172/edfef77ff7ffffff77ffdg29/77fffff7g22/767fffff7fedg23/ddg603/7g13/6fffffeg33/7g31/",
  "6f7g75/ef7g31/7f7g65/7g16/dcg40/dfffffccfffffcg26/eg11/efeg39/7g47/7ff7g14/7g41/7g23/7",
  "ff7g10/cf7ffffdffffff5ff7ff7fffffff6ffff7g21/cdfffc56ffff57g19/effeeff7f7f7ffffff77g28",
  "/"]

/-- Packed bitset 54 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask54 : Nat := sunMask% [
  "g69/eg81/7fffffeffcfeeffff7fff7ff7dfdffffff7g12/7fd757efdcdfffffff77g22/eefeffffffffee",
  "ffffe6g22/77f7g161/d5fffffff7g11/7g35/7g31/ddffffffff7g14/dffffff5g446/eff7g11/77fffff",
  "ffefffffffff7g21/cg11/dg27/7fd7g29/6g15/df7fffffcg15/eeg24/dfffcedffffefffffd7g27/df5f",
  "ffeg18/ddfffcc4g14/6ef7ffefcffe6df57g38/ccdfffccg27/7f767g13/7g13/ddffffd5g14/7fffffff",
  "fd7g52/cg26/7ffc7g349/7dg47/effffff7g21/7dff776dfffefefff76g18/e7ff7ff7ffffffffeefffff",
  "6fdcffeg14/df7g59/efffef77f5dg28/7g303/edffffffdg16/dg23/d5g10/ddfffff5g21/eddg52/dg53",
  "/efdg35/cfffffffffdg23/cg168/d6ffeffff7fff7fffff777g32/67fffff7g22/6677fff57fefffffeg1",
  "9/cg591/eff7ffffffff7ff77fffffffef777g33/77ff7ff7g28/767g44/dg32/7g20/dg10/7g23/7f5d7g",
  "13/6g18/dfdffff7g17/cg40/dfffefccffffccg26/effcffffffffefeg24/dg18/7g21/dfdg19/7ff57g1",
  "3/7fff7g19/7ffd5f7g26/dffffffff7ff7g146/"]

/-- Packed bitset 55 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask55 : Nat := sunMask% [
  "g157/6dc4eeeffef77df5fffdddfffdfcfefffffefffff6ff4dfefdcdfffdcee77ffffffff6g14/efeffff",
  "ffffeeg29/7g18/dcfeefffefffdfffffccfeefcfffffefffefefeeg14/cccfffffffffefeg16/cdeefffe",
  "g28/cg14/7fdfffffdddfffffff7fdfdffff7ff7fffdfffdddg58/7g23/dfffffddg164/eff6fffffffffd",
  "fffffc55fefcfffffdddfffffffe7cccfffffffeff46ff7ff7g20/6ffffe6f6efffcg19/dffffe6ff7g10/",
  "7fdfffffcffeffffff7fdffffffff77fdff7ffedffeffffeefcfffefedffffddffffffffeffffeg21/7ffe",
  "fdffeg20/eg19/7g11/6fffdffff6fc76ffff66ffddg12/effffcfffffffff7fd7fffff66g13/6fcg34/df",
  "6g13/7fdfffffffff7fdf7fffffffffeefeffefeeffccffffffff7ff6cfffcedfffeffefffdff7fff7g22/",
  "7ffffeffeg15/dffffcc4f7ff7fffffffffeefffffccfef7dg23/ccfffeeffffefcffffecffffccfefffdg",
  "23/df6g27/dffffeeg22/ddffffdfffffdg17/ddg22/dffffffdg23/5f7g337/effffffcecefedfeg23/df",
  "fffffffececffffeffffcedeg11/eg16/dffefeeefefffeg20/eeeg25/66ffef77ffdfffffdf6fffffefed",
  "dffeefefefe4cffffeffefefffffffff7g24/7f7g29/eg303/efffffffdfffeg12/dcdfffdfdg15/d4dg16",
  "/5g23/ddffeffeg43/6fef7g15/dfdg15/cfdfefefee6fffffefcffffffffeffff7fefef6g27/dg23/cf4g",
  "170/edfef77ff5ffefff77fcf6g21/eddffff77ff7ff7f7fef6g14/ef767fffffffecg23/cdg158/67g10/",
  "7fffff7ffffffffdff6g29/effcff7g29/e6f6g26/7ffdff77f7g297/7ff7ffffffff7ff7g10/67efffff7",
  "g31/7ff7fffff6g20/7f6f7g74/dfc6ffddffffffeg22/7g23/dd7fff6e6ffdffeg20/dccffff7g10/cfff",
  "ffccfeeg23/effcg10/ceffffceffeffcfffff7g20/effff7fff6f6efcg30/7g43/7g12/7ff7g14/7g23/7",
  "ff7g38/7ff7g10/cffffefcfffffffff7g10/effff6ffcfffffffffe6fffffffcffeff4eefff5ffffffe6g",
  "12/eefeeef7f7f7efcg24/cefffffff"]

/-- Packed bitset 56 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask56 : Nat := sunMask% [
  "g159/eeeeeffeg19/efffffefffff7ff7g13/e77g23/efeffffffffeeg56/eg13/eg11/efffeeg48/efffe",
  "g43/7g29/7g284/7g35/7g27/7g41/7g10/7g10/eg30/eg59/effffeg20/eg19/7g11/6ffffffff6ffffff",
  "ff6g35/7g100/efeffffeeffeg26/eg38/eg23/eeeg22/efeg31/eg19/efeg29/6g33/eg447/efffffffff",
  "efeg51/eg35/efeg24/eg27/efffeg13/efffffefefffffefeg13/eg68/eg303/eg98/eg43/6feg39/efef",
  "fe7g16/eg62/eg172/effeffffffffefff77fff6g28/77ff7ff7g22/777fffffffeeg23/eg159/77g10/7g",
  "17/6g35/7g29/effeg26/7g306/7g11/7g15/eg37/7g111/7g63/efefffffeg21/eg16/efffffeffeeg47/",
  "eg41/efeg74/7g12/7g17/7g23/7g41/7g13/effffeg27/7ffeg24/7fefff7g21/effeg35/efffffff"]

/-- Packed bitset 57 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask57 : Nat := sunMask% [
  "g157/efcceeeffef77ff5ffffddfffffffeg11/7ff5dfeffcdfffffff77g23/efeffffffffeeg29/7g19/c",
  "feg15/dffefffffffeg25/dg28/cffefffeg28/cg14/7ffffffffddfffffff7fffdffff7ff7g92/dfffffd",
  "dg164/eg20/dfeg20/ddfffffffefffeg26/eg12/eg19/dffffeeg21/effeg42/efedg44/eg25/eg19/7g1",
  "1/6ffffffffefffefffff6g94/6g39/eefeffffffffeg13/dfffeedfffeffffffdg34/effeg15/dffffecc",
  "g14/eefffffeefeg26/eg17/ecffffeffffffdg25/6g27/dffffeeg23/dg59/dg23/5g347/ecefeg38/dff",
  "fffffffeg31/dffefeeefeg24/eeeg25/eeffefffffdfffffdf6fffffefeg18/effefeg66/eg303/efffff",
  "ffdg17/ddg22/5g17/5g23/ddffeffeg43/6fef7g17/dg15/efffffffff7fffffffeg13/7g57/ef4g170/e",
  "ffef77ff5ffffff77g25/eddfffff7ff7ff7g22/767fffffffeeg23/edg159/7g10/7fffff7ffffffffdff",
  "6g35/7g29/eefeg26/7ffdff7g300/7g11/7g13/6feg37/7g31/eg79/7g33/7g23/ddfffffeefffffeg22/",
  "cffff7g10/efffffecffeg43/eeffeg29/effffffffeffefeg74/7g12/7g17/7g23/7ff7g38/7ff7g10/ef",
  "fffefcfffffffff7g15/6ffeg18/cffffffeffff5g21/effeg34/cefffffff"]

/-- Packed bitset 58 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask58 : Nat := sunMask% [
  "g157/6ff6eg15/ddfffffffeg11/6ff5dffffddfffffff77ffffffff7g14/eg10/eeg202/7g11/7fffffff",
  "fdg83/dfffffdg185/ddg10/dg11/ddg71/dg30/eg27/dg37/eg29/eg40/7g23/7g10/dg12/effffdg11/d",
  "g23/dg36/eg61/7ff7cfffffdg10/dg37/eg15/dfffffd6f7ff7g19/eg83/6g87/dg29/dg23/5f7g347/eg",
  "65/eg19/efffefefffeg54/7fffffffffdf7fffffeffdffffffffeffdg20/7g410/5g17/5g23/ddg49/eg4",
  "7/6g21/7fffff6g53/eg175/77ff7ffefff77g26/ddfffff7ff7ff7f7fffeg17/77fffffffeg25/dg591/7",
  "ff7g22/77ffffff7g31/7ff7fffff6g102/7g57/ddffffffefffffeg21/dfffff7g98/eg11/eg76/7g12/7",
  "ff7g14/7g23/7ff7g38/7ff7g15/eg40/eefffffffdffffffeffffdfffffffeg12/eeffeg34/defffffff"]

/-- Packed bitset 59 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask59 : Nat := sunMask% [
  "g151/7fffff6f54effffff7fff7ff7fd57fffff7g12/6ff4576ffcd7ffffff77ffffffff7f67ff76ffffff",
  "eefcfeffffffeefefff7ff5g16/6g162/7ffffd5fffffff7fff7fffffff7fffdg31/7fffffffff7f7fff5g",
  "25/7fff5g10/ddffffd5g164/efceg16/ddfffffdg13/efeccg11/cffffdg21/effeffffffffeedffefffd",
  "fffffffeefcdfffeeeg24/eg15/cfeg18/efefffefeeg14/effffeg23/eeffdfeg12/efffffffecg18/7g2",
  "0/efffeffff77g16/effffcg11/dfff7ff66g13/6fcfff7fffffffdffffff76fffffffefcefffff6g17/7f",
  "ffffcg15/eefeg18/7ff74fffeedfffefff7ff57fffffff7fffdeg12/7ff7ffffeefeg15/cffffe44f7ff7",
  "7fffffffffeffffffcfeg23/7g12/effc4fefecdfffeffffffdffe7ff66g12/e7fe66ffffffefeefef7fff",
  "6fffffffffccfffec4g14/7fffffff5f7g47/7fffffffffdg21/7f5f7f7f7f7g21/dg317/7f7g36/eefeff",
  "fffff7ffefff77f7ffeffffeg12/66fef666f7feeeeefe77fff6fffffffefeff7fe6ff77f7ffffffffeeef",
  "fffefdcfffffff7fffffffffdf7g17/e7edcfffffffffefffffffff77effff7g10/eefdcf77f7fffffffff",
  "7ffdfffffffeeffef7ff7g302/eefffffff5dg14/eg22/6ff5g12/dffff5ffefffffffffdffffffffefdcg",
  "25/efffcg19/efef7g43/6fffffefeg13/7fffefef7g11/6fff4g17/7g15/ef4g175/7fff7ff7ff777fff7",
  "g19/7ffdd7ffff7fffff7f77fff776ff5g11/777ff7f7feffffffffdg10/deffffdg591/7ff7g20/ef676g",
  "29/7ffff7ff7ff7fffff6ff6ff7g16/7f6g19/efeg54/d7g40/effeffdg10/ddfffffeefffefeg22/cffff",
  "7g10/effffffcg38/efeeffefecffffeg15/eg11/effcffffffffefeeg42/7g22/ddfffff57g12/7ff55f7",
  "ffff7ffffff7fff7ffffff7ffffdfffffff7ff55f7ff7g12/dg10/ddfffffff7ff7g10/ef7ffefcg12/7ff",
  "6fffe7ffff7g12/e6ff67effcf7ffef4ffff57f67ff66f7ff57ffffffeefeeeg12/77ff7g25/"]

/-- Packed bitset 60 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask60 : Nat := sunMask% [
  "g157/efdcfffffff7fff7ff7fd5g19/7ff5d7effcdfffffff77g23/efeffffffffeeg188/7ffffddffffff",
  "f7fff7fffffff7g35/7g41/7g14/dfffffd5g164/eg19/dg23/dg39/eg12/efffeg19/eeg116/eg25/eg19",
  "/7g20/efffffffff7g21/cg11/dg21/efdfff7g32/6g39/eeg24/dfffeedfffeffffffd7g33/eg18/dffff",
  "ec4g15/effffffeg46/ecffffeffffffdg21/7fff7g17/7fffffffffdffffecg15/7fffffffdg59/dg21/7",
  "f5f7g398/eg28/effffeeffffeeeg23/eeg21/efdcg17/df7g31/eg34/7f7g333/efffffffdg41/5g17/5g",
  "23/ddg49/efef7g43/7fffffefeg13/7g19/7fff5g33/ef4g175/7fff7ffffff77g26/dffffff7fffff7g2",
  "3/77fffffffeg25/dg594/7g22/67g38/7ff7g28/7f7g77/7g57/ddfffffeg29/cffff7g10/effffffcg46",
  "/eeg32/eg11/efeg66/ddg19/7ff5dg13/7g23/7ff5dg28/dffffffff7ff7g10/ef7ffefcg12/7fffffff7",
  "ffff7g21/cffffef4ffff57g19/eefeeg13/77g28/"]

/-- Packed bitset 61 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask61 : Nat := sunMask% [
  "g151/7fffff6fd4fffffff7fff7ffffddffffff7g12/6ff457fffddfffffff77g34/eefefff7g19/6g167/",
  "d5fffffff7g11/7fffdg31/7g41/7g14/dfffffd5g164/efcg38/efecg17/dg33/eefffeg14/dffffeeg16",
  "2/7g20/eg26/effffdg11/dg27/7g15/7fffffffffdffffff6g17/7fffffdg15/eeg24/4fffffdg10/d7g3",
  "3/eeg17/dffffec4g15/effffffeg48/dfffeg46/7g14/dfffff5g14/7fffffffff7g431/7g50/effffff7",
  "g26/76f7ffeffeff77fff7g15/6ff7g11/eefffffefdcfffffff7fffffffffdf7g65/77f7g29/7g303/eff",
  "fffffdg41/5g17/5g76/ef7g43/7g21/7g245/777fff7g29/7fffff7g28/7f7feg25/dg594/7g20/ef7f7g",
  "37/7ff7g28/7f7g76/d7g64/effffeg29/7g17/cg40/eefffffdffffeg39/efeeg42/7g22/ddfffff5g13/",
  "7ff57g13/7fff7g25/7ff7g23/dffffffff7ff7g146/"]

/-- Packed bitset 62 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask62 : Nat := sunMask% [
  "g157/6ffeeffffff7ffffffffddg19/6ff7f7fffddfffffff77g23/efdffffffffeeg188/7g13/7fff7fff",
  "ffff7fffdg73/7fff5g10/dfffffd7g184/ddg22/ddg16/dg35/dffffffdg11/dg167/7g47/effffdg11/d",
  "fffffff6g15/dg36/6g61/7ff7cfffffdg10/57g36/eg15/dfffffd6f7ff77g18/eg65/eg13/7fffeg49/7",
  "g67/dg21/7f5f7g384/eg23/effffeg12/eefffeeefffeeefffefffffeg48/7fffffffffdf7g17/effdg20",
  "/7g20/ddg17/dg370/5g12/dffff5g23/ddg49/eg47/6g21/7fffffeg13/7fff5g17/7g17/6g175/7fff7f",
  "fffff77fff7g22/dffffff7fffff7f7g21/77fffffffeg19/dfffffdg591/7ff7g22/7g39/7ff7fffff6g2",
  "4/6g76/d7g40/eg16/ddfffffeffffffeg22/effff7g56/eg41/eg11/eg68/ddfffffd7g12/7ff5dg13/7g",
  "23/7ff7dg17/dg10/dffffffff7ff7g15/eg17/eg22/eefffffffdffffffcffffdffefffeg13/eeffeg43/"]

/-- Packed bitset 63 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask63 : Nat := sunMask% [
  "g151/7fffff6f7efffffff7ffffffffddffffff7g12/eff6f77ffddfffffff77g35/efefff7ffdg16/eg16",
  "2/7g13/7fff7fffffff7fffdg31/7g15/dg25/7fffdg10/ddffffd7g166/eeg23/dg15/eccg16/dg34/eff",
  "fffffdg10/cdfffeeeg161/7g47/effffdg11/dg54/efffff6g17/7fffffeg15/eeg24/cfffffdg10/57g1",
  "1/dg21/eeg17/cffffec6ffff77fffffffffeffffffeg41/effffffdfffeg10/7g30/eefff7g13/ecffffe",
  "6g14/7g57/7g37/7fff7g339/7g52/efff7ff7ffeg23/76fffffffeff77fff7fffffffefeff7ffeg32/7ff",
  "fffffffdf7g41/77g35/7ffdg13/7g305/eefffffff7g15/eg22/eff7g12/dffff7g12/dg37/efffeg19/e",
  "feg45/eg21/7fffeg241/777fff7g29/7fffff7f77fffffeffdg20/eg19/dfffffdg591/7ff7g20/ef7g31",
  "/7fffffff7g11/eg21/7g21/eg55/7g64/eg34/7g10/eg47/eeg52/eeg65/ddfffffd7g15/5df7ffff7fff",
  "fff7g45/dg10/dg158/"]

/-- Packed bitset 64 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask64 : Nat := sunMask% [
  "f91ffdf82ffff8ff0dff0f9dff2f2ff80f0dfa0f1dg13/84ffdf91f1dfcff4ff8ff0df80ffffcff4df80f3",
  "df88f9ff80f0dfa2faff83f0dfc4f4df80f0df81f3dg13/666ff66676f7666776f6667f66767666677g12/",
  "6666f7777f77f6666f76e767f666ff77f777666677eeeeff666f676e76ef66666f677f6766666ff6666766",
  "6g148/119f191391f5008051608112f2e3ff00aa520f815g12/99d9991f1f91f64e4f3f890f0008ff54fcf",
  "50f48118a9f8f000f01002c8d002841232a23f00801100821g150/911ff9ffffff80f0fb3200f9fffffff3",
  "33ff8a88fdg12/0040f9111ff9f5f4ff33bbfb0080ff5cf4ff0410f90404fd008ff9008fff4444fd0040fd",
  "0408f9100ffb4445g153/0f00ff8f101f6f455fff2a3f8ff8df0f115g13/4f025f1fd11f4f46ff0f101f0f",
  "0fffffffff0f0f1f0f405f1ff11fffffff0f001f0f001f0f009f8f02ff0f009bf11f18f200f0f0001fffff",
  "f2f2223ffaa8d8f8f9dg12/0f4f011f1d91ff5c4f1f81291ff5ff5ff4450f10590ff4054f4f450f26f5fff",
  "fff0f22010f0c011f0025ffffff9191f180a00f1280011280117ff33ff09f150090f5g12/40c4ff1f9d11f",
  "fcccf1081011191ffffffff00841f62a627008f01308c85808001f88001008001109821888889f5d5f5a12",
  "24f3111513600592f226ff00247aa0055g12/20f0413f3f73ff444f308151ecfcffffffff2000512084453",
  "18f453115d7ffffff2f0041220041ffffff22236bffffffcf200fcf0f015f00f16f2227ff01074f02f5g14",
  "/61015f1d5fff555f5f81095f41ff5ffc454f0011cf0f054f0f05fff4c54f44456fa223ff0f0fdf88abcf8",
  "88f9f13ff8f628f0f020f1f021f2f262fff4f0f0f021g13/0ff20fff1fffffd75f1f830f8ffaff7ff66f0f",
  "221f1f061f1f1fff0f068f6f222f0f024f0f420f1f023f1f1b1fb333f380210f1f11151201d92ff323f0f1",
  "05322337g25/4454f54c5cf0881ff54f545222b73800705120f010f05850001010f810906010f9001214f6",
  "54df111f98c21cf0401091a019b2f232bf0010d00011dg19/33f3bg12/33a3fff5f55d5241398f8d8d111f",
  "191115fdf1111902f10f0f01f910012922232bf151f1f4664ff000f1f23633ff6667f0f085f14215g13/04",
  "029ff1d31f4444ff08101f110fff5f445ff2233f00e15ffff01f005a5f00f81f00045fffffff00f25fffff",
  "fbff3ffaff22f2ff23f3ff23f2ff32ffff62ffffag14/2ff22g10/66f3ff32f2fffff7ffe6ffff23f2ff66",
  "f2fff2fffffff6ff66ffff22fffffff3ff2af3ff3ff9111ffc4e5ff8101ff1201fffffffff801ff0001g14",
  "/0f41ff1f1dfff445ff1091ff0001fff5fdff4645ff4007ffffffff0005ffd999ffffffff0001fff001ff1",
  "111g148/91f1ff20ffff00f1ff2f33ff26a3ffffffff0f1g15/4001ff9dfffff56fff8121ff00fffff445f",
  "f0811ff8f05ff0ff1ff4c85ffffffff0001ff0001ff0221ff08099113f980302f0f50053232b36f7667f33",
  "22720101g13/005021111f11f6f66f1091091f11ff54f44d001111327627081f05f01f8588988900902108",
  "54011010f3f01109d1ffff913f1f113f9f133f1ffffffff13f1f113f9g13/1f7f1f113f1fffffff11bf9f5",
  "57ffff5ff5f113f5f113f1f133fff313fffffffff7f3f1f593f1f913f3f113f1g145/df55ffcf64ff4f44f",
  "f5f44ff7f77fffff5ff4f44g14/6f44g10/44ff5fc5ff4f44ffdffcff4f46ff4f44ff4f4fff6ff6ff4f64f",
  "f7f44ff4f46ff5f44ff4f4fff99bbf988ab8fc88a899a8abdafaaabf88a8d8fca9dg18/999f9fffffff988",
  "b89888affdcfedd888a9f888e8d8c8f89cccecd888a89988a898afa9999afa9c8caf9f333f3f2222ffffff",
  "ff22f33fffffff22337faaebg20/33f33f6666ff2a323faa2fff6f667f222b3f22e27ff2f23f226e7ff777",
  "7f22223f22223f2f223fffffff999f980208ffffffff200f1af2a23ffffff800f15g18/b71f11f4444f908",
  "f81f200ffd4f44d8000118004058f0f0fa326ef804101805f01880011951131800009999bf980a00f808f0",
  "1ff80f1fff777f08ff58f8015g12/90c00d999d99f4cc4f94830180a0ffd4fc45c4c555cccccd808ff1a28",
  "48f80a0f98f800f8080019080a1a2f22b9f11f18f220fffffff1f08b1ffffffff888d9f111g19/1fff11ff",
  "ff4f3ff323ff00ffdff465cffcdd0f0c0f0f0ff1afaeaf4f80010f00850f080fffffff1f15f9g144/"]

/-- Packed bitset 65 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask65 : Nat := sunMask% [
  "f91ffdf82ffff8ff0dff0f1dff2f2ff80f0df80f1dg13/84ffdf91f1dfcff4ff8ff0df80ffffcff4df80f1",
  "df88f9ff80f0dfa2faff80f0dfc4f4df80f0df80f3dg12/e666ff66666f7666776f6667f66667666677g12",
  "/6666f7777f77f6666f76e767f666ff77f777666677eeeeff666f676666ef666667666f6766666f7666676",
  "66g148/119f191391f0008011208112f2a2ff0080500f815g12/99d9991f1f11f44c4f1f890f0008ff54fc",
  "f50f0811888f8f000f01000c85000801222a23f00801100821g150/911ff9ffffff00f0f91200f9fffffff",
  "333ff8888fdg12/0040f9111ff9f4f4ff33b3fb0000ff54f4ff0000f90004fd000ff9000fff4444fd0000f",
  "90000f9100ff94444g153/0f00ff0f001f6f455fff223f8ff8df0f015g13/0f001f1fd11f4f44ff0f101f0",
  "f0fffffffff0f0f1f0f405f1ff11fffffff0f001f0f001f0f001f0f02ff0f0099f11f18f200f0f0001ffff",
  "ff2f2223ff888d8f8f9dg12/0f4f011f1d11ff444f1f81011ff1ff5ff4450f00110ff4054f4f450f04f5ff",
  "ffff0f00010f00011f0021ffffff9191f180a00f0080011280113ff33ff08f050080f5g12/00c0ff1f9d11",
  "ffcccf1081011191ffffffff00801f22a627008f01008485008001f08001008001108021888889f555f5a0",
  "204f3111513200512f226ff00045200055g12/20f0413f3f73ff444f308141ecfcffffffff200051200445",
  "200f413115d5ffffff2f0041200041ffffff22226bffffffcf200f4f0f015f00f16f2223ff00054f00f5g1",
  "4/40015f1d1fff555f5f81014f00ff5ff4454f00114f0f054f0f01fff4c54f44456f2223ff0f0fdf88a9cf",
  "888f9f13ff8f220f0f020f1f021f2f222fff0f0f0f021g13/0ff20fff1fffff575f1f830f8ffaff7ff66f0",
  "f021f0f061f1f1fff0f068f2f222f0f020f0f020f1f023f1f131fb333f380210f1f11111201112ff323f0f",
  "105222337g25/4454f54c54f0001ff54f545222333000505000f010f05850001010f010100010f1001214f",
  "454df111f980210f0001091201192f232bf0010d00011dg19/33f3bg12/2223fff5f55d0001198f8d8d111",
  "f191115fdf1111900f10f0f01f910012922232bf111f1f4644ff000f1f22233ff6667f0f005f00015g13/0",
  "4001ff1d11f4444ff08101f000fff4f445ff2233f00415ffff01f00485f00f01f00001fffffff00f21ffff",
  "ffbff3ffaff22f2ff22f3ff23f2ff22ffff22ffff2g14/2ff22g10/66f3ff32f2fffff7ff66ffff23f2ff6",
  "2f2fff2fffffff6ff66ffff22fffffff3ff22f3ff3ff9111ffc465ff0001ff1201fffffffff001ff0001g1",
  "4/0f41ff1f1dfff445ff1081ff0001fff5f5ff4445ff0005ffffffff0005ff9999ffffffff0001fff001ff",
  "1111g148/11f1ff20ffff00f1ff2f33ff2223ffffffff0f1g15/4001ff1dfffff44fff8101ff00fffff445",
  "ff0011ff0f05ff0ff1ff0485ffffffff0001ff0001ff0021ff00099111f180300f0f10013232336f7667f2",
  "322700101g13/005001111d11f6766f1091011f11ff54f445001011223627001f01f01f858898890010010",
  "010011010f1f0100991ffff913f1f113f1f133f1ffffffff13f1f113f1g13/1f7f1f113f1fffffff11bf1f",
  "557ffff5ff5f113f1f113f1f113fff113fffffffff1f3f1f113f1f113f3f113f1g145/df55ffcf64ff4f44",
  "ff5f44ff7f77fffff5ff4f44g14/4f44g10/44ff5fc5ff4f44ff5ff4ff4f44ff4f44ff4f4fff6ff6ff4f44",
  "ff4f44ff4f44ff5f44ff4f4fff999bf988aa8f888a899a8a99afaaabf88a8d8f8a9dg18/999f9fffffff98",
  "8b89888affdcfecd888a9f888e8d888f89cccecd888a89888a8988fa99988fa9888af9f333f3f2222fffff",
  "fff22f33fffffff22227faaabg20/33f33f6666ff2a323f222fff6f667f22233f22627ff2f23f226a7ff77",
  "77f22223f22223f2f223fffffff999f980200ffffffff200f1af2223ffffff800f15g18/911d11f4444f90",
  "8f01f000ffd4f4458000118004058f0f0fa226a7800001800f018000119111318000099999f980a00f808f",
  "01ff80f1fff777f08ff58f8015g12/80c001999d99f4c44f9081018080ffd4f445c4c455cccccd808ff180",
  "848f8080f18f800f808001908021a2f22b9f11f18f200fffffff1f0011ffffffff888d1f111g19/1fff11f",
  "fff4f3ff323ff00ff5ff445cffcdd0f040f0f0ff1afaeaf0f00010f00010f000fffffff1f11f9g144/"]

/-- Packed bitset 66 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask66 : Nat := sunMask% [
  "g16/4fffdfdfffffeffdff4fffff7g15/dffffddf5ffdff4ffdff6g14/ddf7ffddfdfffdf4ffffffffdffc",
  "ffdffcffdffffffdf7g15/eefff6ffef76e6776fe66ff7fffffffe77g12/6fe6f77fff77fee66ffeffeg14",
  "/7ff7fffffffffef67eefeffe6f6ff67ff6f77ff7ff6e667g156/dffdfffcfc5f5ece5f7ffffffcceff7ff",
  "c5g13/dfdddf5fdffffefe7f7fff7g13/dfcfdfffffffdcdfdfdffcff5dfcdffffffffdfd5ffefe7g589/c",
  "fec6ffffcc7fffffffffeefffeedfcfdfdg13/cfcfe7dfdddfffdc4fdffd7g13/cfff5feffe67cfcf4fffe",
  "effffffffcfff4fdffd5fffcc67g14/ec6ffff4f75fc657ffffffffdfdf4fd4f7g18/5fddd7ffcccfdfffe",
  "g15/cf5f6ff6674fff4ffffcffdff5dffff77f5ff5f7fffd7fcfffeg11/7ff5ff57ffffff6fff6fffffcfe",
  "fff57g12/6fff4f7fff77ffffcg19/ecffdf65ff47f5ff4g13/7fff5fffffdfffffff66g10/dffe6fffff6",
  "f5ff7g12/4f4g32/77fdffd7g13/6fff5fefffcfcfff4fffffff4ff4cf6ff76g13/cffcefffffffffeeeff",
  "ffe5fffce7fffee6fffcf4g22/e4fffffffffdf5fffff6g15/ef5ffffe7g23/4fffffdfffce7g13/cg10/7",
  "57cg15/7ffff7g25/ccfffd4g16/66efffe6dff756cff7cfcfffffffff5g12/ccfff5g11/cffdfff4f5dff",
  "effffeff7ffffffdf4ff5dg49/56ffffefffdf57ffdffffffff5f5df46f5df5ff5fff4f5ff76f7g10/ee6f",
  "fff4f7fff677ffe76ffffec7ffff57g15/46ffffd7fffec4ffff5e7g14/ef7g11/47ffedffffffcfffe54f",
  "ffffffffefeg13/effffffffe7f7ff6ffefffeffff66ffffeg14/6ff66g10/efffff76g17/7f6ff66g13/6",
  "ff6effff76g10/6ff7ff7ffffffffdfeffff5f7ff57e7fffffffffccfffcfdg15/4fc7ffdfdffffccfff55",
  "f7g21/4dg27/5g11/57d7g296/cffceffffccffffeg11/6676ff47g28/e7f5ff76g13/4fffdf7ff6675fff",
  "57ffffffcffccf4ff57f5ff777fffcg302/effffffff4ff7fe6ff7ff7fffff7ff7ff7g28/eg21/cfffff6f",
  "f4ff7fffffeffeff4ff6ff7fe7ff5fffffffe4ff4feg297/cffefffffffff6f6f7effeffffffffcffff7g2",
  "3/7fdf5fff4fff7g12/c4fffff5f5f7ffffffeffeffc4f5g11/7f7ffffffcff4ffffffffdffcefffffdg15",
  "/cfffcffcg14/dfccffdfdddfffcccfffffeg13/cfefdfefdccfffffffefccffcffcffefedcfdffddfffcc",
  "ffeffeg10/ee6g21/ceffdfd55g19/dfffd7ffffff7ff767g12/dfffdf7fdc4f5ffff7ffeeff7ff4ef5fef",
  "cf5ffd5fffffff5ff5g146/"]

/-- Packed bitset 67 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask67 : Nat := sunMask% [
  "g157/effef76f677effe6ff7fffffffff7g12/7ff7f7g48/eeffffe6ffff67g182/7fffff7g49/7fff7g37",
  "/7g15/7g599/7ffffff7fffffffffefffffeg25/7g16/7g13/eg11/efff7g13/efffffffff7ffffeg16/ef",
  "7ffffef7fff677g12/7ff6g56/7ff667efff6g10/7ffffffff7ff7ffffffffefffeg18/7g10/eg62/effff",
  "f7ffe7g37/6g163/e7ffffeffffee6fffef7g23/7g17/7g15/eg31/efffffffffeeg14/eg11/77g16/7g53",
  "/eeefffe6fff7f6ffffefeg22/eefff7g11/eg12/effffeg11/7ff7g56/effffff7g16/66ffff7ff7fff6f",
  "7g304/effff7fffff7f7g10/eg40/7f7g21/6g43/7g306/eg17/777g35/7fff7g19/7fff67ffff77g12/7f",
  "ffff7fff7g307/effffffffeff7ff6g14/7ff7g50/effffffffeffffffffefffff6fffff7g13/eeffefeg4",
  "45/eg79/efefffeg11/efffffefffffefffeg10/eg18/7g28/7g32/7ff777g18/7fff7g13/7ff7ff7fffff",
  "7fff7fffffff7ff7g146/"]

/-- Packed bitset 68 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask68 : Nat := sunMask% [
  "g20/dg35/dfffffdg41/dg52/6ffeffffeffffff7g11/77g12/eff6f7g10/7g37/eefeffe6g19/67g157/d",
  "ffffffffd5g19/7ffddg31/7fff7g31/dfffff5g14/d5fffff7g589/dfff7ffffec7g14/eeffdfdfdg17/e",
  "7dfdfdfffddffdffd7g25/dfdf5fffeeg14/dffd5fffcc6g15/ef7ffffff7ffdf57ffffffffdfdf5fdff7g",
  "18/dfdfdfffcg45/dg16/7ffff7g23/d7g22/dg29/cg20/eg11/7g35/eg298/cg11/5fdg15/7g31/eg21/e",
  "eefffffffff57dfffcg29/5g11/effffff6fddg17/df7fffdg61/77ffdg28/7g302/dfefffffffff7ff7g1",
  "0/cfffdfdg15/efe7g10/cffffff7g50/5g320/dcffffeg12/777ffd7g29/7f5fff7g25/7fff57ffffffdg",
  "11/5ff777fffcg734/cg14/eg14/dg32/dfff7g16/eg17/effeffc6g22/dff6g58/cfffdfddffffcdg20/e",
  "feg15/efceffcg19/dcg18/7g21/dfffffdd5g31/7ff77g25/7g23/7ffd5fffffff7ff5g146/"]

/-- Packed bitset 69 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask69 : Nat := sunMask% [
  "g20/dg71/dg11/dg29/dg303/dffdfffdfd5f5fdf5g13/7ffd5g35/7g15/dfdg13/dffdff5ffddffffffff",
  "dfd7g595/dffcefffffc7fffffffffefffffeffdfffdg18/7dffddg10/dg18/dfffffffdfffdffffeg14/d",
  "ffdfffffcg16/ef7ffffff7ffcf57ffffffffdfdfdfdff7g18/5fdfd7g28/7g19/dfffdg12/7g40/eg36/7",
  "g25/cffdg11/dg43/dg11/5ff7g12/4f5g39/7g13/7fff5g43/dfffeg151/cg10/75fcg15/7g36/dg16/7e",
  "efffffffff5fdff7g26/dfff5g11/effdfffcf5ffffffffeff7ffffffff7ff7g51/eg10/5g32/7ff7ef7g1",
  "1/e6ffff4fffff67fffffeffffecg22/66fffff7g29/7g16/dffffffcg41/7ffffeg11/66g22/66g35/7g2",
  "2/eeg16/6fffff7ffffffffdffffffdffff7ff7fffffffffeffffdfdg15/efe7g17/7g50/5g11/5fd7g305",
  "/dcffffeg11/767fffdg50/7fffdfffffff7fff57ffffffdffcdfffffff5ff77ffffcg311/7ffffeeg11/7",
  "ff7ff7g71/eff5ffeg16/e6ff4feg297/cffeg11/effeg11/dg28/7g25/eg19/efffefdg11/7ffffffffdf",
  "fcg11/eg46/eeg34/eg18/cffdffcg16/ccg18/7g21/deffdfd55g19/dffff7fffffffff77g17/dfffffff",
  "5ffff7fffffffffcefffffff5ffd7g157/"]

/-- Packed bitset 70 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask70 : Nat := sunMask% [
  "f9g15/dfffffdffbfffffbg40/bfffdg13/9bffff9fffff9fffdffbg10/dfffff9bffdfdbg298/99fffdfb",
  "dffffbfffdfdg10/b9fffbffdbg19/bf9g13/bg13/9fdfbg13/9ffdbg14/99dfffbbg590/b9ffdbfbffff9",
  "g11/bffffff9fffbdg33/dbg13/9fffffffffbdfffffd9ffffdg12/9ffdbg158/dffffbg17/bg11/bg23/b",
  "ffffbg24/b9fffff9fffffffffdg12/bffffbbffffdfffffffbfffbffffffdfbfbfdf9ffbdfdfffffbffff",
  "fffbfdg23/df9dg11/dbg15/9fbfffffbfffdfffffffffdfddfffffffbffffffff9dfbdf9fbfffbg11/bff",
  "fffdg11/dfbg27/9g29/bfbfffffffffbg13/bfffffffffdfbfffffffffbfbfffffffdg11/dfdg80/dffdf",
  "fdffdffdffffffdg12/ddffddffffdfffffffffdfffdfdffdg17/bg66/9g25/dfffbg15/bfffffffffdfbg",
  "16/bg28/dbbfffffffffdg24/bg10/dbfffffbffffdg26/bfffffbg11/bfffffffffbg59/bg11/bg37/bbf",
  "fffdfffffdddfffdg19/9g21/9f9g34/dg18/dfffffffff9ffffff99fffd9bg149/bffbffbdffffbff9fff",
  "fffffbffbg10/bg36/dg14/bfbfffffbfffbffdfffdbdg14/bdbbffbff9ffbdb9bfbffbdffdff9ffdg16/b",
  "fbfbfbdbg34/dbdg12/dfbfbg12/dffbfbd9ffdff9ffdfb9ffdbfffbdfbffbfb9g432/99fffb9g11/dfdff",
  "dffffffff9fbdffdfbdg18/9f9g10/9ffbdg12/b99fbffbffbffd9fb9dfdffdg12/9bffbdfbbffbd9dff9g",
  "288/9f9ffb9ffdffdfdff9g18/9f9ffdg48/dfdffffffdfdffdffdbffdff9ffdffbffdg10/9df9fffffb9f",
  "9ffb9fbg23/9fff9fddbg19/dfffbbg10/bg13/dffffffffdffff9ffbffffffdfddbf9ffdff9f9dbffffff",
  "fdf9dfbg144/"]

/-- Packed bitset 71 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask71 : Nat := sunMask% [
  "g17/dfffffdffbfffffbg40/bfffdg13/dbg14/dffbg16/9bffdffbg303/dfbdg10/dg11/9fffbffdg54/b",
  "g13/9ffdbg15/bdg596/dfffbffffff9g11/bffffffbfffbdg33/dg37/dg12/9ffdbg254/9fffffffffdg1",
  "7/bfffffdfffffffbg10/dg11/dg17/dg38/dg38/dg23/dg25/dg11/dfbg59/bg23/bg11/bg11/bfffffff",
  "dg11/dg82/dfffffdfffffdg19/dffffdg14/dfffdfdffdg17/bg66/9g25/dfffbg25/dfbg57/dg35/dg11",
  "/dg26/bg17/bg69/bg62/dg83/dg28/bffffffbbffff9g157/dfffffffdg59/dg29/dfffdfdg23/dg15/df",
  "ffffdg23/dg37/dg29/dfffffdffffffbffdg11/dfbg876/9ffdfffffff9g18/9ffffdg59/dffffffbffdf",
  "f9ffffffffdg10/9ff9g12/bfbg23/9fff9ffdbg58/dfffffffbg10/bf9fffffdffdffffffffdfbdg146/"]

/-- Packed bitset 72 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask72 : Nat := sunMask% [
  "f9g15/dfffffdffbfffffbg40/bfffdg13/dbg10/9fffdffbg10/dfffffdfffdfdbg315/dg17/bffdg54/b",
  "g13/dffdbg612/bg23/bffffffbfffbg34/dg31/dbffffdg12/bffdbg181/bg11/bg60/9fffffffffdg17/",
  "bfffffdfffffffbg16/dfffffdg17/dg23/dffdg71/dg28/dg11/dg85/bg11/bg11/bg102/dg31/dfffdg1",
  "9/dfdffdg84/9g25/dfffbg25/dfbg45/dg47/dg11/dg32/bg21/bg59/bg11/bg38/bg10/dg47/dg36/dg1",
  "8/dfffffffffdfffffffbffff9g150/bg14/bffffffffbffbg47/dg14/bg14/dfffffdg14/bffbfffffdg5",
  "82/b9g18/dffdffffffffdfffffffbdg31/9fffdg13/bg12/bfffffdffdg12/bffffffbbffff9g304/dfff",
  "f9g18/9ffffdg50/dg11/dffdbffdff9fffffbffdg10/dff9ffffff9f9ffbg26/9fffdffdg20/dg43/9ffb",
  "ffffffdfffbf9fffffdfddbg10/dg146/"]

/-- Packed bitset 73 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask73 : Nat := sunMask% [
  "g17/dfffffdg67/9g29/dfffff9fffdg306/dfbdffffffffdfdg10/b9fffbffdg36/bg13/bfffbg13/9ffd",
  "g15/99dg596/dfffbffffffdg11/bffffff9fffbdg33/dbg13/dg17/bg17/bffdbg222/bg25/9g15/dg31/",
  "bg10/dg11/dg17/dg101/dg155/dg11/dg94/dffffffdg16/ddffffdfffffffffdfffdfdffdg84/dg55/dg",
  "18/bg28/dg47/dffffffbffffdg26/bg27/bg59/bg11/bg43/dffffffdg24/9g21/9f9g63/9fffffffbfff",
  "dbbg156/dg30/bg53/bg12/dfffffdg15/dbg22/dfffffdg16/bfbffffdg67/dffbffffffdfffffdffbffd",
  "bfffbffbg876/9g10/9g18/9f9ffdg48/dg17/bffdff9ffdfffffdg10/9df9fffffbffffffbfbg23/9fffd",
  "fddg20/dfffbbg10/bg40/dbfdffdffdfddg158/"]

/-- Packed bitset 74 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask74 : Nat := sunMask% [
  "fdg15/dfffffdg49/bfffdg13/dg11/bg17/dfffff9fffdfdg299/d9fffffbfffffffffdfdg10/b9fffbff",
  "dg36/bg17/bg13/dffdg15/99dfffbbg590/bbfffbg18/bffffffbfffbdg33/dbg31/9ffffdg12/bffdbg1",
  "58/dg34/bg23/bffffbg25/bg15/dg18/bg12/bg22/dfdg15/dg55/dg11/dg29/ddg265/dffffffdg12/df",
  "ffdg21/dffdg114/bg25/dg18/bg28/dg47/dffffffbffffdg26/bg27/bg59/bg11/bg37/bbg36/bg21/9f",
  "9g53/dfffffffff9ffffffb9ffff9bg149/bfffffbffffffffbffffffffbffbg10/bg36/dg14/bfbffffff",
  "fffbffdfffffdg14/bfbbffbff9g583/9fffbbg13/dffdg16/bdg18/bf9g13/bdg13/9g12/bfbbfffffdg1",
  "2/bbfffdfbbffbg300/bg10/9g18/9fdffdg50/dg18/dff9ffffffffdg10/ddf9ffffff9f9ffbbfbg23/9f",
  "ffdfddg20/dfffbbg10/bg27/dfffffffffdfddbfdffdffdfddg158/"]

/-- Packed bitset 75 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask75 : Nat := sunMask% [
  "g20/dg11/dg23/dfffffdg17/dg23/dg23/dfffffdg306/d7ff5fd5f5f5f5f7f7fffffffff7ffd5g31/7fd",
  "f5ff57fff77ffffff7f7g13/ddfdff5dfddffffffffddddffffd7g164/cfcffffdg15/dg17/efccg11/dg1",
  "4/deg16/dffffffccfffccfcffffffffccdcffffeg162/46ffeff67fff777fff6fffeffeg23/effdg17/dg",
  "11/6g23/4fce7fffffffcffeffff66g13/df757ffff4c7fffffffff6ffffeeeg21/cf475f5dd7ff5dff5fd",
  "57fffffffdfffd77f7f7fffffff7f5f5fffeeg14/dffccfff446g15/eg11/df5fffffffffdfdf5fdg15/ef",
  "cfff5fdfdfffcfcfffffff5fdfffffffff6fff7g15/efffdfffdfffffffffdfffffff6g14/777fff5f5d7f",
  "fffdffffeefff76f7fffddg14/6f4cffffff7ff6dcffdfddffcg23/5ffc7g21/cdg29/cfdfdfffffefffff",
  "cdcfdfdg17/eddfffffffffdfffdfdfdfdfdfffdg26/cg26/cfccdg151/c47ffffffff75f5g15/7f7g29/c",
  "fff55dfff4cdfffffffff666ff7ffffff564ff7dg17/deffffff5fff5f6fffffffffecfdeffff5cfffffff",
  "7ff7ffffffef7ff7g38/77fffff7ffff76g10/77ffdffffffff5fddg16/7g15/5666ff7f6ffff777fff676",
  "ff7f4cfff7g16/7546fff7fffff4dcff5ffdffd5ffff7ffffff7f7g11/4ffdcdfff5g18/cg18/7efffff7f",
  "fff7g11/66g22/66g35/7g11/6g10/eeg16/6effff7ffffffffcce7fffdf7ff7fd7fffffffffeeg21/efe7",
  "g10/cffffff7ff4ccg10/eeg22/dg10/cfdg167/76g10/7f7fff66g10/7f7g15/e76g16/77fff7g11/6f7f",
  "ffffffff6fffffeg18/eefff667g22/5477f7ff7ffffffff7f677f555g15/5577g10/7f57df5f5f5fff56f",
  "f5f767f7fffffffff5ff7fcdfffdcfccfffffffdcdccfffdcg592/7f6fffffffff7f7ffffffffe77f7g26/",
  "7ff7ff7f7ff7fffffefffff6ff7ff77ff7ffffffff7f67g19/efeffffff6g13/cf74eg16/eefffffffdf5f",
  "dg21/dff7ff5ddg13/deffdfee7ff7ffffffcf5fcffffeg14/cedcffffffffdf56dfffffffeeeefffdffff",
  "ffdg34/eccg10/cdfffdg11/effffefeg17/ccffccfcffffffffeeffffffccg16/777fffffffff7g11/ccd",
  "fdf555g19/5ffff7ffffff7ff77fff4fffdfff77eg11/4f6fffffeeffcffcdfffffffcfdcg158/"]

/-- Packed bitset 76 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask76 : Nat := sunMask% [
  "g56/dfffffdg65/dg318/d5fffffff7g11/7fffdg31/7g35/dfffff5fffdfffffffffdddfffff7g449/7g2",
  "0/eg26/eg32/eg44/6g13/dffffffffec7g14/eeg24/c7dfdfd7ffddffdffdg34/eeg14/dffddfffcceg15",
  "/eg23/dfdf5fdg15/efffffdfdfdfffcg25/7g19/dg13/dfffffff7g24/7g47/7g372/cg10/7g18/7g31/c",
  "fffdg18/eefffffffff7ffff7dg41/eefffffff5cfffffff7g11/7ff7g50/7g11/7g15/dg16/7g302/deff",
  "fffff7g15/eg22/eff7g10/dffffff7g50/dg320/deg17/777fd77g29/7fffff7g13/7eg15/7fedfffdeff",
  "dfffffffdfffffffdcg594/7g20/ef7g36/7g35/7g29/6g13/eg29/dfdfdg21/dfffffdddg19/eg20/eg26",
  "/dfd6g58/ceg10/cdg20/efeg17/ccffdg20/dg18/7g21/ceffffd75g19/7ffff7ffffff7fff7g13/eg11/",
  "7fffffffeeffefffdfffffffffddg158/"]

/-- Packed bitset 77 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask77 : Nat := sunMask% [
  "g20/dg83/dg23/dfffffdg306/dfffdfddf5f5fdg13/7ffddg67/dffdff5dfddffffffffddddg595/df7df",
  "fffffc7g15/eeg21/eff7df5dd7g38/5fdg19/dffccfff4cg16/eg11/dg11/dfdfdfdg15/efffff5fdfdg4",
  "9/dfffdfffffffffdg37/dg12/7g29/7g40/dg55/dg15/cfdg101/cg155/cd7ffffffff75f5g15/7f7g34/",
  "dg16/7e6g11/5ff7g26/5fffff7fffffffffecfdfffff5dg19/7ff7g66/dg28/7g16/7eeffff6ffff77g11",
  "/ecfff7g18/6efff7g29/7g17/edg22/eg42/6eg22/eeg59/eg16/6fffff7ffffffffddfffffdffff7ff7f",
  "ffffffffeg22/efe7g68/cg320/dcf7f7ff7ffffffff7fe7fffddg49/7f7g11/7ff7ffffffdffcdg10/ccf",
  "fffcg734/cffeg26/dg28/7g25/eg10/dffffffffeg14/eefeffffffffdffeffffffffefeeg10/dg35/eeg",
  "34/eg17/ccffdffcg16/ccg16/7g23/deffdf55dg19/5ffff7fffffffff7g26/5f7fffffffffdffcffffff",
  "ffcfdcg158/"]

/-- Packed bitset 78 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask78 : Nat := sunMask% [
  "g456/7g11/7fffdg31/7g41/5dfddg10/ddffffdg167/eg38/efecg26/deg23/cefffdcfcfffffffffcfcf",
  "fffeg211/eg58/eeg11/efffffeg13/dffffffffef7g14/eeg24/cfdfffd7ffffffdffdg53/cffffeceg15",
  "/eg25/df5g17/efffffdfffdfffefffffffff5g31/efffdfffdg17/eg24/7g17/7g29/7fffffffdfffffcg",
  "27/7g330/ccfffffffff7g18/7g31/efff5dffffccg28/dg31/efffffffffecfffffff7efffffff7g11/7g",
  "41/7g36/dffdg16/7g302/ccfffffff7g15/eg22/eff7g20/ccg46/eg340/77g41/7ffffffeffdg18/7fcf",
  "ffffcfccffffffffcfccffffcg615/ef7g45/efffffeg41/efeg84/dg14/effdg17/eg34/6dg177/ecdfdf",
  "ffdg19/5ffff7ffffff7fffffffeg23/efffffeeffcfffdfffffffeffcg158/"]

/-- Packed bitset 79 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask79 : Nat := sunMask% [
  "g32/dg29/dg17/dg47/dfffffdg315/5fffdg13/7fffdg35/dg31/dfffff5dfddg10/ddffffdg188/dg73/",
  "cfffdcfcfffffffffcdcg167/4ffffffe7g16/eg23/eg58/ceg11/effff6eg13/dff7fffffff7fffffffff",
  "7fffffeeg23/ef5f5fdg10/7g14/7g13/7g24/cdfff44g16/eg23/dfdfdfdg15/efefff5fffdg13/5fdg29",
  "/efffdfffdfffffffffdg24/7fffff7g16/77f7g43/cg49/cg30/efdg15/dfdg39/dg61/cg155/ccffffff",
  "fff75g17/7f7g34/dffff4cdg27/dg25/5fffff7fffffffffecfdfffff7g20/7g41/7g11/7g44/7g15/df6",
  "g11/7g11/4cfff7g18/6efff7g17/7g29/cdfffdg18/cg42/7g107/7ffffffffccf7ffffffff7ff7ffffff",
  "fffeg22/eff7g20/4cdg45/eg170/6g17/7g29/7g17/7g53/effffe6g31/7ffffffff7fe77f7fdg18/7g18",
  "/7f7fffffffff7g13/7ff7ffdffffcfcdffffffffcfccfffdg617/77g45/eg24/7g22/efeffffffeg13/ef",
  "f6g101/eg14/eefcg11/eg155/7g23/cffdfffdg19/5g14/7g35/effdfffdfffffffeffcg158/"]

/-- Packed bitset 80 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask80 : Nat := sunMask% [
  "fffffffdfffffffffdffdffdfffffffbdffffbg41/bdg10/9dg10/9g17/ddffff9dffdffdffdg300/df7df",
  "fffffff5f5ddfffffffffdfff7dfddg34/ddg15/7g15/5ffdg15/d5dffff5dg172/9ff9g12/dbfdfdg36/c",
  "f8g33/dcccffccfdffcc8cf9g306/9f74afffffc5ffffffffeefbfffeaf9fdf9dg14/efe71f5d93fffffff",
  "fe5ag13/1fffdfffffffdf5fdf3ff7f7ffffff5ffff51ffca5ff44fdg14/efffdfffedffdffdffffffffdf",
  "dfdfdffdg12/efefff5fdfdg25/dfcg15/7feffddfffdfffffffffcffdg18/bb37ffffffffbf15d9affeef",
  "ff77f7bbbg15/efffffbffff3fffffffef7fffcg11/c5fdfffffffff9fddffd5ffffffffefd7f5aaf4e3ff",
  "ffffbbbfffffffffdf37ffcfffff5f55f1efbeffffffd75f1ff5g14/77g16/bfdfff7g11/5fdg25/6ff7f7",
  "ffffffff9eebcf9g153/cc6fffdffff55f5g15/7f7g34/dffffccdfffffffff7e6g11/5ff5fffff5ffffff",
  "cfcg11/5ffdff7ffdffffffacfdffeff5df9g12/effff7ff7g39/bg22/5dff9g13/6g14/7ffabf7bffffff",
  "ffd76effff6ffff37fffffffffbf68ff957g17/6efff1dfffffffffdefcffd5g11/3fbg15/85fffd4f8fff",
  "c5g10/8g15/afffffbfffbfbg14/6ag22/eeg35/bg11/bg11/effff7g14/bff7ffffffffcdf7ffdfffff7f",
  "f7fffffffffabfffbf9g15/efe7g20/c8cg34/ddfffffffff09ffffff97ff9997g154/bcfffffffbffbff3",
  "ffaefbffffffffbfbg18/7ffbdg10/efeg15/bfbfffffffffbffdffeff5g14/aca1ffaeebg12/cf7cfffff",
  "fffbf3ff3ffffffff3ea7fffddg16/ee73fffb3g12/df1fffffffff7d5fdfffffff7d1ff5ff9fff9ddd9ff",
  "cfdfd2c5ca7ff1ffbg12/9fffbfffffffbg17/1fff9g19/9fff9g11/bfdg11/1fffdg31/dg11/9fff9g295",
  "/aabfafefffafffbfffafffefffffffbfffbg32/affaffeg11/abfbg31/aaffffffbfebeffffbg150/8af6",
  "g14/affffbg30/bffff3g42/bff6ffbefdffffffffcef4f5fffffffbfefdffffffbbffff9ffff9ffdff9ff",
  "ffffffdffd9f9ffdg31/dg16/dfdg15/bfddff9dffffffddg10/9df9bbfffbffffffbff7bg22/effdff5dg",
  "19/5fff97fffffffff7ag17/dfffffff5ffff7ffffffdffc8f4ff5f75ffdg158/"]

/-- Packed bitset 81 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask81 : Nat := sunMask% [
  "fffffffdfffffffffdffdffdfffffffbdffffbg35/bfffffbdg10/9dg10/9g17/ddffff9dffdffdffdg300",
  "/df7dffffffff5f5ddfffffffffdfff7dfddg34/ddg13/7f7g15/5ffdff7g12/d5dffff5dg172/9ff9g12/",
  "dbfdfdg36/cf8g33/dcccffccfdffcc8cf9g306/9f74afffffc5ffffffffeefbfffeaf9fdf9dg14/6fe71f",
  "5d93ffffffffe5ag13/1fffdfffffff5f5fdf3ff7f7ffffff5ffff51ffca5ff44fdg14/efffdfffedffdff",
  "dffffffffdfdf5fdffdg12/efefff5fdfdg25/5fcg15/7feffddfffdfffffffffcffdg18/bb37ffffffffb",
  "f15d9affeefff77f7bbbg15/effff7bffff3fffffffef7fffcg11/c5fdfffffffff9fddffd5ffffffffefd",
  "7f5aaf4e3ffffffbbbfffffffffdf37ffcfffff5f55f1efbefffff7d75f1ff5g14/77g16/bfdfff7ffffff",
  "fff7f5fdg25/6ff7f7ffffffff9eebcf9g153/cc6fffdffff55f5g15/7f7ff7g31/dffffccdfffffffff7e",
  "6g11/5ff5fffff5ffffffcfcg11/5ffdff7ffdffffffacfdffeff5df9g12/effff7ff7g39/bg22/5dff9g1",
  "3/6ff7g11/7ffabf7bffffffffd76effff6ffff37fffffffffbf68ff957g17/6efff1dfffffffffdefcffd",
  "5g11/3fbg15/85fffd4f8fffc5g10/8g15/afffffbff7bfbff7g11/6ag22/6eg35/bg11/bg11/effff7g14",
  "/bff7ffffffffcdf7ffdfffff7ff7fffffffffab7ffbf9g15/efe7g20/c8cg34/ddfffffffff09ffffff97",
  "ff9997g154/bcfffffff3ffbff3ffaefbffffffffbfbg18/7ffbdg10/efeg15/bfbfffffffffbff5ffeff5",
  "g14/aca1ffaeebg12/cf7cffffffff3f3ff3ffffffff3ea7fffddg16/ee73fffb3g12/df1fffffffff7d5f",
  "dfffffff7d1ff5ff9fff9ddd9ffcfdf52c5ca7ff1ffbg12/9fffbfffffffbg17/1fff9g19/1fff9g11/bfd",
  "g11/1fffdg31/5g11/9fff9g295/aabfafefffafbfbfffafffefffffffbfffbg32/affaffeg11/abfbg31/",
  "aaffffffbfebeffffbg150/8af6g14/affffbg30/bffff3g42/bff6ffbefdffffffffcef4f5ffffffbbfef",
  "dffffffbbffff9ffff9ffdff9fffffffbdffd9f9ffdg31/dg16/dfdg15/bfddff9dffffffddg10/9df9bbf",
  "ffbffffffbff7bg22/effdff5dg19/1fff97fffffffff7ag17/dfffffff5ffff7ffffffdffc8f4ff5f75ff",
  "dg158/"]

/-- Packed bitset 82 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask82 : Nat := sunMask% [
  "g17/dffdffdffffffffdg59/dg35/dffdffdg315/5f5g15/7ffdg52/7g15/5ffdg15/d5dg598/77fffffff",
  "dg41/7g15/7g14/dg13/5fff7ff7f7ffffff7ffff77ffdffffddfdg23/dffdffdffffffffdfffdfdffdg18",
  "/5fdg27/dfdg15/7ffffddg13/dffdg35/dg11/7g29/7g25/dg15/dg17/5fffff7g21/7ffffffff5ff7fdg",
  "12/5g20/7g62/7ff7g14/dg157/7fffffffff5f5g15/7f7g34/dg16/7f7g20/5ffffffdg13/dffdff7ffdg",
  "15/dg20/7ff7g101/7g10/77g10/77g16/77g17/7ffff7dg28/7g18/5g11/dg53/7g107/7g11/7ffffffff",
  "7ff7g35/7g68/5g11/dfd7g169/7g35/7g53/7g17/7g20/7g11/7ff7ffffffff7ff7fffdg19/7g30/7f7ff",
  "fffffff7f7ff5ffffffdffdfffffdfd7ffdg743/7g55/7g45/7fffffdg11/7g13/dg17/dffdffdffffffff",
  "dffdg37/dg16/dfdg18/dffdffffffffdg10/ddfdg15/7g26/dff5g20/5g14/7g26/5g11/dffdff7fffff5",
  "ffdg158/"]

/-- Packed bitset 83 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask83 : Nat := sunMask% [
  "g17/dffdffdfffffffbdg46/bdg10/9dg10/bg17/dfffffbdffdffdg315/5fdg11/dfff7ffdg68/5ffdg15",
  "/dddffffdg173/dff9g12/dffdfdg38/dg40/dfdffddddf9g306/bfffbg18/bffffff9fffbg35/bg31/bg1",
  "7/bffdbffffffdg156/bg11/bffff9g11/7bg23/bffff3g13/dg11/dg15/dg17/7bg12/bg12/37ffdfffff",
  "5ff7f3ffbffffffff75ffff7g32/bg17/dg30/7f7g12/df9g155/7fffffffff7f5g15/7f7g40/ddg32/5g2",
  "0/dffdff7ffdffffffbffffffffdff9g17/7ff7g39/bg72/77g21/bffbfff57g17/7ffff3g10/dfffffd5g",
  "29/97ffff5fbffff7g10/9g15/bg26/7bg59/bg11/bg16/7g29/7ffdg23/bf9g18/7g58/dfffffffff1fff",
  "ffff9ffff99g155/bffffffffbfffffbffbffbg10/bg18/7ffbg29/bfbfffffffffbffdfffff5g14/bfb1f",
  "fbffbg14/7g11/7ff7ffffffff3fbffffdg19/7g20/3g21/7ffff5ffbfffdffdfffffdffff7dffffbffbg4",
  "44/bfbg31/bg35/bg17/bg31/bbffffffbffbfffffbg153/7g55/7g45/7fffffdffffffffdff5f5g11/dff",
  "ffffbfffff9ffff9g18/9fbffdg31/dg18/dg21/9ffffffffdg10/9ff9fffffbffffffbff7g26/dff5g20/",
  "dfffbg10/7bg25/5g11/dffdbfffffff5ffdg158/"]

/-- Packed bitset 84 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask84 : Nat := sunMask% [
  "g17/dfffffdffffffffdg47/dg41/dfffffdfffffdg315/5g17/7ffddg35/dg31/5ffdg16/ddg194/dffdg",
  "80/ddfffffdddg308/dff5fffffffdg42/5f7ddg10/7g14/7g13/7g24/dfdff55g20/dffffdfffffdfffff",
  "fffdfdfdfdffdg18/5fdfdg43/7fffffdfffdfffffffffdffdg21/7g13/dfffffffff7f7g43/dg49/dg26/",
  "dfffffdffffdg10/dfdg39/dg61/dg155/ddffffdffffd5g17/7f7g34/dffffdddfffffffff7g22/5fffff",
  "fdg13/5fffff7ffdfffffffdfdfffffddg19/7ff7g80/7g14/7fffff7fffffffffdf7g11/7g11/7dfff77g",
  "17/7ffff5g10/dffdfff7g29/d7fffdffffffdg11/dg42/7g107/7ffffffffddf7ffdg44/7g20/dddg34/d",
  "g24/d7g299/dg13/7ffffffff7ff7fffddg18/7g20/7fffffffff7g13/7ff7ffdffffdfddffdfffdfdddff",
  "ffdg735/dff7g101/7g17/dg13/dg12/dffffdfffffdg49/dg36/ddffddffffffdg11/ddg17/7g26/dff5d",
  "g19/5g14/7g38/dfffdf7ffff7fffdg158/"]

/-- Packed bitset 85 in the quad geo8r00neg z certificate. -/
noncomputable def certificateQuadGeo8R00NegZMask85 : Nat := sunMask% [
  "g17/dffdffdfffffffbdg46/bdg10/9dg28/ddffffbffffffdg605/dff9g15/dfdg79/dfffffffffbg306/",
  "bg31/dfbg19/9ffdbg11/bg13/9g39/bfffdg21/dffffdfffffdffffffffdfffffdffdg18/5fdg29/dg15/",
  "7fffffdg35/bff7ffffffffbf5ff9g14/bg21/bffffbfffffffff7fffdg27/dg14/dfffbff7fffffffffbb",
  "g15/dfffff5ff5f1g33/7g62/7ffff7g12/dg167/7f5g17/7g40/ddfffffffff7g22/5ffffffffdg11/dff",
  "fff7ffdffffffbffffffffdffbg20/7g39/bg59/bf7g33/bffbfff77g17/7ffff1g10/dffffff7g29/97g1",
  "0/dg11/9g43/bg59/bg11/bg34/7g11/7ffdg25/9g18/7g58/dfffffffff3bg11/997g163/bfffffbg14/b",
  "fbg18/7ffbg29/bfbfffffffffbg23/bfb3g32/7ff7ffffffffbfbffffdg19/73fffbbg14/3fffffffff7d",
  "dg11/1ffdff9fff9fddfffdfffdffffbfff9g15/bg11/bg21/bg19/bfffbg11/bfdg11/1g47/dfffbg295/",
  "bg33/bg35/bg17/bg31/bbffffffbffffffffbg153/7g101/7g17/7f7g11/dffffffbfffff9ffff9g17/df",
  "ffffdg31/dg40/9g24/bfffbffffffbff7g29/5g20/dfffbg10/7bg37/dffdbf7g167/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R00NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R00NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R00NegZMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R00NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R00NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R00NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R00NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R00NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R00NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo8R00NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo8R00NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo8R00NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo8R00NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo8R00NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo8R00NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo8R00NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo8R00NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo8R00NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo8R00NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo8R00NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo8R00NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo8R00NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo8R00NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo8R00NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo8R00NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo8R00NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo8R00NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo8R00NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo8R00NegZMask28
private noncomputable def m28c0 : Nat := certificateQuadGeo8R00NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R00NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R00NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R00NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R00NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R00NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R00NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R00NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R00NegZMask37
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := certificateQuadGeo8R00NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo8R00NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo8R00NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo8R00NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo8R00NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo8R00NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo8R00NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo8R00NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo8R00NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo8R00NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo8R00NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo8R00NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo8R00NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo8R00NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo8R00NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo8R00NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo8R00NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo8R00NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo8R00NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo8R00NegZMask57
private noncomputable def m57 : Nat := (sunMask% ["g4320/"])
private noncomputable def m58 : Nat := certificateQuadGeo8R00NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo8R00NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo8R00NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo8R00NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo8R00NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo8R00NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo8R00NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo8R00NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo8R00NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo8R00NegZMask67
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := certificateQuadGeo8R00NegZMask68
private noncomputable def m69 : Nat := certificateQuadGeo8R00NegZMask69
private noncomputable def m70 : Nat := certificateQuadGeo8R00NegZMask70
private noncomputable def m71 : Nat := certificateQuadGeo8R00NegZMask71
private noncomputable def m72 : Nat := certificateQuadGeo8R00NegZMask72
private noncomputable def m73 : Nat := certificateQuadGeo8R00NegZMask73
private noncomputable def m74 : Nat := certificateQuadGeo8R00NegZMask74
private noncomputable def m75 : Nat := certificateQuadGeo8R00NegZMask75
private noncomputable def m76 : Nat := certificateQuadGeo8R00NegZMask76
private noncomputable def m77 : Nat := certificateQuadGeo8R00NegZMask77
private noncomputable def m78 : Nat := certificateQuadGeo8R00NegZMask78
private noncomputable def m79 : Nat := certificateQuadGeo8R00NegZMask79
private noncomputable def m80 : Nat := certificateQuadGeo8R00NegZMask80
private noncomputable def m80c0 : Nat := certificateQuadGeo8R00NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo8R00NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo8R00NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo8R00NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo8R00NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [48098, 103006, 48132, 66309, 63945, 48121, 48804, 48212, 10010, 63126, 26639, 94, 48167, 37537,
    125486, 34710, 34651, 10124, 37553, 66380, 27171, 49249, 109182, 100802, 64488, 64477, 93985,
    451, 48238, 66351, 10449, 44558, 61673, 48499, 34457, 61584, 43778, 64047, 26784, 78987,
    61614, 104316, 63629, 142782, 104544, 11555, 45948, 48481, 39585, 39355, 46050, 80050, 109359,
    64678, 236299, 236310, 64020, 27809, 64122, 136393, 11328, 236326, 236348, 11895, 236359,
    27899, 37857, 48864, 10523, 45864, 48181, 236379, 64079, 129863, 42697, 39287, 48207, 10655,
    63607, 136266, 42952, 236385, 61695, 27328, 103361, 136315, 107241, 54078, 129956, 34861,
    63690, 53982, 64766, 64870, 37884, 46127, 53954, 61783, 28122, 44756, 63312, 53831, 129998,
    39641, 28576, 44774, 44802, 61753, 12228, 28331, 104602, 95562, 104737, 42724, 44664, 46250,
    64880, 64925, 48913, 54032, 53949, 35243, 29288, 35110, 43937, 28393, 61727, 44599, 39516,
    28553, 236410, 14146, 101604, 11832, 236424, 54765, 63737, 12678, 138775, 66484, 54926,
    139101, 12576, 236433, 96629, 130540, 105299, 44122, 62117, 63633, 54777, 46273, 196578,
    140129, 236461, 63755, 130501, 67452, 49707, 123373, 137033, 35391, 44822, 48335, 236475,
    236488, 36131, 61858, 130155, 46769, 62182, 39681, 66435, 236502, 28956, 236525, 236543,
    62237, 236544, 236560, 236576, 54463, 14936, 14078, 236600, 236621, 35644, 36322, 236624,
    46858, 13379, 14301, 138789, 236649, 236663, 126144, 236677, 65121, 236700, 170336, 48562,
    236714, 137298, 14465, 180694, 15378, 65561, 14511, 62333, 200534, 62143, 236724, 236737,
    65284, 38183, 209445, 62174, 62197, 63364, 46817, 151368, 35613, 30955, 136995, 65358, 136506,
    38386, 236766, 16465, 179072, 40795, 31165, 236773, 151644, 136814, 137107, 236795, 17862,
    124718, 129184, 236814, 82536, 117643, 179096, 212491, 131792, 15164, 131824, 236821, 65425,
    153234, 128702, 140744, 55816, 66545, 236839, 40938, 236853, 65178, 66804, 41071, 236877,
    40351, 65512, 137337, 137345, 64217, 147779, 46977, 31443, 236894, 64239, 236896, 110226,
    29056, 140896, 66598, 15613, 55978, 17200, 65622, 137473, 55991, 66612, 236917, 132319, 18057,
    31645, 36720, 61970, 103804, 236940, 171005, 175970, 63775, 85809, 47061, 177457, 236957,
    179948, 15991, 136885, 56162, 55436, 226713, 35791, 236960, 236979, 237007, 17554, 63663,
    18129, 237018, 5108, 38071, 149385, 131542, 62038, 62063, 63509, 5268, 62077, 66633, 237033,
    237041, 237056, 237077, 50489, 237103, 43121, 36429, 162085, 84422, 143180, 164511, 237112,
    83100, 178137, 15074, 126116, 102015, 17902, 97778, 195320, 104980, 137187, 137214, 123752,
    40264, 237131, 40993, 65214, 40323, 237140, 30102, 30130, 63385, 48935, 115137, 237161, 15727,
    237178, 18039, 159522, 31667, 48668, 56477, 102279, 237197, 63779, 47135, 17480, 237202,
    237223, 149333, 62481, 36815, 228417, 56209, 63805, 31892, 233824, 14672, 48578, 17728, 50344,
    51233, 138866, 150113, 54739, 16324, 138880, 171509, 237247, 237251, 237279, 237292, 237300,
    237317, 237336, 133124, 237344, 237364, 237379, 65801, 113834, 237396, 65821, 237417, 237436,
    237441, 18799, 237460, 18892, 237481, 18959, 237502, 67634, 56867, 138897, 113966, 237511,
    237520, 62547, 237543, 237566, 6241, 171716, 150181, 237576, 237589, 237602, 237624, 237645,
    86972, 237654, 145556, 237670, 62573, 137941, 237682, 237709, 138024, 138041, 237714, 237732,
    237746, 237771, 145864, 125354]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [114189, 237783, 87300, 145924, 138086, 146020, 133815, 237802, 62578, 237815, 44939, 62603,
    237828, 138921, 230784, 237855, 213994, 66678, 62659, 41594, 237867, 237881, 237891, 22727,
    237904, 22741, 237934, 237949, 237954, 128199, 155303, 237982, 237996, 238008, 76314, 238017,
    238037, 238049, 238078, 238088, 238100, 238117, 155466, 66732, 47546, 238139, 238148, 23036,
    238162, 176462, 238187, 107672, 23129, 238205, 238218, 238226, 238254, 238266, 120812, 47610,
    238282, 102782, 238301, 238313, 238323, 238342, 238363, 238373, 238392, 45681, 238411, 186994,
    238424, 238438, 238449, 238476, 207529, 238489, 238511, 184362, 238527, 62712, 238528, 238556,
    138932, 24736, 24797, 238568, 238582, 134383, 134428, 238606, 238609, 238626, 238642, 238660,
    51956, 238674, 238689, 238706, 150208, 238735, 238748, 25099, 238767, 238775, 238787, 238813,
    238819, 238833, 238857, 25277, 66107, 92555, 238878, 33822, 134827, 45108, 49067, 25414,
    60909, 122244, 238883, 62837, 62861, 25489, 25526, 238905, 60966, 238914, 25584, 238940,
    238953, 238972, 238981, 239003, 126860, 135213, 239021, 239038, 239048, 239067, 239076, 64327,
    239099, 106819, 138483, 239105, 239125, 25750, 138964, 138504, 138513, 239147, 61155, 239157,
    239171, 239194, 93142, 139011, 239204, 239227, 239234, 135636, 239254, 239270, 62994, 26095,
    48071, 239281, 239306, 63019, 239316, 124307, 239336, 135887, 239356, 239365, 234929, 239385,
    239405, 141922, 239411, 239437, 239442, 239457, 239481, 127239, 239492, 138700, 26461, 239518,
    104044, 239523]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [75, 34357, 34398, 63064, 48453, 10107, 103008, 26953, 63980, 61562, 10018, 38801, 523, 27160,
    45728, 10044, 69783, 48824, 311, 61580, 410, 34736, 239536, 207, 258, 63957, 63116, 53438,
    26890, 37576, 34665, 379, 10429, 34578, 64152, 421, 562, 211, 34781, 129681, 10259, 66356,
    186651, 239552, 53697, 837, 34465, 79514, 612, 163047, 64001, 789, 26874, 94689, 45846, 64631,
    12113, 10948, 61645, 48265, 63193, 64518, 37952, 27869, 64933, 79843, 27728, 11467, 37613,
    27628, 64054, 48952, 61768, 37927, 39316, 904, 46030, 136419, 64093, 28207, 66470, 64669,
    11033, 36021, 208240, 129844, 11654, 721, 28248, 27528, 64904, 28263, 11431, 48621, 176015,
    1743, 64110, 64810, 45785, 53638, 115951, 63310, 64953, 12087, 1056, 13557, 66448, 54510,
    53655, 28473, 95322, 12223, 48600, 28515, 1171, 42647, 1138, 62103, 1163, 49930, 12016, 61794,
    61823, 53906, 28430, 1050, 53928, 63335, 13544, 66401, 239578, 55655, 62263, 136477, 46381,
    239597, 149022, 66533, 14259, 168571, 138803, 65493, 5480, 4696, 35407, 30710, 123198, 11507,
    103381, 1463, 1699, 12055, 28716, 45934, 64703, 138736, 130124, 12635, 130349, 239609, 54795,
    239617, 46758, 205941, 64851, 61897, 46836, 14038, 35589, 35623, 178002, 14142, 30961, 65329,
    50577, 36345, 239634, 239650, 40783, 109822, 239664, 170269, 239690, 126103, 29957, 130732,
    102058, 239701, 97855, 105444, 3082, 4189, 15234, 55846, 130818, 65484, 72511, 36541, 239718,
    17016, 65600, 181039, 63393, 18025, 113342, 239741, 4836, 3396, 64254, 62471, 132639, 30417,
    55550, 61701, 1272, 64790, 44745, 38100, 11997, 54024, 28734, 66427, 61833, 80999, 239756,
    239761, 136551, 12729, 142918, 55588, 29460, 61886, 2083, 2802, 198675, 239784, 39738, 54431,
    29710, 239794, 64185, 54446, 239810, 116389, 49793, 66502, 130066, 239834, 161942, 167378,
    239852, 111878, 74352, 131683, 221390, 228366, 143878, 131771, 239868, 31233, 149171, 65418,
    65054, 40874, 162191, 56349, 65085, 55830, 3147, 50926, 65187, 36489, 4399, 36520, 65534,
    239877, 239894, 4494, 15442, 161969, 31483, 55199, 5571, 131037, 63433, 46512, 55952, 147823,
    132298, 15679, 138845, 65681, 15921, 65248, 31741, 239909, 239924, 117891, 132702, 65753,
    38524, 54728, 126392, 56508, 16205, 53189, 131475, 65783, 131515, 40522, 63488, 102351, 30627,
    62087, 239946, 239962, 239970, 137892, 133195, 56797, 6137, 65847, 65864, 239995, 65886,
    63547, 57202, 65905, 133657, 133687, 240002, 63864, 65939, 57536, 66649, 66667, 57664, 240024,
    240047, 240059, 22855, 76373, 240064, 240090, 168041, 240109, 178612, 66714, 65957, 66745,
    240114, 8618, 240135, 59548, 8648, 192621, 240159, 59802, 59837, 240161, 240188, 59976, 9045,
    240194, 45082, 138241, 111088, 240210, 216575, 240232, 25244, 240252, 240263, 240280, 134913,
    33878, 240289, 240305, 240325, 138955, 146713, 66153, 66170, 138413, 52347, 62990, 240349,
    66224, 135896, 93624, 135987, 66301, 45138, 136047, 240359, 240380, 240392, 240400]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [9942]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28, 53391, 34337, 34405, 26679, 63099, 27066, 27242, 38762, 27042, 53408, 27310, 125513, 532,
    45995, 44728, 53395, 10136, 482, 10323, 39439, 37624, 63592, 10704, 11638, 64463, 63158,
    27638, 1313, 37832, 27268, 28162, 35968, 185751, 11370, 53766, 27767, 37992, 4073, 65033,
    170436, 64167, 11973, 11549, 1840, 2404, 46727, 240425, 3049, 40850, 41016, 16807, 65541,
    31416, 65590, 4553, 240432, 14702, 171623, 63526, 240462, 148086, 240474, 184252, 64314,
    66762, 66135, 34198]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [111267, 100644, 124445, 63099, 27268, 64542, 100624, 34785, 136359, 49265, 129720, 136338,
    52599, 129673, 126941, 27310, 482, 103033, 590, 115684, 123134, 124892, 11370, 64651, 129737,
    127377, 115594, 136325, 64463, 103068, 125500, 10609, 103495, 3729, 129768, 81788, 31016,
    66825, 242, 94262, 79691, 100982, 64167, 44054, 123225, 101636, 185751, 127411, 129882, 79914,
    39261, 240485, 39919, 31063, 117467, 71493, 130708, 130744, 147704, 131933, 126200, 132107,
    149279, 85783, 187518, 240511, 83971, 38482, 101498, 240519, 139651, 240537, 133674, 133702,
    133929, 240550, 240568, 122403, 66135, 135248, 139006, 135473, 66243]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [26669, 100644, 124445, 63099, 53408, 38762, 125500, 125513, 27242, 34785, 94262, 532, 10136,
    37625, 126941, 103033, 10608, 29255, 64463, 139402, 117467, 95677, 53766, 46727, 81788, 43003,
    180964, 179492, 50371, 64167, 112555, 1748, 185751, 109459, 79914, 39261, 1840, 3747, 39919,
    31016, 36374, 71493, 137216, 240591, 226647, 131933, 118073, 170436, 31416, 65590, 143427,
    171168, 149279, 178337, 240511, 83971, 240432, 101498, 153530, 74117, 240541, 240474, 240597,
    240623, 240639, 216480, 240550, 240643, 240671, 240681, 66135, 175183, 139006, 240688, 136099]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26669, 75, 38762, 38783, 34337, 34398, 26679, 10107, 27066, 34405, 26953, 48453, 10016, 38801,
    45728, 53408, 34736, 27310, 46042, 523, 10044, 410, 10136, 44728, 27242, 48824, 532, 26890,
    37576, 44626, 34665, 10429, 34578, 34781, 64463, 63592, 207, 37613, 10308, 240711, 211, 10259,
    139866, 10948, 27728, 45770, 53438, 34465, 53638, 45846, 52680, 27767, 45785, 1475, 61645,
    48265, 27103, 38932, 37952, 27638, 45832, 37696, 104426, 11033, 48621, 39316, 64093, 421,
    45887, 61701, 30710, 1428, 28248, 61768, 11549, 112264, 49500, 39176, 11654, 44578, 64167,
    44744, 1050, 1056, 46005, 129844, 53766, 64810, 27197, 48600, 11973, 46696, 39261, 138736,
    142918, 43897, 29255, 11137, 1171, 42647, 35968, 29271, 12016, 36065, 64816, 55588, 46758,
    66401, 139402, 123619, 36374, 180964, 193619, 5480, 68721, 65590, 35407, 35045, 35061, 12140,
    28515, 38100, 1420, 63288, 28263, 11431, 1743, 28140, 1840, 61833, 130124, 46727, 12729, 3822,
    39919, 61897, 46836, 14926, 4073, 65033, 46381, 54909, 13199, 13210, 167341, 65329, 44848,
    105444, 188351, 65054, 3147, 166289, 41016, 65187, 36522, 36541, 65534, 31416, 17016, 66577,
    43263, 240721, 239741, 4832, 36760, 64240, 62471, 240432, 132639, 40471, 14702, 55550, 128953,
    47162, 40522, 108361, 35829, 101066, 61794, 1699, 12051, 28716, 54028, 1748, 66427, 36098,
    240737, 12950, 61886, 13933, 2188, 35589, 240425, 55679, 62263, 35623, 163162, 14142, 13239,
    39765, 169796, 14259, 29872, 43144, 170269, 29957, 143249, 102058, 3049, 240591, 159268,
    40850, 40874, 65085, 55846, 36489, 36502, 240757, 50189, 62313, 16936, 16984, 15442, 55164,
    18025, 44897, 180737, 62341, 46512, 3419, 4866, 56419, 240781, 15921, 31741, 62447, 46650,
    62500, 38524, 5039, 54728, 63665, 209712, 56508, 195442, 5079, 30668, 16374, 56514, 171623,
    240787, 56883, 240803, 63823, 240462, 240817, 56985, 240838, 64270, 19299, 63850, 145591,
    47279, 145680, 19883, 57536, 240856, 6731, 171991, 66714, 47563, 8618, 240135, 8648, 59636,
    240873, 240880, 240908, 240161, 240194, 45082, 111088, 104010, 42335, 240671, 240927, 25355,
    25371, 33878, 66762, 141769, 148533, 48059, 240933, 64363, 37430, 48785, 135987, 61445, 63052,
    240948, 45138]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [53391, 28, 34357, 311, 53395, 27042, 103008, 26695, 61580, 63116, 63158, 10488, 66398, 27268,
    10323, 53697, 45995, 39439, 379, 64054, 10704, 28162, 11308, 63957, 562, 66356, 49583, 37832,
    240962, 95322, 240983, 61823, 48952, 37992, 13557, 36176, 46367, 55693, 170436, 64152, 53655,
    27628, 28473, 38080, 64790, 11997, 27528, 63310, 64110, 101128, 64136, 63349, 48273, 2802,
    239597, 29791, 110095, 239701, 15298, 4553, 63393, 15529, 4696, 30297, 65753, 16205, 148086,
    6137, 19128, 65886, 63547, 57202, 64418, 63864, 66649, 62616, 66697, 65957, 66745, 59548,
    240159, 23542, 59802, 64314, 240289, 66135, 66153, 25613, 62868, 34198]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [9957, 26644, 37519, 27268, 116, 27042, 26695, 38907, 10488, 35127, 35810, 10704, 66398, 45995,
    42939, 10323, 562, 10553, 48905, 53697, 34757, 104087, 180197, 35941, 43929, 125659, 37832,
    37992, 48996, 379, 27628, 45749, 28473, 11163, 61823, 48952, 39624, 11308, 11926, 13557,
    36176, 46367, 240994, 16667, 164276, 26874, 53655, 35034, 39387, 11710, 27528, 48273, 2922,
    14091, 12543, 54966, 40783, 15039, 239690, 55712, 48552, 15298, 61946, 30066, 4553, 15529,
    48304, 15811, 85215, 31682, 41218, 241010, 153530, 16127, 17608, 74032, 18565, 241024, 18995,
    19128, 57123, 57202, 20217, 49026, 48372, 59802, 24682, 45063, 91950, 241042, 127208, 108257]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [100644, 34357, 124445, 37519, 103008, 311, 69982, 63116, 43723, 61580, 125513, 239552, 64669,
    115806, 53655, 64054, 379, 66356, 94689, 95322, 1637, 61823, 53697, 125659, 64152, 562, 28473,
    36021, 64933, 136419, 81788, 55693, 136477, 239701, 15234, 27628, 80533, 49583, 240983, 64790,
    136437, 112555, 27528, 64904, 63310, 64953, 64110, 3747, 101128, 205941, 2802, 198675, 39738,
    239690, 241067, 149171, 179492, 130818, 239877, 170436, 65600, 63393, 209301, 18071, 30297,
    65681, 83971, 65248, 153530, 117891, 241072, 65753, 131515, 74117, 6137, 19128, 57202, 241099,
    64418, 150006, 66649, 120692, 65957, 66745, 59548, 240597, 241116, 240159, 23542, 92188,
    216575, 240380]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [9957, 26644, 100644, 34357, 103008, 37519, 27268, 69982, 26695, 63116, 43723, 35127, 112555,
    104087, 115806, 45995, 125659, 38886, 64152, 66356, 80533, 43929, 13557, 241130, 164276,
    34428, 34757, 94689, 95322, 39387, 48905, 39624, 11308, 111349, 36176, 115871, 27528, 101128,
    240994, 110095, 40783, 15039, 85622, 15298, 241140, 15529, 18071, 85215, 41218, 241010,
    153530, 117891, 16131, 18565, 209809, 150006, 241153, 120692, 240159, 8951, 24682, 91948,
    241042, 127208, 108257]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37519, 75, 34357, 100644, 63064, 10107, 103008, 61562, 124445, 10018, 125500, 69783, 48824,
    125513, 37625, 38801, 239536, 45728, 34785, 241168, 61580, 34736, 103068, 129681, 63116,
    100696, 64463, 126941, 103080, 26890, 94262, 37576, 103033, 379, 44630, 69747, 109257, 161248,
    562, 10720, 94988, 239552, 109301, 34465, 258, 66356, 127377, 79914, 115664, 193428, 94689,
    136338, 53697, 39316, 37966, 27869, 79514, 142732, 10948, 61645, 241195, 136359, 124892,
    11467, 37613, 79135, 64152, 64054, 28515, 64933, 11885, 136419, 103495, 64669, 136437, 125644,
    208240, 129844, 39261, 34781, 66470, 95322, 12113, 63310, 61768, 127411, 45934, 123254, 61794,
    95655, 48617, 36021, 109459, 64110, 53655, 136325, 64167, 12223, 123235, 95384, 112555, 49930,
    64904, 11431, 103381, 1743, 64953, 149932, 142918, 205941, 35589, 66448, 54510, 124968,
    137216, 126200, 35407, 68380, 1498, 42647, 38102, 35079, 125771, 95677, 64703, 130124, 12635,
    136551, 241213, 149144, 81788, 239617, 66401, 110011, 127741, 109684, 61897, 241228, 198523,
    65012, 82190, 54431, 64185, 116397, 136477, 149022, 101906, 239852, 241247, 123379, 31233,
    239701, 127601, 105444, 105459, 118036, 83415, 241251, 241275, 241293, 15234, 55846, 130818,
    140770, 241308, 137286, 65493, 56389, 239720, 137421, 130945, 5480, 200467, 65600, 181039,
    143427, 31483, 15900, 137540, 14656, 139175, 63488, 149401, 80533, 107061, 64790, 48600,
    115951, 103312, 12055, 37972, 28716, 54024, 37905, 80999, 3795, 2472, 1908, 55588, 29460,
    61886, 198675, 239784, 129177, 199916, 241327, 82196, 169735, 239794, 29716, 14120, 115998,
    95873, 82999, 14259, 130066, 130234, 239834, 161942, 71493, 103471, 131614, 111878, 74352,
    137077, 221390, 239690, 143878, 127093, 131771, 84559, 97772, 85638, 85654, 178275, 241065,
    149171, 97855, 241328, 131887, 65054, 162191, 65085, 96915, 131933, 16762, 193773, 98010,
    241357, 126209, 137276, 118073, 36520, 241370, 55144, 56411, 132044, 65571, 241390, 4616,
    111603, 241402, 56048, 18071, 241422, 149309, 131204, 110276, 240511, 65681, 132421, 137522,
    241010, 132493, 83971, 65248, 64254, 65700, 123856, 62471, 240432, 132639, 101498, 239924,
    17493, 117891, 208224, 241072, 218145, 38524, 141015, 131515, 241430, 241448, 74117, 97245,
    86247, 56624, 137892, 133189, 19128, 241466, 241474, 19426, 241503, 19552, 241509, 57202,
    47287, 241530, 138006, 213643, 240537, 133687, 133702, 20018, 118707, 138077, 241548, 63864,
    65949, 20329, 66649, 138128, 207166, 241566, 194730, 134045, 120312, 76151, 231919, 240047,
    241570, 241597, 76373, 184051, 178612, 241604, 241620, 173716, 241645, 8648, 241661, 240597,
    241676, 240623, 241684, 241704, 241713, 241743, 241747, 241760, 241780, 121053, 241794,
    241815, 232599, 42134, 138226, 149687, 240550, 241824, 240643, 241844, 241867, 25244, 241876,
    241889, 241907, 93437, 66224, 135896, 241928, 93624, 127208, 241951, 240400, 241958]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [111267, 63099, 26953, 63170, 64542, 100624, 311, 78867, 48453, 129673, 523, 590, 70067, 837,
    136231, 26851, 129737, 129720, 115594, 52599, 64810, 64643, 108375, 129882, 64001, 115684,
    63193, 13544, 13557, 64518, 436, 79691, 61823, 11507, 101636, 3729, 123134, 11370, 129768,
    138750, 46381, 239634, 242, 482, 735, 44054, 123198, 62103, 11033, 115905, 185751, 53906,
    46030, 53928, 61833, 130349, 54795, 139402, 130435, 117467, 109822, 130708, 130744, 118017,
    56349, 55830, 138803, 50926, 65187, 239894, 132515, 239909, 30417, 131332, 65753, 16205,
    136919, 123479, 138858, 65783, 30627, 124804, 56797, 133674, 240002, 57536, 240024, 124284,
    134463, 62990, 135987, 240359, 136099]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [93958, 38762, 48453, 38783, 34398, 10044, 26953, 307, 115465, 612, 837, 129737, 45846, 35010,
    48265, 53438, 34665, 10429, 45785, 186651, 115622, 64810, 28473, 176015, 229044, 180281,
    27728, 13544, 14142, 735, 61701, 30710, 11033, 12016, 61823, 11507, 63193, 138736, 46758,
    62263, 35623, 46381, 239634, 40783, 109822, 170269, 3082, 44307, 63393, 50371, 115750, 1272,
    1171, 28248, 79888, 61833, 130349, 43003, 130398, 139402, 39919, 117968, 44848, 168571, 43144,
    180964, 179492, 138803, 50926, 65187, 4399, 36541, 239894, 170436, 17016, 66577, 171168,
    36760, 239909, 153530, 65753, 85824, 54728, 65783, 239946, 239962, 56797, 240787, 56883,
    150006, 240002, 240474, 57536, 240024, 120577, 66714, 192621, 59636, 241983, 241988, 240568,
    240325, 240681, 135987]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111267, 63099, 64542, 63170, 307, 78867, 129673, 123073, 69763, 79136, 70067, 129737, 108287,
    115594, 11633, 136231, 230, 69909, 129720, 157909, 94513, 139037, 39461, 52599, 64643, 79210,
    64001, 79888, 115684, 123132, 63193, 242, 64518, 436, 70733, 61822, 108375, 101636, 46381,
    3199, 239894, 65753, 115871, 71094, 115905, 74275, 68399, 129768, 242000, 242024, 130435,
    136725, 44848, 117461, 138767, 109822, 130708, 102049, 130744, 118017, 83323, 73659, 56432,
    239909, 123479, 138858, 65783, 124804, 239962, 133674, 242045, 242051, 240024, 134463, 92489,
    242075, 134834, 138571, 242082]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [78795, 38762, 48453, 38783, 34398, 242110, 78867, 79136, 1475, 129737, 115465, 70067, 11577,
    242117, 189112, 115680, 230, 108287, 79210, 103293, 35010, 108375, 52599, 242143, 11633,
    38798, 34665, 43884, 115622, 61822, 111520, 97832, 171168, 100982, 43889, 11035, 12016, 11507,
    80438, 101636, 242144, 109753, 85622, 181678, 3199, 239894, 124804, 436, 115750, 1272, 115871,
    115905, 125784, 105262, 95521, 68399, 79888, 130349, 43003, 130398, 242000, 139402, 242024,
    39919, 113066, 82253, 242164, 13158, 12532, 44848, 95937, 126103, 130708, 102049, 180964,
    48636, 73659, 17016, 149245, 242188, 187513, 239909, 149513, 240787, 242207, 56883, 240474,
    242213, 242239, 242250, 90423, 76636, 242265, 76921, 124284, 92489, 61506]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37519, 38762, 38783, 34357, 93958, 100644, 26695, 34398, 48453, 100823, 103008, 124445, 48816,
    125513, 45728, 52695, 63116, 64463, 34665, 69982, 104087, 44630, 38886, 64152, 48156, 44578,
    34781, 109257, 103170, 107806, 239552, 28716, 157825, 35010, 1475, 1699, 39316, 66356, 45846,
    27728, 48265, 34578, 136437, 49500, 39261, 45785, 79514, 48621, 115806, 125659, 107045, 532,
    37952, 94689, 10608, 28515, 11035, 112555, 61645, 242279, 61701, 44744, 30710, 28248, 115951,
    103381, 64810, 108361, 1498, 11431, 71022, 95677, 12051, 1743, 29460, 239617, 43003, 139402,
    66462, 228212, 95322, 64167, 80533, 42647, 115871, 48905, 12016, 105262, 38977, 3747, 101130,
    61833, 12635, 170139, 130398, 62263, 14926, 46381, 242298, 124968, 67470, 242312, 44848,
    127601, 180964, 188351, 126200, 193619, 170389, 5480, 43263, 171168, 115750, 53783, 107061,
    38102, 80434, 149144, 81788, 66401, 127764, 82190, 242335, 54431, 116389, 242347, 143135,
    239634, 242360, 29957, 85622, 149171, 97855, 96807, 242383, 179492, 170366, 44307, 36541,
    239894, 46466, 56411, 17016, 68721, 66577, 4620, 36760, 240432, 153530, 209712, 50371, 30668,
    49583, 242385, 101667, 39919, 39971, 109684, 12950, 40038, 35589, 242414, 43058, 29716, 30924,
    14060, 167303, 108407, 242430, 130550, 170208, 239665, 242443, 178275, 83247, 143249, 241065,
    131887, 56328, 96915, 180981, 55846, 137286, 239720, 240757, 170436, 161973, 111603, 96955,
    209301, 149280, 18071, 242463, 110276, 240511, 46599, 47040, 240781, 241020, 149315, 83971,
    64240, 117891, 241072, 85824, 40471, 97154, 139175, 44345, 97245, 86247, 242475, 190975,
    56624, 242494, 18812, 56797, 240787, 56985, 86741, 242505, 32153, 63850, 242521, 145680,
    241099, 19789, 240537, 242541, 133702, 150006, 240474, 66649, 138128, 241153, 242559, 242563,
    242588, 183958, 242602, 76373, 225293, 184051, 66714, 173716, 120692, 120714, 51657, 8648,
    242613, 242632, 240904, 240159, 8951, 241794, 242647, 216480, 92188, 216575, 47924, 242671,
    241988, 240927, 242679, 156942, 242699, 134841, 241876, 240325, 240681, 241889, 210549,
    242708, 48059, 242733, 242742, 242760, 242779, 242795, 242804, 127208, 142676, 242816, 233467,
    185650, 26423, 61506, 175604, 241951]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75, 34405, 10107, 44728, 26953, 10018, 10044, 128478, 61580, 26890, 126941, 169432, 69783,
    161248, 239536, 94262, 37576, 34736, 241168, 34465, 79914, 410, 379, 109301, 10948, 11549,
    207, 258, 63592, 53638, 64054, 61768, 186651, 53697, 11467, 34785, 38801, 53438, 10421, 64669,
    63310, 36021, 115664, 185730, 129844, 138736, 37613, 66470, 176015, 1840, 149932, 13544,
    14142, 109753, 562, 53655, 1171, 46696, 27528, 64904, 11507, 64933, 64953, 45934, 242847,
    142918, 54510, 170269, 239690, 239701, 137216, 105444, 65187, 164276, 43889, 12223, 242855,
    240983, 64110, 66427, 81643, 130124, 46727, 3795, 55588, 46758, 61897, 64185, 136477, 161942,
    111878, 43144, 131771, 65054, 65085, 3147, 241293, 140770, 137276, 4399, 36520, 15442, 63393,
    65248, 62471, 239909, 54728, 131515, 16374, 56883, 19128, 19299, 57202, 242876, 57536, 240856,
    172080, 22652, 240135, 240597, 241684, 59636, 242892, 242902, 240688, 135896, 241928, 240380]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26644, 75, 34405, 10107, 44728, 26681, 10018, 26953, 27066, 169432, 27310, 207, 27103, 26890,
    69783, 37576, 42716, 34736, 61768, 34465, 410, 11549, 79843, 35407, 240711, 157906, 128497,
    10421, 43884, 112264, 180297, 13544, 53438, 42547, 63592, 27638, 46696, 11507, 11654, 3793,
    241130, 38932, 34428, 34757, 136325, 43897, 48600, 1171, 124892, 39176, 111349, 46727, 55588,
    46758, 169796, 170269, 3147, 65187, 56397, 164276, 65590, 242919, 10308, 35061, 35941, 43929,
    35127, 66427, 36065, 130124, 240737, 61886, 29733, 35623, 14142, 40098, 29791, 242939, 235502,
    111878, 131771, 40850, 65054, 65085, 217881, 164599, 41016, 41026, 55164, 241140, 180737,
    62341, 105763, 85215, 30411, 62500, 133066, 56883, 242952, 209809, 242974, 242876, 57536,
    242985, 22652, 243007, 242219, 243023, 8424, 243030, 90270, 243041, 241116, 243064, 91948,
    243079, 243100, 241042, 243106, 205159, 61445, 63052]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75, 10107, 10018, 128478, 107875, 126941, 239536, 161248, 94262, 103033, 169432, 37576, 241168,
    69783, 34736, 34465, 115465, 243121, 10720, 115622, 79914, 258, 64054, 242117, 125644, 10948,
    39878, 136359, 11467, 34785, 37613, 128497, 111520, 123132, 38801, 100792, 43884, 189112,
    103293, 64669, 64953, 79888, 129844, 149932, 69747, 562, 53655, 199473, 70067, 63310, 36021,
    112264, 11885, 124892, 242000, 142225, 109753, 97832, 144049, 108287, 103495, 43889, 35079,
    64906, 169588, 61794, 61822, 108375, 64933, 45934, 180281, 243147, 82253, 126103, 239701,
    137216, 118036, 241275, 164625, 170382, 144014, 56389, 124804, 243162, 66470, 136325, 12223,
    240983, 48600, 80369, 123254, 37972, 109459, 29324, 81643, 130124, 55588, 242024, 110011,
    61886, 189240, 136477, 130066, 103471, 235502, 95937, 111878, 131771, 143244, 85654, 65054,
    65085, 241293, 107486, 137276, 36520, 243180, 85156, 132421, 15900, 137522, 14656, 218145,
    144808, 243189, 243211, 133189, 243224, 19128, 242974, 243247, 243254, 242239, 8424, 241620,
    243041, 243276, 76728, 241684, 243282, 121053, 124284, 91948, 243079, 92489, 92733, 66224,
    135896, 241928, 205159]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [111267, 34331, 34405, 43576, 34375, 43558, 69783, 107875, 11549, 111520, 161248, 64054, 123132,
    34785, 100792, 48947, 81482, 157906, 196008, 45934, 39176, 149932, 27103, 42547, 124892,
    138736, 109628, 241130, 243305, 242855, 68380, 12292, 1171, 35127, 104096, 64933, 176015,
    243312, 243147, 46758, 40722, 170383, 144014, 17349, 123518, 124804, 43897, 35061, 11137,
    46696, 95257, 108375, 103312, 243332, 110011, 40098, 84526, 150092, 137216, 243351, 65054,
    109843, 73581, 164625, 107486, 110168, 41026, 197662, 170903, 108050, 55164, 168645, 17167,
    105763, 85215, 110288, 17326, 30363, 30411, 123500, 74117, 97205, 243360, 243189, 243390,
    243224, 242974, 243398, 243247, 98736, 20315, 243409, 242064, 92733, 243426, 243442, 205159,
    63052, 243470]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [38762, 38783, 37519, 26644, 34375, 34405, 26681, 37545, 26695, 45727, 94305, 44728, 34643, 207,
    37658, 242110, 27268, 64509, 94393, 243487, 39077, 10488, 38911, 26784, 44578, 34926, 10446,
    34946, 142060, 34771, 48527, 38886, 43723, 42679, 43679, 44626, 34610, 42939, 34457, 45770,
    243500, 34595, 64477, 44621, 94354, 44558, 160753, 26720, 68281, 34578, 63592, 38932, 68240,
    79053, 532, 35061, 44664, 46127, 1420, 28248, 43929, 35127, 44756, 39287, 39008, 243509,
    44653, 243524, 136378, 53458, 94958, 176825, 104252, 28306, 157906, 10540, 136397, 243540,
    54007, 11137, 11685, 44744, 38963, 115871, 11063, 28553, 44774, 11549, 112242, 169560, 35302,
    150401, 49500, 27501, 53522, 10869, 39197, 45749, 243563, 35424, 39261, 39200, 136281, 38977,
    243570, 39415, 124892, 39176, 27342, 27638, 104517, 10704, 63607, 11710, 43959, 49446, 35863,
    43908, 35118, 42647, 28263, 48621, 1695, 44797, 11347, 63288, 11033, 43897, 35034, 27947,
    46250, 37966, 35876, 29271, 63699, 39643, 95011, 39655, 44045, 70733, 12051, 35842, 80396,
    40559, 64808, 44116, 67349, 243594, 104837, 66445, 240737, 39971, 13020, 177356, 40025, 50506,
    243614, 44222, 124923, 162036, 105299, 188408, 196475, 46748, 243624, 39919, 39695, 180802,
    36209, 12815, 46331, 151287, 97549, 243632, 12950, 40004, 177364, 40036, 39738, 44847, 35589,
    177392, 39749, 14926, 243649, 243664, 65344, 123679, 44088, 64925, 243695, 136514, 13446,
    13514, 236424, 36098, 54801, 46758, 139402, 62182, 136667, 188418, 36204, 39920, 243710,
    13651, 49169, 12912, 39952, 243723, 243739, 12984, 38281, 62263, 243757, 40072, 240994, 46381,
    236410, 13221, 40098, 243761, 243790, 169765, 243794, 44848, 96629, 161831, 131576, 46432,
    108995, 243813, 181346, 243834, 179096, 107400, 170806, 113143, 137187, 243851, 180959,
    243868, 40229, 48636, 217881, 102190, 166037, 243886, 170383, 243891, 243919, 236714, 41026,
    41052, 105012, 185987, 107507, 48996, 170903, 243933, 46985, 41088, 243948, 243952, 46580,
    46620, 85215, 123805, 29122, 40419, 17326, 178221, 15948, 166419, 31741, 242919, 199980,
    41266, 30475, 178815, 139175, 48578, 123288, 170137, 101695, 43013, 243971, 49158, 108836,
    243992, 13239, 40736, 40760, 46431, 244010, 222263, 244016, 36374, 14965, 16465, 46895, 40806,
    140698, 131722, 178268, 137124, 163452, 17862, 124710, 244043, 137169, 107425, 107444, 40218,
    48552, 143342, 40850, 44286, 139468, 17955, 244054, 40938, 244077, 41016, 44307, 140806,
    65222, 36541, 240757, 43216, 170895, 41073, 126004, 244083, 4620, 105656, 244100, 15550,
    44897, 46504, 55235, 168645, 164324, 96955, 55252, 237161, 167572, 83716, 96961, 131148,
    105763, 36760, 244121, 41218, 40442, 55423, 31744, 132590, 244143, 62453, 244152, 55436,
    211034, 244175, 46682, 40471, 51191, 164793, 171261, 50327, 244186, 16257, 85549, 56267,
    244207, 127035, 67392, 162068, 54909, 244210, 39765, 66510, 38352, 244227, 169976, 178970,
    40823, 178137, 115053, 244244, 244260, 105469, 125890, 187169, 65214, 43239, 239894, 110178,
    55164, 55874, 180737, 131027, 189362, 40383, 17167, 144189, 56014, 159522, 164678, 244282,
    18071, 177437, 31635, 47100, 85323, 51162, 55550, 115172, 128953, 47162, 40522, 50344, 178413,
    55561, 84240, 226728, 160886, 48979, 244296, 244311, 15220, 244323, 162198, 137444, 244350,
    164308, 46512, 17145, 206054, 17190, 151995, 31650, 244353, 181782, 196676, 149429, 244374,
    244395, 48700, 244415]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [244416, 41374, 41378, 244440, 141122, 36906, 132913, 18340, 18397, 177528, 230172, 133066,
    86214, 244458, 108469, 137873, 144836, 177569, 244469, 190975, 126494, 244493, 239971, 56650,
    244507, 144937, 244520, 197826, 244540, 98665, 237379, 145030, 244546, 244573, 244576, 244602,
    244613, 244631, 244654, 67644, 18991, 56867, 244669, 106078, 244686, 56922, 113993, 56941,
    244695, 244718, 237511, 244730, 19165, 244746, 244767, 244782, 244798, 240838, 244812, 32139,
    137922, 244826, 63850, 32172, 237610, 242521, 67666, 244841, 244858, 171778, 244865, 244882,
    177628, 177647, 19616, 237709, 237732, 244904, 47319, 244915, 244934, 87234, 244953, 19883,
    244967, 244984, 57460, 138110, 241548, 244993, 245014, 245031, 245040, 44939, 245057, 182674,
    66667, 245085, 245091, 245108, 20401, 202712, 41594, 245123, 245143, 177995, 74663, 129000,
    245163, 20634, 214120, 44417, 176230, 245175, 245194, 32697, 245212, 245224, 20933, 245247,
    44958, 153919, 245261, 57945, 110668, 167777, 214405, 245277, 245287, 245304, 214437, 245313,
    245336, 58127, 245356, 186084, 245371, 245381, 245398, 37061, 245418, 43433, 245426, 245445,
    245469, 41725, 37110, 245473, 67898, 245494, 183410, 176397, 245506, 245525, 245542, 245555,
    58697, 245580, 177672, 88921, 245586, 172899, 245601, 41805, 245619, 154685, 245634, 99171,
    89123, 37157, 183675, 33158, 245652, 245672, 245685, 44489, 245701, 120024, 187912, 120123,
    43445, 245726, 245733, 51560, 22526, 183931, 245749, 108172, 245760, 128139, 155179, 155193,
    44988, 245791, 187311, 41858, 245792, 245822, 173569, 245828, 245853, 90172, 245867, 187960,
    59365, 245882, 245895, 120727, 176462, 245906, 184178, 128308, 245932, 99538, 173863, 245944,
    245963, 23212, 245972, 245995, 59617, 246012, 246016, 23352, 246041, 246052, 23462, 48372,
    246072, 246082, 23519, 47657, 246103, 45025, 246117, 246131, 246153, 238511, 246168, 59927,
    44506, 176516, 111018, 90796, 177806, 234527, 246177, 177812, 246202, 246219, 246227, 246242,
    246266, 246280, 47701, 246288, 246315, 246328, 99771, 246347, 184796, 24131, 246363, 246372,
    47768, 121547, 91402, 42027, 45708, 166711, 246389, 246408, 246421, 246433, 44532, 246463,
    47827, 246466, 246493, 246500, 91744, 125083, 45063, 246516, 246535, 246550, 238578, 246571,
    91950, 185147, 246578, 246595, 42184, 42195, 238674, 216640, 246621, 53335, 246636, 246651,
    42290, 246662, 246677, 45095, 240927, 246692, 241042, 246710, 246727, 246739, 246767, 246780,
    242064, 246792, 157000, 45108, 60873, 185231, 42372, 246803, 246828, 246834, 246850, 246878,
    246894, 48059, 246904, 34159, 26006, 42490, 246915, 141820, 246940, 243106, 135873, 48785,
    246953, 246961, 246991, 247003, 127208, 247014, 247034, 247047, 53346, 45138, 242816, 108257,
    26520, 93785, 43526, 247064]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [48098, 48121, 9957, 48132, 34507, 26639, 10010, 48453, 48212, 34398, 10018, 48880, 48468,
    45728, 37553, 64463, 27066, 27242, 38946, 211, 27310, 10081, 34710, 46042, 38878, 38803,
    34757, 26882, 10204, 64047, 27103, 34736, 61584, 48499, 43703, 10387, 410, 34428, 43778,
    61673, 26746, 11926, 34665, 104316, 45832, 39453, 48156, 35045, 48913, 63629, 45948, 27728,
    45785, 247081, 1171, 11279, 38917, 94923, 107806, 45846, 11005, 48864, 35407, 48905, 61645,
    11284, 11009, 12318, 39624, 11308, 107045, 48481, 45967, 10783, 39235, 10553, 39127, 39840,
    46005, 27809, 39585, 180197, 108361, 12185, 11675, 11163, 35243, 1778, 11796, 39476, 11654,
    10259, 34465, 10603, 61695, 42724, 44674, 37884, 38100, 35079, 28658, 150840, 1428, 12320,
    12016, 27555, 48265, 42952, 35810, 53599, 12118, 39387, 12156, 11499, 28140, 11787, 247096,
    2922, 45887, 40531, 28331, 34892, 46696, 43937, 28393, 28122, 95562, 44802, 176015, 1748,
    130124, 5319, 46727, 247113, 62197, 36176, 237077, 82225, 13153, 139101, 48537, 13370, 12550,
    46858, 66545, 4342, 17016, 43263, 132639, 14663, 44599, 35829, 35941, 35962, 35968, 28176,
    61727, 36065, 61833, 44820, 127060, 236475, 43003, 36169, 46769, 46793, 151149, 48295, 242335,
    13148, 14097, 14142, 13185, 29791, 127002, 130495, 40783, 237112, 16569, 212491, 16667, 96807,
    46206, 65425, 15208, 50883, 46945, 55846, 46211, 247132, 15341, 46970, 130961, 236894, 46599,
    48668, 247150, 237197, 46667, 30411, 16131, 31873, 195442, 46227, 30668, 30676, 39516, 1699,
    35479, 188300, 54777, 170696, 38183, 12729, 130398, 236502, 28956, 46817, 46836, 247162,
    35613, 14060, 35623, 4073, 14936, 14078, 40092, 40688, 46389, 29825, 242347, 152189, 63755,
    169796, 95922, 54966, 12562, 56294, 36429, 17837, 181326, 40795, 247173, 247188, 153125,
    151644, 16639, 147712, 40874, 40880, 165985, 40993, 130844, 15253, 16896, 15298, 16936, 30093,
    30130, 41141, 49193, 241142, 15529, 48935, 247209, 55978, 15647, 15707, 49010, 36713, 41208,
    47061, 187529, 47086, 46650, 153530, 40494, 243360, 247222, 48705, 36874, 247237, 36886,
    247263, 247278, 18736, 247282, 18799, 86465, 18995, 247303, 240817, 247324, 247328, 247353,
    56985, 247374, 213417, 237520, 247391, 177615, 237670, 6493, 47279, 247401, 47308, 19899,
    150006, 62578, 6731, 247421, 47353, 20416, 237881, 22741, 247437, 22830, 247443, 247462,
    22909, 23036, 107672, 247476, 247488, 90500, 45681, 47623, 238476, 247513, 23571, 23597,
    247533, 63889, 247548, 247552, 47787, 247573, 62822, 156587, 24407, 42052, 24465, 9828, 42092,
    24736, 134359, 47861, 238606, 24946, 247586, 47948, 146493, 243100, 247615, 226026, 25371,
    52147, 247625, 25414, 25544, 60966, 247639, 61028, 238981, 45121, 66195, 135636, 148582,
    247659, 48071, 37430, 49095, 100489, 26277, 239405]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26669, 103006, 26597, 94, 9988, 75, 63126, 34313, 48804, 48167, 27042, 34337, 64488, 104087,
    421, 37576, 10323, 10044, 53438, 523, 10742, 46050, 116, 45864, 48181, 12279, 11943, 34571,
    157901, 64870, 63690, 10948, 115806, 125659, 61886, 27899, 11128, 63312, 2160, 188351, 36522,
    68721, 16127, 17608, 10105, 247667, 48600, 10938, 11997, 64880, 39355, 63633, 38147, 12691,
    48335, 14091, 247695, 137107, 55712, 65054, 36489, 14530, 48304, 56419, 31667, 17330, 17584,
    56508, 20217, 8469, 8552, 247702, 8648, 62712, 24356, 43459, 134383, 42209, 247727]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26597, 9988, 34313, 34331, 34357, 27042, 10040, 27084, 27148, 27294, 10105, 10241, 38837,
    44561, 26804, 10323, 42525, 10366, 523, 10742, 34558, 45821, 421, 39374, 45864, 10809, 43773,
    94347, 10585, 46050, 10276, 39296, 12279, 64880, 39540, 10948, 35454, 39999, 42767, 34571,
    247742, 10573, 35412, 11128, 35209, 39567, 12047, 11943, 108825, 36292, 13041, 39780, 40835,
    40283, 48563, 17608, 42547, 39004, 247667, 39528, 1098, 10938, 11997, 36042, 11844, 35467,
    29348, 12691, 46273, 13997, 14006, 29710, 247749, 247695, 241130, 40722, 14274, 236766,
    164513, 44880, 44241, 29940, 16683, 44303, 17969, 164591, 15241, 36545, 15350, 14530, 17039,
    36575, 35755, 17330, 16062, 16127, 31862, 17584, 47182, 18622, 191042, 41509, 41558, 41583,
    32569, 22855, 41889, 247769, 8469, 41910, 48728, 8648, 23234, 23272, 247784, 134383, 47892,
    42209, 42270, 42352, 48770, 47976, 247804]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [103006, 94, 93958, 100644, 63126, 34337, 66309, 34357, 48804, 48167, 103008, 34313, 64488,
    10040, 104087, 100802, 421, 38837, 53438, 247818, 63690, 46050, 78987, 34571, 45864, 48181,
    63312, 125659, 247830, 66351, 42716, 64870, 115806, 247849, 10282, 27899, 37857, 111878,
    137107, 188351, 68721, 17608, 56508, 47182, 44345, 10107, 42547, 43884, 115431, 80533, 28103,
    64880, 39355, 247864, 48335, 66415, 63364, 29710, 241130, 40722, 236766, 164513, 85622,
    131792, 65054, 236877, 36575, 56419, 171005, 236957, 240432, 5039, 54739, 56883, 247882,
    209809, 62547, 247889, 241153, 247906, 237982, 247769, 120692, 90270, 8618, 8648, 215508,
    240904, 243064, 62712, 134383, 243079, 239270, 61445, 247922]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26597, 100644, 93958, 34331, 43576, 34313, 48804, 43558, 34357, 27084, 104087, 42525, 38837,
    26800, 10366, 43840, 66351, 247949, 10105, 79221, 247954, 27899, 10583, 42753, 148653, 78987,
    43884, 39004, 63690, 39142, 115806, 125659, 108825, 42880, 39999, 10282, 100755, 10573, 44023,
    35412, 12292, 28103, 247982, 247849, 247984, 248007, 48563, 4576, 248017, 17608, 34558,
    115431, 30694, 80533, 53830, 95126, 10938, 43755, 29348, 247864, 29466, 104913, 241130, 40722,
    164513, 242360, 44241, 137107, 164591, 40351, 36545, 248034, 15502, 17039, 36575, 30315,
    31667, 236957, 144383, 248062, 248066, 44345, 18622, 191042, 248088, 247889, 20217, 32569,
    248101, 178601, 90270, 41910, 48728, 248121, 248133, 248152, 47892, 24883, 42242, 42270,
    48770, 37337, 221905, 248170, 248183, 247922]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [9957, 26597, 9977, 34313, 26639, 43576, 34398, 34507, 10010, 43558, 34357, 34331, 10182, 10224,
    10174, 248203, 27084, 10154, 45728, 42525, 34757, 160, 38878, 27103, 38837, 27066, 43840,
    27294, 10387, 211, 26800, 38803, 10282, 34488, 27242, 34465, 26882, 42753, 10081, 42547,
    34428, 38850, 34558, 34680, 43703, 34665, 26832, 38946, 34940, 64463, 45785, 27310, 410,
    10429, 34738, 1171, 44690, 10948, 43773, 104388, 11926, 104146, 39296, 10583, 11279, 39458,
    39092, 27516, 27887, 169492, 11675, 12156, 11308, 812, 42798, 35146, 27853, 45846, 39492,
    53830, 11844, 39453, 187494, 43642, 27365, 11009, 10573, 12185, 42724, 79640, 27728, 11787,
    39354, 39266, 27702, 635, 11221, 108361, 39127, 12292, 11163, 39840, 35079, 1098, 11499,
    28393, 39142, 39155, 43827, 11654, 38917, 43737, 35810, 12318, 35198, 35941, 28176, 108825,
    39476, 136267, 10663, 27402, 43663, 35407, 35420, 35829, 158009, 10938, 35989, 28103, 43937,
    12016, 11507, 11530, 28276, 43869, 10603, 43884, 10799, 10553, 35899, 35915, 40535, 39387,
    39528, 150840, 11997, 28358, 39540, 11832, 27548, 40564, 12106, 169670, 40048, 104913, 14097,
    35962, 28658, 43755, 39624, 12047, 44802, 177856, 62197, 35316, 39703, 39941, 14784, 177315,
    36241, 82894, 43987, 14848, 39999, 36292, 46189, 82225, 196529, 39606, 140247, 39780, 13370,
    12550, 130222, 164510, 164513, 40799, 110129, 48563, 36575, 131182, 171030, 16164, 31873,
    43336, 39004, 39235, 28491, 30702, 44023, 44061, 34892, 35100, 36042, 39870, 44102, 157974,
    130124, 43003, 42880, 80775, 13591, 46309, 35490, 2621, 127745, 170163, 43974, 39715, 28892,
    13863, 236502, 248220, 36275, 14006, 35356, 35623, 14078, 40092, 248007, 29791, 40722, 12468,
    12562, 17837, 40783, 40207, 242360, 44241, 44705, 35696, 16639, 147712, 40835, 16683, 40880,
    15208, 248232, 44303, 46945, 15241, 4338, 15498, 72638, 4578, 36577, 17097, 247209, 15569,
    30315, 41208, 41248, 16067, 248017, 39823, 248062, 30668, 16338, 5217, 30676, 248245, 35010,
    35968, 1699, 35467, 36065, 40583, 39667, 13463, 189317, 29348, 38183, 29460, 40666, 46793,
    96319, 44141, 44150, 46817, 2840, 35613, 12463, 4073, 14186, 40114, 40688, 40714, 241130,
    127002, 17789, 17793, 152189, 29872, 14274, 15001, 248260, 15009, 40165, 247173, 15046, 44880,
    151683, 16569, 170045, 248275, 143320, 84638, 164591, 16782, 40956, 16795, 40960, 40993,
    177420, 83551, 43200, 247132, 15341, 36545, 14521, 149248, 170913, 31456, 17039, 41141, 49193,
    171198, 177936, 4795, 162312, 36654, 36672, 40388, 18057, 43289, 15885, 46636, 17364, 171079,
    47086, 51143, 46667, 30411, 153545, 40494, 17608, 41311, 17626, 18165, 43317, 153022, 243360,
    247237, 196799, 18622, 18736, 191042, 248301, 86465, 114021, 41474, 6493, 248308, 248331,
    41509, 171932, 133894, 41541, 47353, 41558, 32481, 41583, 32569, 248342, 37010, 41645, 248361,
    248375, 248388, 248405, 21033, 41667, 248419, 32812, 37097, 177134, 44433, 41750, 44461,
    248442, 176405, 21745, 159858, 21883, 68934, 177687, 248450, 33114, 22078, 176416, 33291,
    41831, 173323, 22659, 22741, 248101, 41889, 177753, 22996, 23036, 41910, 248121, 187315,
    188959, 210332, 37218, 41961, 23579, 177195, 37284, 23642, 23660, 47684, 9158, 187369, 23912,
    33638, 37305, 174499, 174512, 248474, 108216, 248152, 42033, 248486, 248498, 45048, 42052,
    248523]
private theorem eq28c0 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [177847, 24481, 24503, 42092, 174716, 24736, 47861, 47892, 24883, 24901, 42242, 42270, 42352,
    37337, 248539, 221905, 25544, 61028, 175147, 34139, 37397, 42463, 248549, 248183, 26277,
    26354]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [48098, 2, 48468, 10040, 48880, 10016, 27148, 48212, 509, 45821, 10204, 48499, 142097, 39374,
    10742, 42622, 10259, 1575, 1748, 100755, 10366, 48238, 48156, 107806, 11128, 1368, 176015,
    11284, 11943, 43778, 614, 12279, 44599, 28331, 35243, 95562, 39575, 29480, 13041, 237104,
    28626, 248574, 35045, 48905, 1778, 28140, 11554, 11796, 61833, 44820, 13948, 13997, 14936,
    44876, 17969, 46211, 30130, 14530, 48935, 31527, 38425, 30200, 36697, 48668, 17330, 16127,
    16131, 31862, 248577, 44996, 22909, 8469, 90270, 107672, 48728, 24304, 24465]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [2, 43544, 34635, 109, 34784, 43618, 10366, 43597, 509, 42573, 10259, 69906, 27025, 27128,
    94936, 248602, 43778, 44011, 43604, 26909, 142097, 39374, 12277, 43691, 42596, 42622, 10204,
    107875, 26746, 175746, 44599, 28501, 1368, 35237, 34536, 107846, 27417, 34804, 39222, 160786,
    1575, 28331, 12320, 112529, 71022, 42867, 52901, 42749, 39575, 11796, 29480, 13997, 13041,
    36429, 40292, 28626, 4803, 36697, 16127, 17582, 10858, 12202, 11128, 35926, 1252, 101556,
    1778, 36020, 28598, 43819, 40624, 45450, 109685, 2768, 13948, 44195, 159215, 40254, 31527,
    152706, 15778, 15842, 36783, 16131, 31862, 152978, 248621, 44345, 44363, 118189, 6309, 171730,
    44400, 43379, 248637, 44472, 172915, 37135, 166151, 44996, 41884, 22909, 44522, 24304, 33795]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [48098, 2, 43544, 93958, 43597, 100644, 10364, 104095, 100755, 48212, 43604, 109992, 247954,
    247982, 10204, 64047, 247949, 42622, 48156, 12277, 114906, 106994, 148653, 176015, 1748,
    42749, 247984, 48499, 107806, 44011, 48905, 13948, 177045, 168667, 31862, 43778, 248574,
    28331, 28140, 44195, 14060, 14936, 195396, 237112, 248642, 83688, 36697, 15811, 48668, 118189,
    247278, 248660, 248679, 248700, 248088, 248706, 124127, 248725, 90270, 107672, 48728, 247552,
    179044]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [2, 43544, 48212, 34784, 93976, 43597, 100755, 104095, 42573, 247954, 43778, 109992, 43604,
    94049, 247949, 142097, 94936, 248602, 48905, 106994, 44011, 12277, 43691, 42596, 42622, 45215,
    107875, 109192, 79244, 39222, 45371, 1368, 44674, 71022, 11173, 42749, 39575, 178991, 34536,
    42841, 107846, 27421, 107806, 175746, 112529, 107977, 42867, 95560, 52901, 43819, 107904,
    29480, 45317, 109685, 13948, 152230, 73352, 4803, 48668, 31862, 160786, 101556, 36020, 28598,
    45408, 45450, 177965, 177045, 13997, 44195, 159215, 241390, 248642, 168667, 83688, 50262,
    15778, 177441, 36783, 17582, 152058, 44363, 84289, 248660, 248088, 44400, 47407, 248637,
    248749, 44472, 172925, 178999, 37135, 166151, 166166, 173295, 248752, 248778, 107672, 48728,
    248790, 44522, 179044, 24304]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [48098, 103006, 48132, 93958, 43576, 34357, 100644, 48453, 48804, 43558, 48212, 34398, 103008,
    64463, 38946, 247949, 27310, 107822, 148653, 10387, 42753, 104087, 37553, 64047, 10364, 43703,
    66351, 42525, 100755, 27103, 78987, 107875, 34757, 43778, 34665, 34428, 48499, 11926, 79221,
    991, 248805, 476, 45785, 79514, 169494, 63629, 180297, 45846, 248827, 63690, 248845, 27899,
    103361, 64120, 125659, 53871, 111538, 128497, 180199, 107806, 10608, 112555, 247982, 108825,
    64730, 39127, 28103, 39624, 148968, 10282, 248850, 42724, 28331, 95126, 111848, 115806, 42952,
    43884, 158009, 1171, 11973, 107977, 48905, 11499, 80434, 243147, 42547, 79374, 64781, 108361,
    28051, 53993, 44802, 49660, 123539, 3793, 45887, 115431, 45967, 53982, 80340, 80084, 35829,
    79696, 12292, 44674, 61727, 71022, 28716, 248876, 247849, 239617, 36145, 36169, 66415, 247984,
    66484, 29791, 242298, 14301, 139105, 43263, 47061, 117245, 44345, 35010, 35420, 40531, 125708,
    1699, 243332, 61833, 109628, 189317, 247864, 170696, 43003, 80775, 101181, 248884, 36275,
    242335, 30924, 14060, 101825, 40092, 123336, 82391, 35371, 40114, 241130, 40722, 63755, 12550,
    164246, 125747, 237112, 31165, 164562, 180964, 56328, 131959, 83551, 130844, 247132, 65512,
    179526, 83605, 15502, 36575, 15824, 65678, 48668, 17349, 144383, 64240, 30411, 236983, 124896,
    186726, 30668, 248574, 44599, 105281, 80711, 236737, 181244, 101667, 64834, 248911, 46769,
    62174, 248925, 248937, 101928, 170762, 242360, 44241, 85622, 97730, 212491, 84583, 170007,
    143324, 44303, 164599, 55119, 248949, 137298, 248974, 209240, 108050, 49193, 241140, 194262,
    247209, 236896, 168667, 181073, 162314, 144203, 161465, 18057, 15842, 31667, 83907, 181740,
    40494, 43336, 201542, 243360, 86316, 56598, 18602, 171636, 248988, 18736, 248301, 248088,
    240787, 249006, 249012, 106009, 247303, 247882, 242952, 249025, 249052, 56985, 249062, 247374,
    249073, 237520, 247889, 6493, 241099, 221721, 62603, 229144, 241153, 6714, 213977, 249095,
    44400, 242567, 20505, 237881, 179196, 243254, 22659, 22741, 249104, 237954, 249130, 248101,
    178601, 179202, 249151, 249164, 120692, 90270, 249169, 107672, 51657, 247488, 248121, 187315,
    248133, 240904, 249189, 247511, 249200, 249221, 59942, 62712, 111053, 247533, 178703, 24157,
    99884, 249239, 108216, 249249, 247573, 45048, 42052, 100016, 91607, 134116, 249267, 77557,
    249289, 249307, 249323, 249336, 249347, 238606, 219736, 249375, 249381, 247615, 226026,
    238878, 60818, 146587, 248539, 60966, 249395, 92733, 249417, 249426, 93142, 249447, 242779,
    242795, 176920, 249457, 106939, 157578, 247922, 78766]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9957, 48121, 94, 63126, 26639, 10010, 48167, 66309, 38878, 48468, 45728, 100802, 63116, 10107,
    100823, 38837, 27066, 64488, 34710, 69982, 34736, 38917, 125486, 410, 61673, 104316, 27728,
    26882, 38100, 103381, 247830, 109359, 10783, 247081, 35407, 35941, 37884, 13544, 38803, 61584,
    109257, 107241, 12318, 30710, 35079, 46696, 48913, 11796, 11654, 17016, 53438, 10259, 34465,
    94923, 66356, 35810, 247738, 94689, 48181, 129956, 64870, 53831, 64880, 43937, 12016, 95562,
    176015, 27809, 48265, 247113, 139101, 46858, 40783, 55846, 68721, 31873, 30676, 28658, 29296,
    36065, 101130, 130124, 127060, 149144, 62197, 63364, 46817, 82972, 82190, 82225, 35623, 14936,
    14078, 40688, 151644, 65425, 40351, 30130, 48935, 49010, 36713, 241020, 236957, 56162, 117891,
    62547, 150181, 6731, 247906, 22830, 237982, 23036, 8618, 8648, 215508, 173911, 120913, 174499,
    62822, 42092, 238556, 134383, 249472, 243100, 60909, 241889, 247639, 239270, 26277]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [9957, 34507, 48121, 34331, 26639, 34313, 111566, 38878, 45728, 27084, 27066, 38837, 26800,
    109192, 34710, 61673, 26746, 249497, 11675, 10583, 104316, 48156, 247818, 39453, 128536, 410,
    107846, 10603, 48913, 79177, 26882, 27887, 10553, 10573, 12318, 35407, 35941, 11163, 44011,
    39004, 12185, 35079, 79638, 12016, 39142, 42880, 13370, 34465, 38917, 247742, 11009, 30694,
    44023, 53830, 1098, 35962, 43937, 176015, 158058, 11787, 11654, 247113, 249507, 194019, 82225,
    14097, 139101, 130222, 195396, 40783, 151644, 15208, 48563, 4576, 171198, 36577, 105811,
    31873, 30676, 136267, 35810, 54056, 43755, 53888, 95562, 36065, 29348, 62197, 39999, 46817,
    48295, 4073, 14936, 14078, 104913, 40688, 127002, 54587, 12562, 178275, 40880, 164591, 40960,
    248034, 30130, 249530, 236894, 248642, 49010, 36713, 30315, 187529, 248062, 248066, 128960,
    191042, 248706, 32569, 41918, 37218, 174499, 248474, 248523, 42092, 24883, 42270, 243100,
    238833, 48770, 221905, 247639, 61028, 26277, 249543]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [111267, 94, 48167, 63126, 93925, 34331, 45728, 111566, 124445, 125486, 163744, 61673, 100823,
    63116, 136437, 104316, 34710, 80076, 64152, 64054, 107241, 64488, 109192, 249564, 239552,
    94727, 79177, 125513, 66356, 64766, 129956, 37884, 48265, 511, 193427, 247738, 249581, 48181,
    30710, 106994, 68466, 95322, 48947, 109359, 170631, 101130, 139101, 69982, 136266, 136315,
    48913, 95562, 176015, 149144, 81788, 62197, 110011, 46858, 195396, 151644, 249584, 239700,
    16641, 48563, 116989, 84800, 132093, 248642, 241020, 236957, 56162, 117891, 139158, 105206,
    105811, 249601, 30676, 118323, 249631, 243189, 249635, 201947, 249661, 150181, 243398, 248331,
    249668, 19863, 249680, 238556, 249700, 247639, 205159]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [49203,111267,2]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49203, 2, 9977, 43544, 93976, 93925, 93958, 43576, 48212, 100644, 10154, 108345, 43558, 34357,
    10010, 27084, 34488, 247949, 107822, 100755, 34757, 66351, 109192, 148653, 10429, 169407,
    45785, 78987, 34331, 106994, 169418, 100669, 26800, 34428, 10282, 11926, 42547, 128536,
    111566, 107846, 107875, 43703, 247954, 43827, 34558, 104095, 410, 187494, 49368, 79842, 10387,
    34680, 79177, 43778, 27402, 45371, 163354, 28700, 43663, 11009, 53830, 79640, 107904, 103080,
    27421, 248602, 44011, 48905, 109992, 107806, 12318, 35899, 39142, 12106, 43884, 42724, 43755,
    196529, 11242, 79600, 44023, 80084, 35829, 40535, 95126, 95560, 52903, 49660, 36241, 249724,
    178796, 44205, 53982, 30694, 39127, 35915, 12292, 97319, 80639, 35989, 28103, 101015, 71022,
    104096, 28598, 178070, 177022, 178084, 180487, 44150, 249733, 169670, 248220, 55636, 46817,
    30924, 14097, 195396, 164513, 110129, 178991, 248642, 168667, 30315, 48668, 187529, 178384,
    98297, 29193, 249759, 84289, 68466, 35420, 79696, 49904, 101556, 112529, 44072, 36042, 178253,
    170709, 35490, 39941, 52938, 177342, 107999, 44141, 170163, 104875, 39715, 28892, 39999,
    177045, 169707, 151360, 175816, 180818, 104913, 40092, 152230, 15001, 170762, 129186, 16528,
    163195, 85622, 187788, 178275, 170826, 249762, 84638, 46945, 48563, 177420, 130863, 175964,
    209240, 241390, 15502, 108050, 36575, 111602, 36577, 15596, 83688, 177976, 149280, 40388,
    43289, 178352, 31667, 15885, 249778, 177441, 36831, 248062, 40494, 179126, 243360, 128022,
    249800, 47407, 128049, 249818, 248637, 119524, 248741, 249825, 177134, 41746, 172685, 188836,
    172925, 179181, 154874, 89244, 249847, 249859, 41831, 155077, 249882, 249902, 179196, 249919,
    249920, 178566, 186541, 179202, 90270, 41910, 107672, 187315, 108192, 60000, 187340, 249947,
    178703, 33638, 24157, 108216, 121600, 45048, 232524, 248523, 177847, 24495, 174708]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [48453, 34398, 10364, 9957, 26639, 123103, 160, 64047, 26882, 44690, 124538, 11163, 35140,
    249967, 11936, 34665, 79116, 1171, 27103, 34465, 12156, 12016, 46309, 43987, 48499, 476,
    108361, 11675, 1098, 11499, 27548, 14784, 13863, 236502, 46189, 15842, 248574, 12277, 35941,
    44674, 82894, 14848, 237112, 147712, 40835, 40880, 15208, 188479, 181430, 151863, 247209,
    15569, 102279, 248245, 249977, 32812, 37097, 176405, 177687, 166166, 249988, 110882, 237881,
    102711, 237954, 177195, 47684, 9158, 187369, 249239, 179044, 248486, 42052, 42092]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [78795, 9965, 26639, 103099, 43597, 178926, 94049, 44690, 108797, 27103, 64047, 112290, 160,
    175727, 79116, 34665, 42841, 115555, 175746, 11675, 11499, 12016, 27548, 46309, 26832, 34536,
    108361, 11163, 12156, 36020, 80475, 178933, 13863, 169637, 151467, 159215, 17364, 36783,
    12277, 35941, 101627, 14848, 178052, 46189, 17923, 170045, 40880, 15208, 16959, 151863,
    247209, 162333, 30602, 249977, 41667, 32812, 37097, 177687, 99127, 250002, 22195, 166151,
    173207, 183893, 109118, 179013, 177195, 47680, 187369, 91141, 179044, 42092, 193300]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48453, 34398, 103099, 94253, 100713, 178926, 94049, 123103, 64047, 10364, 163707, 100696,
    104323, 128497, 124538, 79116, 66322, 150310, 107890, 115894, 249967, 11936, 63227, 79074,
    79508, 46309, 48499, 104289, 64766, 95002, 108361, 15842, 175992, 186726, 115555, 28051,
    44674, 95511, 45317, 43987, 104881, 217779, 46189, 237112, 239700, 164562, 105443, 181430,
    163236, 151863, 247209, 83868, 83907, 105206, 249601, 249977, 119025, 168986, 99127, 166166,
    250022, 110882, 237881, 102711, 237954, 120692, 249169, 250038, 91141, 249239, 42052, 193300]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [78795, 45166, 94253, 103099, 94348, 178926, 94049, 10364, 100696, 104323, 66322, 108797,
    112290, 107890, 79074, 175727, 79116, 115894, 100809, 42841, 94851, 36020, 179063, 169637,
    115555, 104289, 80490, 64766, 95002, 104470, 81195, 151248, 178933, 13863, 101363, 178009,
    97018, 175992, 49345, 112128, 12277, 101627, 80475, 38213, 81177, 250052, 50047, 14848, 82023,
    116818, 97680, 159201, 239700, 147711, 164562, 125863, 105443, 40880, 15208, 16959, 83593,
    151863, 162333, 179593, 178188, 179113, 113510, 105199, 105206, 248245, 250075, 182872,
    119025, 58134, 41667, 99127, 173207, 59114, 102711, 174105, 187578, 187369, 178721, 250088,
    179046, 42092]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [111267, 111285, 126916, 66872, 37519, 63064, 78795, 34405, 48453, 63126, 26639, 94, 48167,
    43568, 64463, 100823, 37642, 78893, 103008, 94354, 112096, 126941, 45727, 34675, 125513,
    125500, 38850, 111327, 26720, 34926, 79136, 108287, 64152, 111538, 100696, 123073, 107875,
    64033, 26798, 10282, 123103, 111520, 104544, 109459, 104378, 11555, 45934, 109341, 39585,
    80050, 129871, 124892, 39261, 42679, 250106, 236326, 80262, 250125, 242279, 125173, 94880,
    125227, 148968, 11633, 236359, 103248, 42689, 79210, 66356, 109257, 243162, 125198, 94970,
    142774, 79310, 111310, 48872, 104358, 64054, 136315, 107241, 239552, 123166, 94513, 136266,
    37952, 42952, 115951, 100908, 136437, 124923, 103293, 64766, 64167, 46127, 115871, 28515,
    95147, 123254, 64933, 124609, 44022, 136415, 108375, 48947, 104600, 95521, 95322, 80533,
    48600, 28555, 39643, 43897, 107061, 39840, 43691, 43937, 115905, 111856, 64396, 28092, 101066,
    123198, 64880, 95384, 101015, 96137, 104541, 64790, 95560, 250139, 81651, 80233, 36005,
    149932, 116623, 127013, 139085, 29460, 242000, 80753, 250153, 116748, 124968, 81527, 149942,
    147248, 250172, 124954, 101150, 149144, 61868, 112346, 143044, 127741, 108027, 40722, 123620,
    38352, 116760, 164467, 109760, 40605, 239761, 101667, 40642, 81788, 110011, 250190, 250204,
    95725, 250215, 126978, 250225, 29596, 250241, 250265, 250284, 81983, 82889, 116270, 250289,
    108407, 111438, 65344, 44848, 123687, 101906, 123363, 142986, 250314, 250329, 82576, 170023,
    149171, 250347, 83395, 82622, 126200, 223031, 123772, 65489, 250358, 239720, 149956, 125936,
    250372, 180993, 250397, 111603, 149106, 136667, 39695, 103571, 54816, 124629, 97514, 101340,
    161865, 123646, 243664, 250405, 123652, 123679, 201236, 103750, 126085, 95937, 46867, 239665,
    83100, 117515, 84465, 147649, 127079, 250420, 143854, 137120, 126103, 117606, 127093, 102001,
    123379, 97740, 85640, 147704, 137216, 65406, 56313, 105438, 250444, 127317, 125883, 125272,
    39806, 250463, 97986, 140770, 110160, 250468, 144049, 137401, 190403, 68463, 126256, 117817,
    127104, 17051, 250484, 250502, 98060, 84976, 250527, 105706, 178337, 189901, 250532, 85783,
    63455, 241402, 147519, 148786, 83773, 144225, 221434, 14569, 56074, 187513, 242463, 69073,
    110276, 187808, 18080, 124990, 244125, 188371, 181548, 38477, 241020, 178221, 83990, 250545,
    101502, 206120, 117245, 117891, 139540, 85840, 29214, 250574, 85443, 250578, 250603, 137672,
    132775, 123479, 103478, 74085, 50344, 241448, 123500, 74117, 123518, 124804, 250608, 250625,
    250644, 113016, 53024, 111878, 242360, 242443, 83230, 85654, 178275, 104994, 125855, 96855,
    250661, 96915, 124744, 62313, 16937, 250682, 105632, 247209, 131037, 178334, 194276, 17143,
    107520, 102220, 250702, 177976, 15613, 65653, 83731, 137503, 137506, 161465, 40389, 31587,
    85807, 36734, 111677, 29122, 118156, 36790, 124994, 64254, 250716, 137540, 123856, 102318,
    250726, 250739, 85385, 4956, 218145, 62501, 209712, 117904, 111619, 82785, 85553, 150113,
    116594, 84309, 66633, 113552, 138880, 150131, 250762, 250773, 250793, 250815, 144652, 250828,
    250832, 41378, 141122, 125302, 250858, 149989, 250868, 86055, 250882, 250907, 250916, 118226,
    250938, 137833, 149488, 56533, 250946, 86247, 118300, 108469, 111962, 144858, 249631, 98623,
    126490, 18586, 86352, 123988, 124012, 118455, 250963, 250984, 86439, 65821, 251002, 251012,
    251037, 244573, 251048, 86465, 251059, 251072, 113893, 251093, 251107, 138897, 240803, 251126,
    244686, 251150, 86666, 251165]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [86700, 243224, 251168, 251196, 251202, 251218, 249661, 150181, 251233, 251255, 251273, 86945,
    86972, 145581, 145646, 251283, 251296, 243247, 145749, 244915, 251317, 251338, 19863, 150194,
    251351, 244967, 124051, 110582, 87342, 242045, 251369, 62578, 146046, 124106, 251381, 251392,
    251419, 251436, 251448, 219040, 237828, 251459, 251472, 148355, 251490, 247420, 251509, 66678,
    251528, 251538, 38621, 134045, 87724, 251567, 251577, 153939, 251594, 251600, 251623, 227304,
    251645, 124137, 251662, 251678, 172475, 245336, 88285, 251683, 251706, 251717, 191915, 251732,
    127181, 110731, 88392, 251756, 251771, 179167, 245418, 43433, 58253, 110763, 251787, 251803,
    251811, 251839, 251849, 109072, 251866, 251876, 251895, 251906, 251928, 37087, 251948, 88676,
    251953, 88694, 251970, 251992, 252010, 252019, 67926, 252047, 252060, 245533, 252073, 252095,
    183478, 252101, 252121, 252143, 252144, 252164, 7931, 252176, 252204, 252211, 246489, 252228,
    138932, 252249, 185045, 134213, 246535, 252263, 24797, 124284, 252284, 252291, 149700, 252319,
    92222, 252328, 128419, 122050, 150208, 52047, 252351, 78192, 252358, 124290, 243409, 252374,
    252398, 252402, 252430, 185236, 134885, 252436, 252457, 252477, 252485, 252498, 252517,
    241889, 252533, 92685, 92782, 252544, 252568, 252589, 126840, 52235, 126860, 252597, 252618,
    241907, 252629, 149801, 149816, 252643, 52428, 64363, 135705, 135781, 26101, 252662, 124307,
    252683, 135909, 138598, 138615, 150232, 239365, 252694, 108698, 124330, 217409, 124354,
    233467, 127239, 252718, 106939]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [103006, 69642, 100644, 34357, 48121, 78810, 37553, 123051, 63116, 78867, 64477, 230, 111817,
    103080, 64488, 34736, 252721, 34785, 252737, 45728, 123069, 38801, 37613, 139056, 124445,
    34457, 125486, 66380, 37625, 64651, 27111, 103033, 37576, 69882, 10343, 258, 45864, 157825,
    236385, 27869, 45892, 79393, 70067, 10240, 69747, 66960, 48181, 53713, 11467, 27648, 157909,
    136419, 104389, 115680, 129757, 10875, 103375, 94988, 79541, 63629, 148694, 79914, 252762,
    123132, 103068, 10446, 61673, 63607, 53954, 44756, 136338, 80252, 64669, 129956, 125644,
    38102, 227841, 142757, 104316, 66332, 28331, 80512, 42647, 66994, 123225, 68399, 109359,
    61783, 123235, 54024, 101636, 28726, 64703, 46050, 115622, 64870, 80574, 136932, 125769,
    112555, 49930, 28393, 61794, 61822, 125784, 37972, 39878, 116063, 126961, 63737, 226564,
    101316, 139101, 130247, 137345, 65561, 66470, 103495, 100982, 28491, 128637, 101214, 64906,
    28716, 64110, 130124, 136559, 241213, 36131, 123304, 158314, 252781, 46309, 13775, 116238,
    125797, 54332, 125256, 136477, 81482, 149014, 67452, 46858, 29872, 244016, 137033, 14301,
    239852, 236649, 118036, 126148, 74457, 222946, 139468, 139104, 98010, 126209, 130818, 170382,
    41029, 41042, 56389, 67216, 240756, 15414, 241370, 252786, 147779, 243933, 149255, 117831,
    143427, 83635, 243180, 98160, 241422, 61970, 83837, 31793, 149333, 139158, 124785, 137688,
    61753, 44599, 42724, 12228, 54078, 48617, 103312, 80438, 95677, 103381, 37905, 81698, 1908,
    252811, 197575, 136651, 142867, 252825, 158962, 123327, 252846, 206397, 69032, 54127, 14822,
    28848, 54137, 96357, 252851, 13877, 178102, 13158, 73058, 96629, 117461, 72201, 71493, 236795,
    241247, 137148, 85622, 117649, 102105, 56328, 131933, 126178, 118058, 241275, 5417, 48562,
    73577, 243919, 144014, 252865, 137298, 31310, 252888, 125967, 197662, 125996, 132044, 30130,
    149245, 65600, 167180, 31483, 242188, 15515, 137444, 48935, 5569, 144143, 38062, 252907,
    132183, 66612, 235695, 18039, 159522, 17262, 31613, 18055, 144250, 131204, 126304, 47061,
    132421, 252926, 149315, 236947, 16002, 126033, 47135, 132620, 227825, 56162, 252933, 85364,
    35787, 123878, 252945, 137582, 56197, 62481, 137622, 103853, 233824, 252961, 138858, 252983,
    30668, 5268, 237033, 252997, 237344, 253010, 253029, 253050, 86733, 133491, 106119, 213462,
    253057, 253079, 138006, 237746, 126545, 146073, 20188, 20329, 66649, 253097, 253111, 241566,
    253121, 253150, 253152, 253177, 253187, 253205, 58012, 253217, 253234, 253254, 253269, 183189,
    253285, 253308, 75497, 253324, 253333, 253358, 245469, 253364, 214494, 58425, 7622, 253379,
    253406, 187253, 172818, 7892, 253420, 91891, 253435, 149687, 121923, 111126, 253444, 253470,
    92161, 253475, 253499, 92489, 25414, 122305, 138324, 135061, 253512, 233258, 146902, 142647,
    126908, 125113, 253533, 93587, 61330, 149868, 93624, 127208, 136065, 205263, 138700, 168315,
    241951]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [48098, 124426, 10143, 124483, 69842, 10018, 136216, 61584, 242, 10449, 562, 129720, 44558,
    53611, 11328, 69783, 129702, 129737, 436, 193428, 27328, 129980, 114822, 11284, 26882, 10523,
    61645, 53701, 124504, 125152, 11441, 125527, 69763, 69909, 36021, 44774, 1743, 1340, 109628,
    243351, 72638, 126392, 53982, 1815, 63310, 5298, 54032, 142745, 147604, 130382, 55588, 46769,
    139410, 253545, 236433, 118017, 15322, 4602, 46511, 56432, 139129, 36672, 132341, 253556,
    131515, 126406, 62038, 63509, 144803, 239962, 19128, 137998, 133674, 242051, 242075, 138571,
    242082, 239356, 253577]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [10010, 34331, 48804, 34398, 38783, 243487, 10018, 10449, 35010, 129720, 562, 53512, 34984,
    253588, 176825, 53697, 69783, 44558, 10523, 1475, 37884, 44774, 253614, 114822, 11328, 104063,
    100792, 53655, 27421, 1743, 48481, 164625, 31273, 44656, 35079, 80369, 79626, 36021, 79970,
    12055, 46296, 253617, 243351, 72638, 171215, 18071, 63509, 69909, 53982, 70697, 53783, 63310,
    40559, 28576, 54032, 64953, 11441, 80999, 80677, 46769, 50443, 253637, 13852, 143100, 67470,
    253545, 139435, 143135, 236433, 107386, 179096, 84681, 241357, 137276, 170389, 111661, 4602,
    29056, 65622, 36672, 132341, 253556, 19128, 62573, 118883, 7096, 253656, 7421, 21222, 253678,
    253684, 253707, 253726, 122066, 138312, 243442, 242779]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [48098, 124426, 94136, 124483, 10143, 34337, 69846, 10018, 48804, 136216, 26906, 562, 70063,
    70276, 94082, 129702, 129737, 129720, 53611, 114822, 125739, 26882, 44774, 53701, 124504,
    125152, 139323, 82468, 82489, 125527, 69909, 11162, 28256, 36021, 79970, 1743, 79819, 61647,
    142745, 109628, 253731, 150079, 69763, 69923, 70206, 107959, 79624, 61727, 123526, 151014,
    115811, 54032, 109423, 115849, 55594, 123336, 143100, 116778, 139410, 139435, 243351, 125890,
    118092, 150098, 53127, 113311, 46511, 56432, 139129, 132341, 132594, 139141, 97072, 253556,
    126392, 84188, 131515, 126406, 149094, 62038, 63509, 97218, 62573, 137998, 124079, 142546,
    146210, 253750, 122396, 138571, 253763, 122849, 253577]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26695, 34331, 48804, 34398, 38783, 94136, 78829, 69842, 70037, 53512, 70276, 129720, 109271,
    1475, 111336, 100792, 115407, 79116, 109192, 53655, 178042, 125739, 95496, 188398, 165976,
    94817, 210917, 81679, 82489, 70206, 123172, 97303, 80369, 79624, 79970, 1742, 124504, 109628,
    253731, 123574, 44150, 150065, 54967, 124752, 72555, 108050, 46511, 105726, 181100, 112866,
    70578, 70697, 53783, 95257, 11441, 195290, 46769, 56273, 123336, 143100, 67470, 139435,
    143135, 107386, 243351, 102076, 73390, 125890, 84681, 180981, 164625, 40304, 170389, 150098,
    161973, 113311, 107545, 102249, 186443, 253556, 116569, 18145, 126392, 126406, 253785, 253796,
    253816, 253829, 253854, 142546, 7029, 32731, 154412, 58672, 122066, 242075, 253867, 122396,
    243442, 242779, 139255, 253763, 122849, 253577]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [103006, 34331, 34398, 100644, 26695, 34357, 93958, 38783, 48804, 34710, 37553, 63116, 111809,
    64488, 34785, 10182, 124445, 125486, 100792, 511, 38886, 10343, 104087, 61673, 48157, 34691,
    66332, 45864, 236385, 43663, 37731, 95677, 161248, 35010, 1475, 71026, 104389, 109271, 48181,
    111336, 94817, 100755, 129956, 104316, 112189, 109192, 10875, 54028, 42660, 53871, 64730,
    69989, 79313, 27648, 103361, 53954, 79626, 49930, 236310, 123132, 108361, 123172, 97303,
    54078, 95257, 37972, 125739, 28491, 44744, 61822, 80434, 1695, 28716, 39878, 126975, 208997,
    139435, 96629, 244016, 107386, 66470, 53982, 64870, 12228, 28331, 111848, 80369, 40559,
    104096, 109628, 243147, 63737, 253881, 46769, 39919, 123574, 82879, 123336, 35371, 73042,
    81482, 170730, 143135, 180964, 74457, 164625, 107486, 170389, 175950, 67216, 65561, 159394,
    103495, 115750, 42724, 53783, 12051, 253898, 253731, 130398, 67349, 13775, 116238, 253918,
    54324, 29872, 137033, 14301, 243351, 102076, 109843, 128928, 84681, 118058, 73581, 40304,
    29990, 137298, 31310, 253934, 161973, 108050, 170927, 237161, 65636, 18071, 102249, 186443,
    252945, 228417, 112866, 97245, 112286, 44822, 253951, 81159, 46309, 12786, 104839, 253967,
    101316, 194054, 97549, 81997, 107315, 96357, 253968, 36322, 67470, 29898, 228244, 85622,
    236814, 137169, 239700, 236649, 179492, 180981, 48562, 118073, 144014, 252888, 170436, 30130,
    149255, 117831, 236896, 181073, 143463, 131152, 15694, 237178, 159522, 110289, 109926, 47061,
    252926, 137522, 253996, 236957, 16002, 47121, 56162, 139158, 105206, 30467, 18145, 252961,
    3624, 30668, 144808, 254010, 190975, 252997, 253796, 253816, 237344, 213268, 110437, 230430,
    18973, 243390, 254022, 253829, 242974, 243398, 230545, 254044, 254055, 110570, 254069, 254085,
    254106, 240474, 254121, 66649, 148837, 241153, 87590, 182725, 118883, 213994, 171955, 241566,
    254137, 254158, 253187, 75190, 58149, 58171, 183189, 32731, 21160, 75497, 254164, 254185,
    254205, 172727, 254219, 172818, 7892, 202924, 254232, 100088, 125083, 249336, 134465, 254250,
    25220, 122136, 156942, 25414, 254266, 122305, 92733, 122396, 243442, 254287, 253512, 254300,
    93244, 142647, 242779, 139255, 127208, 136065, 242816, 254306, 243470]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69642, 78810, 78867, 68223, 43778, 66380, 252721, 27111, 157825, 37576, 180185, 103033, 252737,
    230, 38801, 10240, 254320, 53512, 53655, 79393, 11467, 69747, 253588, 63607, 64669, 11431,
    79541, 148694, 79914, 103068, 45728, 68240, 61645, 48481, 34736, 34665, 176825, 27421, 125644,
    37884, 125784, 142757, 11441, 139101, 258, 562, 222464, 115622, 70067, 101636, 68399, 63629,
    80252, 49561, 130272, 46296, 236433, 131824, 31273, 44558, 100982, 44656, 38102, 125771,
    123235, 180325, 44756, 44774, 1743, 165976, 109359, 13852, 242298, 118036, 131887, 56389,
    240756, 137345, 241370, 181039, 171168, 65622, 63509, 236379, 61753, 254342, 80574, 42647,
    136932, 61783, 12016, 103381, 46050, 130124, 142867, 176857, 123327, 136477, 14186, 96525,
    253545, 46858, 117461, 102105, 241293, 125967, 125996, 149245, 43263, 243180, 48935, 29056,
    38062, 220431, 18039, 144250, 131197, 131204, 83837, 17349, 149315, 31793, 233824, 18812,
    254358, 19128, 19421, 62573, 126545, 146073, 207142, 253097, 254371, 58012, 253269, 75465,
    254384, 253333, 7529, 254413, 254423, 253678, 238606, 240927, 92489, 238857, 134841, 138324,
    254436, 254458]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [48098, 38762, 48212, 37545, 43558, 34375, 230, 43778, 48481, 80076, 157825, 63607, 61645,
    45728, 34665, 44802, 12635, 193427, 158009, 104217, 109359, 139101, 106994, 286, 63629,
    254475, 243624, 46381, 150065, 70578, 128637, 35829, 254486, 11702, 188398, 44756, 38977,
    105299, 243761, 242298, 54967, 131887, 181038, 85156, 62063, 63509, 43908, 79696, 44664,
    28248, 109993, 44774, 37905, 39667, 254501, 46858, 195396, 84526, 105443, 162191, 181414,
    44307, 116989, 137345, 239894, 46466, 125967, 46985, 43263, 4620, 171168, 17167, 138845,
    85215, 17326, 47041, 41218, 97034, 97066, 5268, 249601, 30676, 62077, 239953, 18812, 249635,
    240787, 237520, 124125, 207142, 242559, 242647, 238606, 242671, 240927, 238857, 254436, 34145,
    93642]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [69642, 48212, 78810, 108345, 94136, 78867, 78829, 68223, 123069, 64651, 66380, 180185, 230,
    157825, 252721, 27111, 103033, 252737, 38801, 10240, 11467, 69947, 69882, 45892, 79541, 80076,
    69742, 69747, 52585, 115607, 63607, 123225, 178042, 79914, 115680, 34736, 45728, 115407,
    79108, 125644, 101636, 68399, 142757, 175779, 53713, 150065, 103068, 42647, 188398, 81679,
    46296, 139101, 71425, 82489, 115622, 70067, 70578, 94617, 125769, 109993, 125784, 44756,
    79970, 109359, 116063, 254526, 130247, 196549, 125890, 41029, 240756, 137345, 252907, 181100,
    254486, 254342, 80574, 44656, 64703, 130124, 197575, 123304, 125256, 136477, 14186, 127002,
    73058, 110070, 54967, 117461, 73390, 102105, 83475, 124752, 125967, 125996, 72570, 147779,
    149245, 243180, 48935, 107545, 144250, 126033, 253556, 123878, 116569, 138858, 84247, 254535,
    254557, 254561, 146073, 253097, 254589, 7029, 254598, 253333, 253364, 88749, 91746, 121923,
    122066, 92489, 254621, 122849, 254633, 185697]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93925, 69642, 48212, 78810, 108345, 93976, 78867, 94136, 94235, 180185, 94463, 69742, 286,
    64651, 230, 103033, 669, 38801, 123225, 10240, 69947, 11346, 80076, 101214, 193427, 254646,
    79108, 68240, 27421, 169560, 49561, 82489, 106994, 115407, 52585, 94727, 109993, 79970, 80023,
    254475, 73056, 38917, 100669, 100836, 70578, 61753, 44664, 136932, 104217, 63629, 48244,
    180421, 110070, 54967, 117461, 196549, 118044, 125890, 3111, 72570, 181100, 254662, 79013,
    45220, 43908, 11702, 44072, 39667, 96174, 81679, 254682, 123327, 254688, 44150, 96372, 136477,
    101840, 127002, 123700, 169968, 105443, 254709, 116989, 125967, 105587, 125996, 209240, 51001,
    194262, 48935, 220431, 144250, 17326, 41218, 97066, 31893, 254358, 254723, 254749, 19421,
    254755, 118788, 124125, 207142, 254781, 254793, 21023, 254807, 75465, 254384, 88749, 254824,
    253690, 254846, 254862, 122066, 254873, 240927, 228896, 146587, 254621, 122849]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69642, 100644, 38783, 48121, 48804, 78810, 37553, 94136, 64509, 123051, 78867, 34736, 26906,
    94313, 34785, 78829, 230, 111817, 69846, 123069, 69947, 252721, 38801, 69742, 69747, 125124,
    124445, 115407, 64651, 103033, 100792, 69882, 100755, 79116, 61673, 69956, 70067, 69794,
    66332, 78962, 139056, 236385, 178042, 48181, 70276, 115680, 10240, 189254, 70037, 10875,
    125152, 70228, 94107, 125622, 109271, 27648, 80512, 79541, 111336, 124504, 123132, 125527,
    103361, 94988, 44756, 79914, 94817, 11346, 103068, 39005, 63607, 123225, 44809, 125212,
    136338, 109423, 95214, 70329, 104389, 103334, 42647, 125644, 79624, 227841, 101636, 142757,
    80023, 70192, 94617, 125769, 95257, 188398, 61822, 54028, 39878, 3734, 64703, 125739, 109192,
    115607, 54078, 80406, 125784, 68399, 11393, 116063, 126961, 82468, 115622, 66470, 70578,
    53954, 61753, 80574, 95496, 28331, 123235, 80369, 112555, 70554, 70563, 123526, 115811, 95407,
    1742, 115849, 70459, 254892, 109628, 130124, 81698, 127060, 136559, 195290, 254907, 123574,
    117414, 124662, 29872, 82489, 126148, 74457, 73529, 150098, 97303, 101214, 61727, 70854,
    80438, 71026, 95677, 79970, 37972, 109359, 64110, 97344, 81679, 64816, 112944, 62152, 254915,
    253731, 110021, 125714, 123304, 226564, 81911, 101316, 187075, 44150, 136477, 150065, 254936,
    81482, 143100, 116778, 54967, 244016, 254956, 73301, 72309, 102076, 236647, 84681, 85672,
    50911, 124752, 126209, 170382, 41029, 31310, 240756, 72555, 73788, 126285, 3278, 117831,
    143427, 83635, 46511, 236897, 105726, 65622, 252907, 65636, 181100, 143581, 36683, 47135,
    97072, 123878, 137582, 117327, 103493, 108360, 123172, 70697, 44599, 80364, 95663, 48617,
    112400, 127047, 241213, 193987, 252811, 197575, 142867, 252825, 158962, 71170, 71539, 123327,
    104667, 116238, 254963, 54324, 96351, 252851, 125256, 116287, 123336, 13158, 127002, 149014,
    236624, 254989, 96629, 130247, 117461, 81592, 124680, 143180, 109793, 74354, 117521, 140686,
    130699, 150092, 83278, 244244, 243351, 126143, 73390, 102105, 102136, 125890, 83475, 179488,
    73519, 116974, 98010, 126235, 137298, 125967, 105611, 118092, 197662, 125996, 72570, 53127,
    113311, 48935, 5569, 144162, 132183, 209663, 235695, 98160, 255005, 144250, 126304, 83952,
    47100, 126033, 56162, 252933, 253556, 65753, 116569, 103853, 144511, 126392, 115172, 118173,
    84188, 124785, 36846, 138858, 105243, 143698, 126406, 56246, 97218, 126427, 139564, 132824,
    126456, 113722, 98647, 144944, 253796, 255008, 255024, 150170, 255049, 230430, 255069, 255078,
    255097, 86733, 108539, 255107, 47249, 149600, 255123, 124079, 126545, 146073, 255148, 20329,
    142546, 126604, 108547, 146174, 254589, 253750, 255161, 253121, 254158, 119211, 119228,
    119289, 75220, 255181, 255184, 255203, 126644, 127160, 32731, 119613, 75497, 75515, 254598,
    154412, 88806, 255226, 253406, 255244, 187253, 255259, 183528, 255265, 7892, 255290, 126783,
    124858, 121923, 126790, 126809, 78296, 242075, 253867, 255299, 138330, 135061, 122396, 126864,
    146872, 146902, 126898, 125113, 253763, 127208, 127226, 122849, 122897, 253577]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [48098, 34357, 63116, 124426, 94421, 10143, 34337, 45728, 148694, 129737, 112112, 114822,
    136419, 136216, 69923, 66380, 94463, 37576, 70063, 79819, 61647, 53701, 63629, 26890, 129720,
    53611, 66960, 136932, 125486, 37613, 64477, 79312, 38102, 28256, 142745, 97385, 14301, 127304,
    69763, 27111, 64870, 11162, 35079, 107959, 151014, 66994, 36021, 61768, 104316, 139323, 11467,
    1908, 55594, 97430, 255316, 67470, 137070, 143786, 17862, 179103, 137337, 65561, 132044,
    139129, 132341, 252926, 16002, 35787, 103827, 247222, 132801, 126438, 144704, 150159, 253785,
    56754, 253079, 126562, 148402, 253512, 138571, 142647, 139272]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93948, 34357, 63116, 124426, 115377, 34331, 64477, 64488, 94411, 45728, 27111, 69989, 64537,
    103080, 66380, 37576, 79313, 96102, 125486, 55594, 139435, 28716, 115735, 110070, 107386,
    14301, 170389, 161973, 112866, 64870, 49930, 151014, 70997, 104316, 46050, 11467, 97385, 1908,
    101719, 71425, 73042, 67470, 137070, 179072, 56328, 3111, 97929, 180981, 164625, 130818,
    205974, 255342, 137345, 132044, 252926, 16002, 186443, 35787, 252945, 5268, 126438, 181838,
    150159, 253816, 253010, 255358, 230545, 253079, 254561, 146210, 255374, 253358, 253364,
    253516, 242779]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9943]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [69613, 26606, 100624, 48212, 93974, 124426, 94235, 94411, 34331, 34515, 115377, 94463, 69989,
    64488, 109386, 108345, 115362, 64537, 69923, 79026, 104462, 103081, 52585, 79377, 11335,
    124471, 125486, 94727, 70736, 103241, 94421, 95171, 101569, 151014, 115735, 79819, 94806,
    103401, 68568, 72904, 180981, 80340, 64870, 80076, 255384, 71957, 71425, 110070, 126164, 3111,
    97929, 73672, 72536, 105587, 67270, 51001, 252945, 82783, 126438, 125323, 127147, 98791,
    172605, 124871, 255407, 141543, 185302, 242779]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [93948, 69642, 34331, 34398, 100624, 38783, 93974, 78810, 94235, 48212, 94136, 48804, 78865,
    34736, 34785, 115377, 38801, 94463, 38907, 26906, 78829, 69947, 64537, 108345, 94411, 111817,
    69989, 64651, 103033, 10339, 100792, 79116, 100755, 66332, 125486, 52585, 69742, 103068,
    79013, 254646, 69794, 78962, 147131, 79541, 94817, 10240, 115407, 42939, 43737, 109271,
    115607, 94806, 109192, 35010, 111336, 123132, 286, 38917, 109225, 103121, 103361, 94727,
    39387, 79624, 54028, 125212, 104389, 69956, 109294, 123172, 97303, 35221, 95257, 123225,
    104217, 112189, 80023, 80076, 49561, 34691, 108361, 64870, 115735, 142757, 11393, 70459,
    109428, 125739, 94332, 80340, 61753, 109993, 104316, 150065, 130247, 66470, 70578, 79696,
    44664, 96102, 96118, 101569, 80369, 62114, 101719, 101840, 65329, 54967, 29872, 139435,
    117461, 74457, 128928, 3111, 170389, 159394, 53954, 103493, 100996, 43908, 80509, 101214,
    124601, 70845, 1661, 61822, 39878, 3734, 80923, 193948, 80974, 109628, 116636, 68568, 64816,
    46769, 110021, 123304, 82879, 72904, 136477, 123336, 71425, 110070, 67470, 73167, 81592,
    254956, 73297, 102076, 126143, 102107, 125890, 84681, 97929, 255408, 40304, 107486, 41029,
    175950, 125967, 72570, 51001, 159424, 102249, 47121, 123878, 252945, 137582, 105206, 17627,
    68792, 82783, 117327, 105243, 12292, 44744, 35243, 123235, 70997, 48621, 80434, 71026, 95677,
    80950, 198347, 81679, 104628, 180421, 81698, 66401, 81836, 81159, 123327, 254688, 71229,
    117406, 123574, 101316, 255384, 44150, 127002, 48979, 109793, 123700, 169968, 73283, 72330,
    117986, 239700, 102119, 102136, 123752, 40265, 112796, 84697, 83475, 85672, 108416, 116989,
    195893, 255342, 72536, 105587, 105611, 125996, 117831, 65636, 181100, 107545, 131152, 36683,
    253996, 83952, 47100, 123854, 109963, 228417, 116569, 124896, 73950, 103853, 31893, 50326,
    159555, 118173, 84247, 97245, 147960, 141140, 86266, 18522, 98647, 127147, 255358, 106078,
    242974, 108539, 255107, 38603, 47249, 110570, 255428, 125354, 111744, 102487, 255445, 118788,
    124125, 142546, 108547, 254141, 255457, 7029, 255480, 255184, 110714, 32731, 75497, 75515,
    254598, 91746, 125083, 125407, 111118, 134406, 134465, 255488, 238706, 255407, 125102, 122066,
    255511, 122136, 122259, 185302, 243442, 93290, 122849, 254633, 78570, 185590]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [34357, 100644, 63116, 103006, 37553, 69846, 511, 124445, 123069, 107834, 64488, 236385, 125644,
    53871, 115622, 63607, 69882, 27648, 48181, 28331, 39540, 1742, 115680, 64730, 61673, 70067,
    95496, 44756, 101636, 136338, 117372, 130124, 14301, 240756, 83635, 39005, 129956, 44599,
    112286, 254342, 12228, 94617, 125769, 49930, 125784, 68399, 64703, 158962, 71539, 226564,
    104667, 35369, 73042, 228244, 85622, 96776, 244244, 180981, 124752, 126209, 137298, 252890,
    161973, 143427, 252907, 126304, 16002, 126033, 186443, 56162, 252961, 126392, 138858, 5268,
    230430, 18973, 254589, 254781, 254158, 88183, 58149, 126644, 127160, 119613, 253364, 121923,
    254250, 92489, 78296, 125459, 139255, 127208]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [52548, 93925, 34357, 100644, 37553, 103006, 94421, 511, 93958, 124445, 107834, 11702, 49930,
    38886, 109386, 53871, 64730, 104087, 61673, 48181, 12228, 44072, 254475, 82468, 196549,
    100669, 100836, 27648, 104426, 28331, 111848, 104617, 48244, 79869, 101889, 53982, 94617,
    46798, 255523, 35369, 85622, 83347, 83528, 254709, 83662, 105726, 18071, 105763, 17326,
    236947, 186443, 56162, 67602, 254723, 86843, 19421, 66649, 44400, 254158, 75190, 58149,
    228896, 92532, 139255, 242816]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26606, 69613, 100644, 69846, 115362, 37553, 34515, 93958, 123069, 124445, 124471, 79177,
    126959, 94421, 79026, 104462, 109386, 115680, 69882, 95171, 79377, 63607, 79869, 125124,
    70067, 48181, 112286, 103241, 255539, 254342, 28331, 44809, 1742, 103401, 117372, 46814,
    101889, 82468, 180981, 61673, 39005, 115622, 44599, 95496, 103505, 80364, 94617, 68399, 64703,
    96174, 254892, 46798, 71539, 111360, 124644, 35369, 125241, 96776, 83347, 73529, 83528,
    124752, 73672, 240756, 126392, 84188, 85980, 126438, 126456, 123925, 125323, 255008, 98791,
    254158, 119211, 88183, 126644, 127160, 127192, 119613, 126783, 124858, 121923, 141543, 92489,
    78296, 125459, 125113, 127208, 124345]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [52548, 93925, 103006, 94421, 69701, 34515, 93958, 46042, 79177, 11702, 79377, 101523, 109386,
    126959, 45770, 79026, 79256, 70067, 111848, 115680, 38886, 100836, 169492, 45220, 44072,
    103241, 103401, 64730, 111925, 69882, 39092, 39005, 79690, 95496, 104617, 44809, 1742, 43959,
    79869, 46814, 255523, 101889, 82468, 196549, 84794, 94107, 115622, 104426, 52859, 94617,
    35135, 80686, 46759, 111360, 71659, 81946, 111377, 83347, 123403, 96835, 83528, 73672, 117777,
    111593, 83662, 105726, 252907, 105763, 98211, 17326, 83874, 236947, 186443, 67593, 84158,
    5089, 254723, 86843, 108518, 19423, 66649, 44400, 111987, 111477, 119211, 121874, 121923,
    92290, 92489, 92532, 255553, 26248]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [34331, 34398, 103006, 93925, 48212, 43558, 93958, 43576, 93976, 108345, 109182, 27152, 37634,
    69742, 103099, 243487, 94421, 63980, 27256, 242110, 104180, 46046, 79177, 64033, 34691, 66351,
    79135, 148653, 34595, 66322, 104087, 107834, 111566, 64678, 107822, 10339, 34611, 45770,
    100696, 42939, 247949, 34946, 125500, 27171, 476, 108287, 163744, 93985, 100755, 128536,
    52585, 38917, 128497, 10364, 69989, 64766, 43897, 43908, 70845, 95257, 11702, 44072, 64933,
    104113, 104358, 255572, 108300, 248805, 95299, 79229, 193427, 39197, 27887, 115427, 189112,
    136251, 255589, 115894, 148972, 68466, 53982, 108361, 80084, 79696, 79638, 108375, 95560,
    112189, 158160, 101111, 49523, 180297, 80076, 39092, 247738, 79508, 115555, 104252, 94604,
    104316, 101233, 148680, 104289, 104096, 104217, 63629, 104470, 255603, 64054, 79377, 39492,
    94727, 94527, 35135, 11926, 52775, 35061, 101542, 101023, 66470, 28700, 71022, 54028, 3734,
    79842, 124601, 79624, 95002, 52859, 44664, 43691, 103375, 52805, 96118, 52866, 104602, 49942,
    27954, 35420, 1340, 80434, 40531, 12013, 105262, 178253, 104808, 81149, 12786, 126988, 254688,
    113003, 255631, 107999, 127764, 40036, 255643, 108021, 125737, 150965, 63690, 255648, 236737,
    62174, 39681, 170709, 43013, 81159, 108398, 104837, 104667, 101316, 82879, 104676, 187089,
    81342, 166243, 101776, 109706, 30924, 255665, 164150, 164170, 40722, 176057, 110061, 243305,
    67470, 65358, 107977, 64396, 243695, 180388, 243312, 80932, 39667, 250139, 109628, 255683,
    29460, 180566, 46769, 81193, 103608, 123574, 255523, 249724, 104873, 255711, 104881, 101805,
    176035, 36288, 82146, 255722, 255738, 104913, 81409, 82347, 250153, 82391, 148995, 243790,
    48979, 136506, 54967, 123687, 139435, 116784, 43154, 164562, 105443, 250347, 105469, 40229,
    111925, 181414, 255745, 105537, 244077, 241308, 110168, 105012, 111661, 255773, 170414,
    255786, 209240, 255794, 241390, 255823, 181038, 36575, 163236, 255828, 45554, 109873, 140473,
    152659, 255851, 137506, 51078, 181511, 187513, 43289, 85215, 62396, 105138, 31667, 17326,
    109909, 109949, 164386, 83949, 179948, 47100, 210813, 254662, 139158, 186734, 97162, 105811,
    111619, 105273, 105281, 80950, 109662, 217654, 255867, 82820, 101719, 239617, 255881, 45317,
    255890, 40004, 112071, 170728, 61929, 36398, 116805, 195396, 29898, 195685, 116818, 109817,
    162117, 242360, 29920, 143229, 15093, 239700, 107425, 102076, 125863, 147735, 105472, 181390,
    65141, 255906, 44303, 108416, 40985, 73581, 255925, 130863, 105035, 111593, 43216, 43237,
    108047, 105587, 137421, 108050, 243948, 51001, 17051, 255943, 85730, 110222, 84976, 105751,
    137477, 198173, 85783, 63447, 170509, 144203, 132267, 149280, 255962, 105763, 236936, 102249,
    41218, 14635, 255977, 144383, 98273, 123812, 255998, 117198, 256014, 208955, 117245, 181740,
    162376, 113510, 105206, 109979, 256027, 5078, 17724, 84224, 117946, 189317, 116636, 63633,
    104628, 127055, 256035, 127745, 256062, 66522, 104958, 163427, 143170, 169968, 131676, 84526,
    117583, 85622, 97730, 187788, 178275, 256075, 196615, 107446, 243351, 178288, 125855, 46931,
    117683, 116989, 65187, 41052, 248949, 239877, 180745, 248642, 177976, 105734, 187627, 53180,
    17434, 31741, 113483, 53189, 17627, 68792, 117327, 105243, 206201, 16369, 66633, 186076,
    117352, 36098, 247849, 196455, 226599, 84424, 158725, 109793, 137077, 256095, 84487, 189786,
    83605, 197687, 248034, 256102, 98227, 118280, 171550, 190905, 108469, 244493, 256126, 239953,
    256137]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [256146, 105845, 256163, 256191, 256195, 248301, 251059, 230337, 256220, 105938, 106009, 256237,
    256250, 115190, 256263, 106051, 256274, 254723, 256295, 249062, 256309, 108502, 242974,
    256324, 108518, 256341, 19297, 63850, 256357, 237628, 256371, 256394, 251251, 256407, 237654,
    19423, 256418, 256435, 171866, 87175, 256457, 98750, 110570, 256479, 148237, 256482, 106187,
    256509, 256520, 111744, 146032, 254755, 256534, 256555, 256567, 66649, 256586, 249680, 256606,
    241153, 108547, 115267, 44400, 256617, 107623, 20488, 20505, 186757, 47371, 20541, 41611,
    187861, 256624, 219198, 187647, 256648, 88073, 256665, 256675, 111477, 256693, 88167, 256708,
    256722, 108560, 88222, 110680, 256742, 119398, 251678, 245289, 256760, 58134, 256774, 245371,
    119524, 177097, 256794, 21101, 256803, 179167, 256829, 172563, 67813, 249825, 256845, 256853,
    119632, 256874, 256889, 88621, 256906, 32899, 183334, 106323, 177134, 256926, 67898, 168986,
    169000, 108605, 256929, 44461, 256959, 256961, 183440, 245580, 256981, 257001, 257009, 110772,
    257035, 257043, 257066, 257074, 257099, 33114, 257113, 257130, 173069, 257146, 257162, 257173,
    110841, 89202, 166166, 109101, 59114, 22315, 106410, 249988, 257188, 257209, 257230, 110882,
    108133, 257232, 179196, 257251, 128139, 257271, 173427, 106508, 257280, 102711, 237988,
    257303, 22888, 187945, 257314, 120600, 245853, 257335, 257348, 245882, 257373, 179765, 41918,
    102740, 238187, 107672, 257379, 241676, 257396, 120888, 188974, 257420, 194928, 47645, 232004,
    238489, 249200, 246166, 257433, 232052, 257452, 108192, 90635, 232121, 68969, 257466, 9110,
    187578, 257478, 257494, 249947, 162743, 257518, 108671, 90932, 257529, 257549, 99752, 257554,
    257568, 106636, 184642, 257587, 257603, 186636, 24050, 33698, 99831, 257621, 174474, 48404,
    107716, 60506, 177833, 108216, 60569, 257636, 257657, 257668, 257695, 257700, 257716, 91663,
    174698, 114777, 252219, 51837, 257739, 125083, 100106, 149667, 257744, 257771, 185059, 249336,
    128403, 257784, 257795, 188013, 252284, 92033, 188030, 257814, 257839, 257844, 257867, 257884,
    128429, 92318, 122050, 238767, 42335, 257901, 257919, 255511, 257934, 257951, 257967, 252374,
    92460, 257979, 257995, 258006, 122155, 122172, 52088, 66111, 246780, 156942, 134805, 258020,
    188048, 45108, 148896, 146587, 25431, 258043, 258061, 33864, 122299, 258074, 162835, 258089,
    134936, 255298, 252498, 135031, 258097, 238940, 258115, 111805, 258129, 258158, 258170,
    258183, 162917, 138436, 258192, 175239, 106815, 258217, 106819, 138483, 146752, 92981, 102939,
    217101, 34108, 188105, 258232, 239234, 25939, 258247, 111206, 258265, 252629, 258281, 93290,
    239254, 248183, 258288, 253533, 149855, 122757, 258304, 175507, 127226, 108698, 249457,
    258326, 258348, 258354, 106939, 247922, 93856, 258373, 226441]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [111267, 37519, 111285, 26695, 37545, 100644, 34357, 48804, 48453, 34375, 34405, 38783, 37553,
    125486, 49299, 243500, 94463, 43679, 142060, 79074, 107088, 38886, 103008, 26798, 79053,
    107846, 34926, 106972, 34578, 286, 10282, 43778, 100836, 107875, 100792, 100669, 111538,
    43959, 10532, 243524, 70446, 44621, 109192, 180199, 10875, 169560, 124892, 109271, 248602,
    124923, 258396, 37952, 94970, 115806, 125225, 64730, 48499, 68240, 79313, 43663, 169494,
    49930, 45304, 125659, 258415, 35926, 95126, 104617, 136393, 78987, 258419, 95322, 107061,
    28103, 48905, 53871, 27421, 107241, 70578, 80340, 196008, 111848, 79946, 44088, 12051, 242298,
    106994, 10831, 44744, 44674, 125708, 115880, 112333, 48947, 62290, 73056, 53462, 109374,
    109294, 28051, 35829, 11137, 12292, 11685, 115871, 11973, 123198, 95677, 1695, 96174, 127013,
    243147, 81788, 258433, 248925, 29886, 101928, 101936, 244016, 244296, 107486, 130944, 110276,
    55436, 3624, 64781, 35842, 44045, 1475, 71026, 105299, 254475, 101130, 13446, 104771, 61833,
    124954, 64834, 196503, 80775, 101730, 35340, 258453, 253918, 36240, 44141, 97549, 81997,
    123336, 162068, 46381, 254501, 248937, 181289, 12550, 107386, 170007, 258477, 56313, 15220,
    102190, 83551, 118073, 170389, 185987, 132093, 15502, 139526, 98060, 247209, 85156, 111677,
    126335, 83889, 132590, 47121, 97066, 178807, 63665, 250582, 97245, 258495, 64790, 248876,
    247864, 36169, 40736, 36322, 164189, 12486, 243664, 123679, 44848, 258510, 125747, 170208,
    170747, 170762, 239665, 237112, 131722, 85640, 195320, 149171, 258527, 116910, 244260, 217881,
    164599, 18008, 254709, 44307, 130893, 179526, 194262, 15550, 168667, 237161, 108080, 17222,
    221434, 18071, 31635, 15842, 29122, 83907, 105199, 171261, 223511, 249601, 107577, 133066,
    118323, 249631, 258538, 118455, 258546, 258563, 18812, 248088, 258590, 201947, 247374, 258596,
    258618, 258634, 258648, 142469, 6372, 258658, 242521, 258674, 202233, 243247, 258694, 19863,
    254106, 240474, 245040, 189401, 6799, 41594, 245123, 191531, 254137, 258708, 258726, 258740,
    119319, 124137, 258756, 245313, 21023, 58149, 248637, 258782, 187555, 258784, 21160, 43433,
    258801, 258824, 178482, 258833, 88676, 88770, 251992, 176397, 254423, 252019, 258859, 166552,
    258868, 154670, 258892, 47532, 89244, 44489, 250022, 33277, 108633, 258900, 258912, 22550,
    106453, 33409, 258928, 77740, 254250, 42184, 258949, 258971, 258982, 249472, 259005, 254873,
    243409, 259008, 247615, 122136, 246727, 25293, 122215, 25483, 185269, 259037, 259055, 249417,
    246828, 243442, 92801, 124330, 235992, 217384, 259062, 78587, 242816, 211417, 108257, 26520,
    254310]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, -4) (1, 1, 0)
  c65 = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [48098, 26639, 63126, 48167, 26644, 38762, 34785, 48527, 63116, 64463, 160753, 64152, 34710,
    124445, 129956, 39261, 100823, 11549, 61673, 42952, 63607, 125513, 45785, 236385, 27638,
    249581, 10488, 64488, 48181, 103293, 136437, 46127, 111336, 69982, 66356, 249564, 157906,
    243563, 97303, 42547, 28331, 38963, 44802, 45934, 149932, 35371, 181254, 511, 136266, 136315,
    188398, 28555, 111856, 110011, 123652, 46858, 137033, 14301, 244227, 16641, 130844, 84800,
    240757, 55164, 111603, 168645, 189901, 259073, 241020, 236957, 56162, 117891, 41266, 40471,
    139175, 97205, 243360, 259093, 259110, 249661, 207142, 242647, 238556, 138932, 259130, 259141,
    226026, 238878, 60818, 254436, 243426, 93142, 246961]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [49203,48098,2]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [52548, 63064, 26639, 48167, 94, 78795, 63126, 126916, 49295, 111509, 34785, 34675, 78810,
    124445, 43604, 94235, 34710, 125513, 100823, 511, 38801, 38932, 64463, 69947, 64152, 94817,
    39261, 64643, 103493, 37972, 45934, 259159, 259176, 27438, 103293, 45220, 101214, 82489,
    34738, 123073, 42952, 45864, 100982, 97303, 80639, 109993, 111856, 80023, 80197, 84681, 78962,
    10240, 115407, 66356, 27648, 27930, 48181, 101523, 243563, 44022, 64167, 136437, 64880, 80369,
    43937, 188398, 28555, 111336, 94880, 149932, 110011, 259192, 128928, 117831, 105726, 98336,
    97205, 95619, 38113, 30737, 54816, 124629, 14813, 13775, 44150, 81983, 82889, 13856, 136477,
    101840, 35371, 66533, 123652, 137033, 111878, 111907, 102024, 65406, 96915, 126256, 189901,
    241020, 236957, 56162, 117891, 118300, 237344, 259110, 249025, 254749, 249661, 145646, 251351,
    87444, 57920, 88285, 75497, 75515, 183318, 231349, 259203, 88863, 252095, 183778, 124263,
    106429, 138932, 124290, 78570]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [52548, 34506, 63064, 38762, 94, 100616, 48527, 49295, 34785, 94253, 94235, 43604, 94049, 45785,
    100823, 94011, 64152, 259224, 80106, 79270, 39261, 48157, 104508, 259243, 69947, 43703, 68281,
    37690, 111856, 10488, 64643, 79244, 79256, 94958, 79690, 45220, 101214, 80639, 27629, 11242,
    100982, 80584, 11063, 80369, 52903, 81099, 54945, 10240, 38932, 79600, 243567, 44023, 53830,
    97319, 70507, 101595, 64880, 188398, 80023, 163707, 80186, 149932, 140095, 81952, 13856,
    160930, 259192, 259250, 102160, 164591, 73633, 83593, 111602, 168645, 105726, 189901, 41266,
    98336, 97205, 136314, 101523, 115929, 11050, 28555, 115825, 66427, 30737, 116154, 80739,
    54816, 104830, 12870, 39952, 72904, 81983, 82889, 96501, 101840, 123652, 244227, 111907,
    102024, 96915, 244323, 250463, 259275, 105617, 105665, 171198, 159522, 97018, 175992, 249759,
    259283, 68817, 111699, 235744, 118533, 259110, 105919, 251168, 254749, 87138, 87444, 259302,
    102611, 58127, 259323, 183778, 106429, 259338, 259347, 157107, 100584]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [2, 49203, 43544, 9977, 26681, 26644, 26695, 37545, 34405, 34357, 78907, 44728, 34375, 100644,
    78795, 94253, 100713, 243500, 43679, 34578, 100836, 34926, 45785, 142060, 79116, 178926,
    109192, 10282, 38762, 42547, 34428, 175723, 94049, 100669, 78987, 43959, 106994, 48527, 68281,
    43703, 43778, 107846, 107890, 259363, 49247, 69947, 38894, 179063, 112153, 11347, 10488,
    100809, 79074, 107875, 27402, 150379, 45371, 44797, 79600, 107806, 44023, 11065, 43793, 37625,
    11242, 43884, 248827, 111848, 46697, 43663, 35914, 80639, 52903, 80475, 27421, 107061, 11050,
    164000, 44011, 11009, 35846, 53830, 12292, 11685, 28103, 112333, 28553, 39142, 28892, 177037,
    243757, 101824, 30694, 12318, 35829, 35898, 35926, 97319, 115871, 95126, 101556, 35110, 95511,
    38977, 1695, 38213, 54816, 259389, 180487, 250052, 81952, 97549, 169670, 177045, 178951,
    186687, 35623, 244227, 170762, 177936, 168645, 153374, 47024, 111677, 97018, 175992, 186033,
    31832, 248062, 96072, 16304, 11137, 44045, 38963, 49904, 35989, 112529, 43929, 101627, 180458,
    178084, 104830, 39952, 44141, 170163, 177273, 161857, 177356, 177364, 101363, 115035, 104900,
    44205, 104706, 40074, 180818, 44222, 40092, 187119, 15001, 83069, 178137, 107400, 104981,
    137169, 143342, 188365, 217881, 102160, 102190, 48563, 243919, 83551, 44307, 259395, 179547,
    16959, 187197, 110192, 111602, 168667, 161991, 83688, 159522, 18071, 177437, 69075, 85121,
    178154, 178352, 259411, 29122, 83868, 177441, 105199, 249759, 102334, 249601, 178423, 178445,
    44417, 119025, 245194, 58119, 21023, 187555, 43433, 178482, 259425, 259454, 176397, 180092,
    172855, 154670, 99127, 89244, 44489, 59169, 108633, 215053, 183893, 186838, 89630, 259338,
    106467, 183996, 187311, 59365, 249164, 259467, 259476, 246016, 259497, 111038, 68032, 68055,
    187468, 184636, 176549, 193179, 24157, 259510, 259522, 106662, 259551, 259563, 193300]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48804, 38783, 37658, 27084, 34488, 169407, 26800, 61614, 26798, 79053, 158058, 34457, 39266,
    68240, 63227, 10429, 34771, 150391, 80321, 124538, 259582, 54007, 43827, 10387, 10869, 109684,
    111538, 39200, 44744, 46127, 27947, 83907, 187529, 178807, 53522, 28051, 44674, 28598, 211746,
    39920, 109516, 108836, 107922, 237112, 181430, 166037, 41026, 185987, 240757, 151863, 247209,
    15842, 15885, 40471, 243360, 259591, 58149, 258784, 37110, 251992, 252019, 21972, 250022,
    155077, 106453, 155179, 60000, 259608, 33638, 249239, 166711, 47827]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [10010, 108719, 27084, 37658, 27213, 169407, 26800, 79053, 34457, 39266, 34771, 45260, 49587,
    43827, 10387, 169422, 10429, 54007, 34680, 107176, 27794, 101637, 187494, 151252, 53522,
    39200, 12155, 46127, 27947, 39415, 35490, 187080, 169633, 12986, 82230, 187604, 30315, 187529,
    49345, 112128, 80612, 36042, 12106, 13622, 249733, 12968, 55636, 82977, 12462, 152348, 164552,
    84638, 15208, 181430, 41026, 65222, 185987, 137342, 240757, 83593, 105617, 31505, 55235,
    152608, 187133, 187544, 40471, 40494, 51191, 259620, 177995, 182872, 166104, 37110, 173136,
    173207, 259641, 106429, 106562, 120727, 174105, 60000, 259658, 33638, 121547, 179046]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [48804, 38783, 79053, 52548, 94, 61614, 69665, 26798, 64643, 108307, 63227, 79690, 80321,
    259582, 11909, 100792, 10429, 70578, 10240, 286, 80493, 80369, 109684, 107922, 111538, 44621,
    80106, 44744, 70507, 79946, 94685, 250215, 109516, 82945, 82230, 83907, 258495, 28051, 45220,
    80612, 82977, 14943, 83072, 237112, 181430, 105554, 140817, 83593, 105617, 151854, 151863,
    247209, 36790, 259620, 74615, 110613, 186778, 166104, 37110, 251992, 252019, 173205, 250022,
    259671, 106429, 106453, 187924, 102696, 99533, 259608, 165398, 166711, 246389, 47827]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [10010, 52556, 94, 37658, 107772, 169407, 26800, 45260, 108307, 286, 26798, 49587, 69665,
    169422, 10429, 100792, 107176, 53522, 186659, 80106, 79946, 80369, 94685, 109684, 94065,
    100729, 79690, 80493, 44744, 101637, 12106, 151252, 151082, 82230, 187604, 152622, 85141,
    102302, 45220, 80612, 36042, 187061, 109516, 82977, 237112, 152348, 84638, 181430, 180668,
    83593, 105617, 68754, 97275, 110609, 186778, 166104, 45679, 154548, 21972, 173205, 155077,
    106429, 102696, 106562, 99533, 259608, 165398, 33638, 259683, 91362, 186870, 179046, 174708]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [111267, 63064, 52548, 111285, 34506, 94, 78795, 48804, 34405, 38783, 78867, 44561, 111509,
    34785, 103008, 125486, 94235, 94411, 49299, 69794, 94463, 43840, 100823, 38907, 49295, 34738,
    100836, 64643, 78957, 26798, 286, 38801, 123073, 111538, 107846, 79074, 69947, 100669, 107875,
    94011, 64152, 43959, 100792, 39261, 109225, 104508, 48157, 100996, 111856, 109341, 94817,
    124892, 109192, 259176, 70578, 52926, 38932, 42689, 109271, 43663, 79596, 27930, 101214,
    111848, 39461, 123132, 79600, 80639, 104617, 111520, 42660, 79869, 104258, 79256, 109374,
    27438, 104737, 35926, 104544, 109428, 94880, 169492, 79690, 80106, 44744, 80584, 101066,
    11091, 104485, 80023, 80197, 78962, 10240, 123166, 37690, 103493, 103293, 100982, 28051,
    107061, 10929, 35221, 163801, 95619, 80369, 94642, 111336, 115534, 107241, 101523, 80493,
    104426, 80519, 79946, 1661, 80186, 259705, 71659, 109294, 95322, 35842, 53885, 95147, 64880,
    95384, 109993, 188398, 70997, 28555, 48947, 149932, 80992, 111576, 81099, 80775, 110011,
    250644, 13856, 136477, 74326, 110070, 123652, 101889, 259192, 73447, 84681, 107486, 127104,
    31798, 137582, 45220, 12292, 64790, 95185, 101569, 101595, 123198, 66427, 96174, 80960, 81679,
    143022, 163916, 253918, 12870, 81952, 81309, 123336, 101840, 108405, 66533, 44848, 110088,
    101928, 107386, 250314, 83340, 258477, 109570, 110155, 143376, 250463, 109599, 29990, 84794,
    126256, 83593, 117831, 110192, 113314, 247209, 105726, 85096, 221434, 259727, 111677, 109926,
    250716, 97066, 50298, 98336, 67602, 109602, 159555, 97205, 97245, 104541, 71026, 30737,
    253898, 189980, 109668, 96208, 124954, 180421, 28755, 117959, 46759, 80739, 54816, 259739,
    110021, 95725, 250215, 44141, 72904, 44150, 81983, 82889, 81997, 101340, 175917, 101430,
    181289, 116760, 143135, 103750, 81592, 111878, 237112, 117515, 83118, 111907, 102024, 83258,
    83347, 65361, 44268, 40265, 96915, 83528, 105508, 18008, 254711, 140817, 105611, 105617,
    132093, 83620, 105632, 177280, 170975, 105706, 102220, 85772, 189901, 259748, 190420, 259765,
    85070, 110276, 105785, 175992, 110335, 186443, 109963, 105199, 240519, 249601, 259784, 86247,
    86266, 113778, 118455, 86409, 108480, 118533, 251012, 259110, 259795, 110477, 201947, 247374,
    254749, 133452, 86945, 145606, 87091, 110532, 243247, 145749, 126514, 259818, 141287, 110582,
    111974, 102487, 87444, 251436, 32424, 110646, 258728, 251645, 88252, 88258, 88285, 43433,
    258801, 259829, 109072, 21397, 88676, 251992, 259852, 88863, 88892, 259863, 259874, 258892,
    125024, 259901, 110858, 259905, 192394, 89478, 258900, 124263, 76053, 106429, 106453, 89648,
    187998, 252263, 111118, 77740, 259928, 255488, 92290, 258982, 259937, 259965, 259982, 243409,
    232808, 247615, 122136, 259992, 25584, 92782, 260003, 92801, 111776, 102919, 260030, 102955,
    260036, 260063, 111229, 93306, 124307, 139255, 111256, 239436, 78570, 93809]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [37519, 26639, 26695, 34357, 48167, 100624, 126916, 100644, 48453, 63126, 37553, 100616, 125513,
    78825, 38886, 34675, 69956, 43604, 115407, 259243, 124923, 109459, 10282, 100746, 66356,
    109257, 124609, 259159, 64730, 34926, 669, 64167, 53871, 244296, 78987, 103248, 94970, 128928,
    175950, 48935, 148786, 67593, 110367, 3624, 118173, 78810, 106994, 53462, 27421, 12228, 95126,
    43937, 104378, 105299, 254475, 124629, 96351, 248937, 111438, 29886, 117986, 250444, 102190,
    125967, 250527, 177936, 144225, 18071, 181548, 241020, 252945, 73950, 116594, 254358, 145646,
    251351, 118788, 245123, 254137, 124137, 254793, 21023, 58149, 260072, 75497, 75515, 231349,
    259203, 252095, 258928, 258971, 122066, 124290, 228896, 242816]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [53380, 34357, 26695, 38762, 37545, 100616, 48453, 34375, 100644, 94253, 38886, 106972, 43604,
    94049, 79055, 10081, 34926, 243500, 78808, 10532, 259363, 79270, 94970, 107088, 142060, 10282,
    27629, 27421, 124923, 52903, 45304, 53871, 64730, 104830, 54945, 78987, 34578, 79244, 35829,
    53830, 44037, 95126, 258415, 260086, 258433, 244296, 73633, 111602, 67593, 260096, 49247,
    53462, 44023, 12228, 97319, 12331, 28103, 11050, 105299, 254475, 39952, 96501, 248937, 96635,
    102080, 65406, 244323, 102190, 84750, 83551, 171198, 177936, 237161, 108080, 148786, 29122,
    97018, 241020, 132590, 249759, 259283, 3624, 102424, 111699, 235744, 105919, 105955, 87138,
    110549, 245014, 260123, 245123, 258708, 58119, 21023, 111769, 258824, 166552, 258868, 260137,
    258928, 92639, 249417, 157107, 26248, 100584]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [93948, 37519, 53380, 26639, 78773, 69642, 48167, 100616, 48453, 63126, 34515, 100624, 125513,
    38886, 69956, 103033, 79026, 78829, 26906, 115407, 79415, 109459, 69701, 66356, 109257, 80614,
    80326, 100746, 195804, 64167, 124923, 79541, 53871, 64730, 123327, 94970, 79721, 124609,
    71201, 102107, 128928, 175950, 67593, 84158, 78808, 260146, 61753, 80364, 12331, 43937,
    104378, 260174, 81946, 103698, 38352, 111438, 81506, 111377, 117986, 102136, 82643, 117777,
    125967, 148786, 85219, 29122, 85409, 118173, 105920, 145646, 260190, 124137, 75316, 75369,
    260199, 75497, 89429, 107634, 26248]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [53380, 78773, 100616, 38762, 100644, 34515, 78825, 94253, 94285, 94447, 78808, 34464, 43604,
    48880, 94053, 79026, 106972, 79055, 26906, 79415, 49247, 109244, 69956, 109257, 37800, 52751,
    107868, 27210, 79272, 109459, 78981, 104337, 80614, 43937, 1637, 79541, 101231, 104830,
    100746, 107102, 79244, 243567, 44037, 79721, 101080, 80462, 49982, 45304, 80326, 104645,
    81248, 49173, 105554, 51034, 111602, 67593, 106994, 27629, 260146, 49865, 80364, 70507, 12331,
    101627, 80293, 105299, 254475, 260174, 260212, 81763, 81868, 81879, 96351, 96501, 40714,
    81506, 109760, 101450, 83303, 102080, 102190, 84750, 82643, 84762, 171198, 83640, 15550,
    85712, 250527, 177936, 3429, 108449, 108080, 85219, 84063, 85409, 84158, 98375, 110367,
    110409, 260237, 111699, 105919, 105920, 63825, 145646, 110549, 58119, 75316, 260072, 111769,
    75497, 88569, 88627, 88806, 106336, 260249, 92639, 157107, 106884, 106919, 100584, 106958]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [52548, 53380, 43544, 100616, 94, 37545, 38783, 34506, 78795, 34375, 100644, 38762, 52695,
    78929, 78927, 260266, 94253, 34785, 78907, 106972, 100836, 69665, 49295, 286, 43604, 94235,
    10081, 94447, 79074, 69794, 94049, 34738, 78987, 100713, 94411, 10240, 64643, 107088, 43840,
    106994, 100669, 451, 49247, 100809, 107846, 100792, 94065, 49299, 49325, 125486, 109192,
    94463, 79116, 69947, 38803, 70578, 108307, 79541, 39043, 43959, 39317, 107868, 79270, 104337,
    11283, 52926, 180197, 94958, 94573, 45749, 80493, 80106, 11915, 107151, 94876, 79869, 70253,
    104517, 109271, 44023, 179063, 104508, 80293, 79244, 79600, 10683, 94500, 107061, 80584,
    11065, 104379, 94817, 80186, 104323, 70122, 79780, 49335, 79690, 100982, 104737, 35829, 35926,
    44744, 70507, 79946, 95384, 52903, 80023, 107890, 104226, 38932, 52680, 101523, 45220, 12255,
    80639, 95185, 45304, 104485, 107806, 45371, 136314, 79334, 196008, 12292, 44045, 101214,
    95126, 101556, 12331, 64880, 80369, 95269, 79963, 79970, 79358, 79256, 27421, 37690, 34732,
    104426, 49865, 35846, 35898, 35914, 95335, 163801, 80364, 80233, 1637, 80475, 94685, 49541,
    180487, 104849, 81952, 39952, 101595, 95619, 11050, 48947, 104617, 80462, 188161, 142118,
    104583, 104645, 81099, 140095, 80775, 104830, 109516, 49173, 164000, 13856, 104694, 101189,
    82945, 187746, 104900, 107922, 82977, 14943, 101824, 123652, 143279, 102190, 111602, 177936,
    178335, 105710, 47024, 153479, 98336, 84101, 107577, 104258, 27629, 53830, 1498, 97327, 53885,
    1517, 107964, 104767, 12167, 101627, 198471, 105299, 96174, 260086, 80645, 80739, 259389,
    101730, 250215, 81879, 101165, 44141, 44150, 81983, 109684, 82054, 71836, 67392, 101363,
    82230, 44205, 104706, 107943, 180818, 136477, 54945, 12550, 107386, 83072, 237112, 84456,
    73443, 102160, 3199, 73635, 83547, 105554, 84762, 140817, 83593, 105617, 260281, 110192,
    83640, 15550, 105118, 105726, 85772, 237161, 108320, 44321, 108080, 85070, 97018, 105785,
    65266, 105793, 104734, 249759, 260096, 259620, 97205, 84259, 74176, 97245, 1475, 101569,
    71026, 66427, 35467, 30737, 254475, 104771, 81643, 85584, 29372, 189980, 81763, 66401, 54816,
    71641, 72904, 50046, 101340, 29694, 35623, 40092, 96501, 162068, 105334, 40098, 82374, 101840,
    40714, 110088, 96629, 105355, 103750, 170745, 73226, 164513, 14447, 85640, 107400, 104981,
    102049, 83340, 102080, 65377, 258477, 164591, 105508, 18008, 170352, 98017, 84750, 82664,
    137281, 130889, 260290, 180668, 16959, 187197, 15502, 105632, 105665, 84911, 105693, 84922,
    171198, 105076, 83664, 260309, 83688, 259748, 83703, 108449, 166402, 85096, 85141, 109901,
    83868, 152886, 41238, 110335, 190552, 97066, 50298, 67593, 105199, 3604, 105838, 47163,
    107556, 179967, 249601, 102424, 258538, 86409, 235744, 118533, 182122, 105919, 105955, 63825,
    86945, 110532, 87138, 110549, 87156, 102452, 98730, 106206, 260324, 245014, 87444, 87539,
    74615, 87773, 110613, 102565, 87819, 186778, 166104, 228605, 102611, 88266, 106312, 88285,
    58119, 88293, 187896, 165054, 258824, 178482, 88676, 88770, 106336, 258868, 89001, 102680,
    99127, 106384, 260137, 44489, 259323, 183778, 183793, 259671, 260339, 108633, 183901, 22582,
    106429, 186838, 89616, 106453, 259338, 260363, 187924, 106471, 108144, 108172, 102696, 187311,
    89872, 129063, 90026, 194899, 106562, 90216, 99533, 260370, 260391, 9244, 102835, 260404,
    260422, 260437, 260456, 165398, 260467, 99771]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [91199, 187969, 99866, 106662, 184970, 106691, 51844, 77740, 259130, 260485, 165614, 92639,
    25584, 246828, 157107, 92801, 260036, 146951, 185565, 106884, 106900, 106919, 111256, 100544,
    100584, 106958]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1,
  0) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [111267, 49203, 9977, 26695, 107772, 34357, 38894, 79053, 34578, 34405, 38837, 46697, 259363,
    258415, 78957, 26798, 243500, 52575, 48157, 80612, 52731, 42547, 142060, 188398, 70997,
    107084, 258433, 111538, 43663, 11242, 111848, 81821, 178084, 170762, 98375, 107875, 258495,
    95322, 1661, 82889, 81997, 28882, 15001, 244227, 102040, 247209, 168645, 111677, 83874, 21023,
    111769, 43433, 173205, 259905, 259347, 260501, 260525, 260534, 249417, 61116, 260063, 63054,
    260548]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [49203, 9977, 34405, 45729, 26681, 107772, 34578, 38894, 107020, 259363, 107875, 46697, 38837,
    26800, 243500, 27913, 248827, 148656, 111848, 42547, 11242, 80612, 46250, 52821, 52575,
    108750, 43778, 45785, 27402, 104279, 10573, 28051, 70777, 1695, 104566, 107084, 79764, 153374,
    100729, 43703, 107176, 43663, 186659, 43884, 49904, 44088, 28553, 39140, 49954, 43793, 49674,
    81821, 46308, 108836, 96649, 73186, 161991, 4889, 111677, 98375, 150739, 35989, 95511, 101637,
    178084, 81868, 28882, 188140, 108961, 108987, 15001, 244227, 170762, 83171, 112743, 243919,
    152622, 178352, 102302, 85407, 158875, 16304, 108106, 111769, 43433, 260561, 260587, 260599,
    89297, 173205, 108123, 108185, 249164, 259484, 111038, 187670, 184636, 102862, 166711, 186870,
    166766, 260501, 249417, 108257]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [111267, 49203, 111509, 78825, 44561, 78865, 94285, 34405, 69980, 109244, 78957, 111538, 79415,
    52751, 148656, 52575, 78962, 70918, 70997, 111327, 79055, 34578, 48157, 43663, 70777, 79721,
    188398, 80326, 39461, 107875, 70039, 95322, 64790, 80614, 101066, 28555, 104566, 81248, 96649,
    95587, 247201, 258495, 100996, 111848, 1661, 11091, 80197, 80051, 81821, 81868, 82889, 123336,
    108405, 14328, 96665, 97702, 111878, 102040, 109570, 96915, 82643, 85712, 108445, 111677,
    85219, 84158, 67602, 98375, 21023, 75316, 111769, 43433, 108613, 88892, 89297, 89648, 260608]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [49203, 9977, 100778, 69660, 45729, 107779, 79055, 107772, 69980, 107020, 78962, 435, 94208,
    94297, 27913, 248827, 107875, 11242, 38837, 524, 52751, 148656, 80612, 46250, 52821, 52575,
    78957, 43778, 94011, 186659, 95476, 70777, 64790, 101060, 100729, 43703, 104279, 100853,
    43880, 95322, 70918, 150739, 49904, 10929, 39140, 1695, 49954, 104566, 80197, 107084, 81868,
    81248, 96649, 73186, 95587, 102040, 105061, 102220, 85407, 84158, 79531, 70677, 39127, 80555,
    79721, 35989, 95511, 101637, 11091, 49674, 81821, 71569, 46308, 28882, 108987, 105361, 97702,
    190035, 83171, 105055, 152622, 83907, 102302, 152947, 67602, 98375, 260636, 3624, 108106,
    108613, 88892, 106365, 89297, 108123, 99266, 108185, 249164, 107682, 184626, 102862, 186870,
    160163, 77604, 61116, 108257]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo8.R00.NegZ
