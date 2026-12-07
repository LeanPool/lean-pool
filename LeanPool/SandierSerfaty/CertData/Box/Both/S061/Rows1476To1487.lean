/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1476–1487

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1476_0 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  48829673409949708126615591305348713011561258008420055757095154892727928482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_400 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 400 ⟨false,
  48829673409949708126615591305348713011561258008420055757095154892727928482⟩ ⟨false, 0⟩ ⟨false,
  118047189592790822535195807067360819148638468994457717854741077461611374576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_800 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 800 ⟨false,
  118047189592790822535195807067360819148638468994457717854741077461611374576⟩ ⟨false, 0⟩ ⟨false,
  178596870868030035527033336789122518152710483656993179278085694112099408112⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_1200 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 1200 ⟨false,
  178596870868030035527033336789122518152710483656993179278085694112099408112⟩ ⟨false, 0⟩ ⟨false,
  279717819363628645036842996819011476043298127811123129429418228936217223022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_1600 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 1600 ⟨false,
  279717819363628645036842996819011476043298127811123129429418228936217223022⟩ ⟨false, 0⟩ ⟨false,
  432626294996191860981434641759229203605338886017796515869678501733279459178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_2000 : bothSeg evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr 400 2000 ⟨false,
  432626294996191860981434641759229203605338886017796515869678501733279459178⟩ ⟨false, 0⟩ ⟨false,
  635378895980456795901933178101018181469263158627801525901235908836620685288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1476_2400 : bothLoop evalE (oGrid.idx 1476) (oGrid.dm 1476) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1476) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  635378895980456795901933178101018181469263158627801525901235908836620685288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1476 : oGrid.row evalE 1476 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1476_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1476_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1476_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1476_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1476_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1476_2000).1
    (bothLoop_sound b_1476_2400).1))))))

theorem n_row_1476 : nGrid.row evalE 1476 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1476_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1476_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1476_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1476_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1476_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1476_2000).2 (bothLoop_sound b_1476_2400).2))))))

theorem b_1477_0 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  49319957893123217031016661841469778469797362348621651433319926606162934978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_400 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 400 ⟨false,
  49319957893123217031016661841469778469797362348621651433319926606162934978⟩ ⟨false, 0⟩ ⟨false,
  118756825215443321352605958127242690474435613417844611584816513911488758616⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_800 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 800 ⟨false,
  118756825215443321352605958127242690474435613417844611584816513911488758616⟩ ⟨false, 0⟩ ⟨false,
  179378192596063005438695280216448694040867939757403757133928351125337875122⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_1200 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 1200 ⟨false,
  179378192596063005438695280216448694040867939757403757133928351125337875122⟩ ⟨false, 0⟩ ⟨false,
  280806260153218131895539412812816301474533549993830214721918522074353646616⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_1600 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 1600 ⟨false,
  280806260153218131895539412812816301474533549993830214721918522074353646616⟩ ⟨false, 0⟩ ⟨false,
  433982568217864274057890652172474055837656271986390317761102743158649734742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_2000 : bothSeg evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr 400 2000 ⟨false,
  433982568217864274057890652172474055837656271986390317761102743158649734742⟩ ⟨false, 0⟩ ⟨false,
  636971931462445845682015255083925336424934640260891310074707910013813667352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1477_2400 : bothLoop evalE (oGrid.idx 1477) (oGrid.dm 1477) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1477) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  636971931462445845682015255083925336424934640260891310074707910013813667352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1477 : oGrid.row evalE 1477 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1477_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1477_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1477_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1477_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1477_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1477_2000).1
    (bothLoop_sound b_1477_2400).1))))))

theorem n_row_1477 : nGrid.row evalE 1477 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1477_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1477_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1477_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1477_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1477_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1477_2000).2 (bothLoop_sound b_1477_2400).2))))))

theorem b_1478_0 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  49812238158936665284539580116070727684050487773791868529415932485370917486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_400 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 400 ⟨false,
  49812238158936665284539580116070727684050487773791868529415932485370917486⟩ ⟨false, 0⟩ ⟨false,
  119458536301796767604252750835306441971029216280077873517959840401144689424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_800 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 800 ⟨false,
  119458536301796767604252750835306441971029216280077873517959840401144689424⟩ ⟨false, 0⟩ ⟨false,
  180156895878175739272695518293205572180792063233793781774550615412090956608⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_1200 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 1200 ⟨false,
  180156895878175739272695518293205572180792063233793781774550615412090956608⟩ ⟨false, 0⟩ ⟨false,
  281892063009353182124356951464606558590631117960567455137127085954610830312⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_1600 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 1600 ⟨false,
  281892063009353182124356951464606558590631117960567455137127085954610830312⟩ ⟨false, 0⟩ ⟨false,
  435336218048168812503118192391995868443668184482895188281796540568436596316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_2000 : bothSeg evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr 400 2000 ⟨false,
  435336218048168812503118192391995868443668184482895188281796540568436596316⟩ ⟨false, 0⟩ ⟨false,
  638562376479186111061444113634495052145708123848535686230843324175269990840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1478_2400 : bothLoop evalE (oGrid.idx 1478) (oGrid.dm 1478) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1478) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  638562376479186111061444113634495052145708123848535686230843324175269990840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1478 : oGrid.row evalE 1478 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1478_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1478_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1478_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1478_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1478_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1478_2000).1
    (bothLoop_sound b_1478_2400).1))))))

theorem n_row_1478 : nGrid.row evalE 1478 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1478_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1478_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1478_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1478_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1478_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1478_2000).2 (bothLoop_sound b_1478_2400).2))))))

theorem b_1479_0 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  50306470612672812837029984006998814533381875182116004744384280490399020084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_400 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 400 ⟨false,
  50306470612672812837029984006998814533381875182116004744384280490399020084⟩ ⟨false, 0⟩ ⟨false,
  120152154169666934876344612373310664018194575600357879511958353610517871508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_800 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 800 ⟨false,
  120152154169666934876344612373310664018194575600357879511958353610517871508⟩ ⟨false, 0⟩ ⟨false,
  180932873105787243361289353900658409785945781274556828487302901908581732774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_1200 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 1200 ⟨false,
  180932873105787243361289353900658409785945781274556828487302901908581732774⟩ ⟨false, 0⟩ ⟨false,
  282975120289894304882377721195235079028783265903145112068376808946271985536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_1600 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 1600 ⟨false,
  282975120289894304882377721195235079028783265903145112068376808946271985536⟩ ⟨false, 0⟩ ⟨false,
  436687136784583857090097216064681456742084694231737879447154125480148035908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_2000 : bothSeg evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr 400 2000 ⟨false,
  436687136784583857090097216064681456742084694231737879447154125480148035908⟩ ⟨false, 0⟩ ⟨false,
  640150123266171711438662903905328100883839181941166232624711765203148105516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1479_2400 : bothLoop evalE (oGrid.idx 1479) (oGrid.dm 1479) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1479) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  640150123266171711438662903905328100883839181941166232624711765203148105516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1479 : oGrid.row evalE 1479 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1479_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1479_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1479_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1479_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1479_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1479_2000).1
    (bothLoop_sound b_1479_2400).1))))))

theorem n_row_1479 : nGrid.row evalE 1479 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1479_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1479_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1479_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1479_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1479_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1479_2000).2 (bothLoop_sound b_1479_2400).2))))))

theorem b_1480_0 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  50802612326296249463377134547750022689872412821451670857432508716707031750⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_400 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 400 ⟨false,
  50802612326296249463377134547750022689872412821451670857432508716707031750⟩ ⟨false, 0⟩ ⟨false,
  120837552245970059323806043335145367170268275497996873904096239303078356658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_800 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 800 ⟨false,
  120837552245970059323806043335145367170268275497996873904096239303078356658⟩ ⟨false, 0⟩ ⟨false,
  181706040869838355827604658641663793282425599379293079140309387949823534510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_1200 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 1200 ⟨false,
  181706040869838355827604658641663793282425599379293079140309387949823534510⟩ ⟨false, 0⟩ ⟨false,
  284055348552332019904336649295312738109656712768109944727806414399082965624⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_1600 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 1600 ⟨false,
  284055348552332019904336649295312738109656712768109944727806414399082965624⟩ ⟨false, 0⟩ ⟨false,
  438035240924329549939514436283301048703501191088967117061258431752942269126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_2000 : bothSeg evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr 400 2000 ⟨false,
  438035240924329549939514436283301048703501191088967117061258431752942269126⟩ ⟨false, 0⟩ ⟨false,
  641735088258719538007319801003502550310358437938871237001666736035227350804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1480_2400 : bothLoop evalE (oGrid.idx 1480) (oGrid.dm 1480) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1480) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  641735088258719538007319801003502550310358437938871237001666736035227350804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1480 : oGrid.row evalE 1480 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1480_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1480_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1480_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1480_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1480_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1480_2000).1
    (bothLoop_sound b_1480_2400).1))))))

theorem n_row_1480 : nGrid.row evalE 1480 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1480_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1480_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1480_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1480_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1480_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1480_2000).2 (bothLoop_sound b_1480_2400).2))))))

theorem b_1481_0 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  51300605737551304461968002996089247226657779610955701268365834649227989282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_400 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 400 ⟨false,
  51300605737551304461968002996089247226657779610955701268365834649227989282⟩ ⟨false, 0⟩ ⟨false,
  121514581053518176465452719767966388147992051083389885706177826246702022948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_800 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 800 ⟨false,
  121514581053518176465452719767966388147992051083389885706177826246702022948⟩ ⟨false, 0⟩ ⟨false,
  182476297044558422430328031483742170206325669940653370699093782210582481130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_1200 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 1200 ⟨false,
  182476297044558422430328031483742170206325669940653370699093782210582481130⟩ ⟨false, 0⟩ ⟨false,
  285132645637553282666047634510339003208911001018776909533542722337469759702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_1600 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 1600 ⟨false,
  285132645637553282666047634510339003208911001018776909533542722337469759702⟩ ⟨false, 0⟩ ⟨false,
  439380428248134042691495974375248543318609893350355883009183265105659364596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_2000 : bothSeg evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr 400 2000 ⟨false,
  439380428248134042691495974375248543318609893350355883009183265105659364596⟩ ⟨false, 0⟩ ⟨false,
  643317169175735422207576815509999571088228036886740876972350207382241449042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1481_2400 : bothLoop evalE (oGrid.idx 1481) (oGrid.dm 1481) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1481) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  643317169175735422207576815509999571088228036886740876972350207382241449042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1481 : oGrid.row evalE 1481 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1481_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1481_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1481_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1481_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1481_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1481_2000).1
    (bothLoop_sound b_1481_2400).1))))))

theorem n_row_1481 : nGrid.row evalE 1481 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1481_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1481_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1481_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1481_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1481_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1481_2000).2 (bothLoop_sound b_1481_2400).2))))))

theorem b_1482_0 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  51800382891358480422500185703447833778734030298799080169219919222879591016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_400 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 400 ⟨false,
  51800382891358480422500185703447833778734030298799080169219919222879591016⟩ ⟨false, 0⟩ ⟨false,
  122183080507095270239912723584134764628637502846457312462911526731998475948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_800 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 800 ⟨false,
  122183080507095270239912723584134764628637502846457312462911526731998475948⟩ ⟨false, 0⟩ ⟨false,
  183243516192434187478338606316125937383809684791030951759476572782541847200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_1200 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 1200 ⟨false,
  183243516192434187478338606316125937383809684791030951759476572782541847200⟩ ⟨false, 0⟩ ⟨false,
  286206886074810125159275120684161651128807424687241842763884244930082059032⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_1600 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 1600 ⟨false,
  286206886074810125159275120684161651128807424687241842763884244930082059032⟩ ⟨false, 0⟩ ⟨false,
  440722573225201960516403464604466821256137296228924070407186039462938295972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_2000 : bothSeg evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr 400 2000 ⟨false,
  440722573225201960516403464604466821256137296228924070407186039462938295972⟩ ⟨false, 0⟩ ⟨false,
  644896240424682520025107224298862819075585438167838255067046928284985350244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1482_2400 : bothLoop evalE (oGrid.idx 1482) (oGrid.dm 1482) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1482) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  644896240424682520025107224298862819075585438167838255067046928284985350244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1482 : oGrid.row evalE 1482 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1482_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1482_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1482_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1482_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1482_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1482_2000).1
    (bothLoop_sound b_1482_2400).1))))))

theorem n_row_1482 : nGrid.row evalE 1482 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1482_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1482_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1482_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1482_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1482_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1482_2000).2 (bothLoop_sound b_1482_2400).2))))))

theorem b_1483_0 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  52301872234387090311363751086609229085177948197809346301465626427050255238⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_400 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 400 ⟨false,
  52301872234387090311363751086609229085177948197809346301465626427050255238⟩ ⟨false, 0⟩ ⟨false,
  122842915029611026074716744534982368971536756838880692603451592840314232056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_800 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 800 ⟨false,
  122842915029611026074716744534982368971536756838880692603451592840314232056⟩ ⟨false, 0⟩ ⟨false,
  184007596883686482178560466051706786141543417059668178779955514706062170366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_1200 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 1200 ⟨false,
  184007596883686482178560466051706786141543417059668178779955514706062170366⟩ ⟨false, 0⟩ ⟨false,
  287277968401196094638237858924322826967733573201695644304974023779272674100⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_1600 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 1600 ⟨false,
  287277968401196094638237858924322826967733573201695644304974023779272674100⟩ ⟨false, 0⟩ ⟨false,
  442061574332690664326770810385512871234349339339205733021965761230894624708⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_2000 : bothSeg evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr 400 2000 ⟨false,
  442061574332690664326770810385512871234349339339205733021965761230894624708⟩ ⟨false, 0⟩ ⟨false,
  646472200421057494500127318465090997204717164132064555757329675857244105438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1483_2400 : bothLoop evalE (oGrid.idx 1483) (oGrid.dm 1483) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1483) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  646472200421057494500127318465090997204717164132064555757329675857244105438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1483 : oGrid.row evalE 1483 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1483_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1483_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1483_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1483_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1483_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1483_2000).1
    (bothLoop_sound b_1483_2400).1))))))

theorem n_row_1483 : nGrid.row evalE 1483 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1483_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1483_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1483_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1483_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1483_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1483_2000).2 (bothLoop_sound b_1483_2400).2))))))

theorem b_1484_0 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  52804986857039474879573313869275848770264860517103535664353653244334701746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_400 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 400 ⟨false,
  52804986857039474879573313869275848770264860517103535664353653244334701746⟩ ⟨false, 0⟩ ⟨false,
  123493926559634531464226775321042962993076280545215916035668998983914304292⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_800 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 800 ⟨false,
  123493926559634531464226775321042962993076280545215916035668998983914304292⟩ ⟨false, 0⟩ ⟨false,
  184768403933967574996603825176961996182329918482175057406006877055468980948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_1200 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 1200 ⟨false,
  184768403933967574996603825176961996182329918482175057406006877055468980948⟩ ⟨false, 0⟩ ⟨false,
  288345757399343354916232637643606068756216074496652285519806674501815508180⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_1600 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 1600 ⟨false,
  288345757399343354916232637643606068756216074496652285519806674501815508180⟩ ⟨false, 0⟩ ⟨false,
  443397296293407175768758970129368284915002322785857734455894167372161354104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_2000 : bothSeg evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr 400 2000 ⟨false,
  443397296293407175768758970129368284915002322785857734455894167372161354104⟩ ⟨false, 0⟩ ⟨false,
  648044913826087361025107296745599605022884944912027257603668294973956986404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1484_2400 : bothLoop evalE (oGrid.idx 1484) (oGrid.dm 1484) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1484) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  648044913826087361025107296745599605022884944912027257603668294973956986404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1484 : oGrid.row evalE 1484 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1484_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1484_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1484_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1484_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1484_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1484_2000).1
    (bothLoop_sound b_1484_2400).1))))))

theorem n_row_1484 : nGrid.row evalE 1484 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1484_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1484_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1484_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1484_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1484_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1484_2000).2 (bothLoop_sound b_1484_2400).2))))))

theorem b_1485_0 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  53309639130962716239869838908780576340347046598426170351924991158082654324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_400 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 400 ⟨false,
  53309639130962716239869838908780576340347046598426170351924991158082654324⟩ ⟨false, 0⟩ ⟨false,
  124135979665068299643579837683946695129073963860192766271825560598866607980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_800 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 800 ⟨false,
  124135979665068299643579837683946695129073963860192766271825560598866607980⟩ ⟨false, 0⟩ ⟨false,
  185525818093532733805243153397344115250600042171817618381786715695794545254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_1200 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 1200 ⟨false,
  185525818093532733805243153397344115250600042171817618381786715695794545254⟩ ⟨false, 0⟩ ⟨false,
  289410133786593999986345577223486615166041153501116920670024197707307540310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_1600 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 1600 ⟨false,
  289410133786593999986345577223486615166041153501116920670024197707307540310⟩ ⟨false, 0⟩ ⟨false,
  444729619764979314766985143661596831536643170066080746547905991643232669524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_2000 : bothSeg evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr 400 2000 ⟨false,
  444729619764979314766985143661596831536643170066080746547905991643232669524⟩ ⟨false, 0⟩ ⟨false,
  649614261235900545205284077424207861582578077044485181603354678909729967972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1485_2400 : bothLoop evalE (oGrid.idx 1485) (oGrid.dm 1485) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1485) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  649614261235900545205284077424207861582578077044485181603354678909729967972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1485 : oGrid.row evalE 1485 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1485_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1485_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1485_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1485_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1485_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1485_2000).1
    (bothLoop_sound b_1485_2400).1))))))

theorem n_row_1485 : nGrid.row evalE 1485 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1485_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1485_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1485_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1485_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1485_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1485_2000).2 (bothLoop_sound b_1485_2400).2))))))

theorem b_1486_0 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  53815721176553759073361850873088336005214007632023018910159131121660927042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_400 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 400 ⟨false,
  53815721176553759073361850873088336005214007632023018910159131121660927042⟩ ⟨false, 0⟩ ⟨false,
  124768914500477919924099866363009363639410692121632646036978041593134571394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_800 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 800 ⟨false,
  124768914500477919924099866363009363639410692121632646036978041593134571394⟩ ⟨false, 0⟩ ⟨false,
  186279701206139586101930143078578719189846703889597585417939070262044974456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_1200 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 1200 ⟨false,
  186279701206139586101930143078578719189846703889597585417939070262044974456⟩ ⟨false, 0⟩ ⟨false,
  290470959373899166246370121760955265961875184076494329588474321341367356002⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_1600 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 1600 ⟨false,
  290470959373899166246370121760955265961875184076494329588474321341367356002⟩ ⟨false, 0⟩ ⟨false,
  446058406498754635902733446080316561314360527183356037803988437245874317550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_2000 : bothSeg evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr 400 2000 ⟨false,
  446058406498754635902733446080316561314360527183356037803988437245874317550⟩ ⟨false, 0⟩ ⟨false,
  651180104340425739562248472150566034478796618445905584091544325499953772528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1486_2400 : bothLoop evalE (oGrid.idx 1486) (oGrid.dm 1486) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1486) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  651180104340425739562248472150566034478796618445905584091544325499953772528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1486 : oGrid.row evalE 1486 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1486_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1486_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1486_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1486_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1486_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1486_2000).1
    (bothLoop_sound b_1486_2400).1))))))

theorem n_row_1486 : nGrid.row evalE 1486 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1486_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1486_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1486_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1486_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1486_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1486_2000).2 (bothLoop_sound b_1486_2400).2))))))

theorem b_1487_0 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  54323123295500748640479141005597809310229616834613983614769811320093856854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_400 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 400 ⟨false,
  54323123295500748640479141005597809310229616834613983614769811320093856854⟩ ⟨false, 0⟩ ⟨false,
  125392600415812385697667885860148895788498877420566178029561943832691075242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_800 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 800 ⟨false,
  125392600415812385697667885860148895788498877420566178029561943832691075242⟩ ⟨false, 0⟩ ⟨false,
  187029920067695848056749298597307805506481409846691787852369864947752647770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_1200 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 1200 ⟨false,
  187029920067695848056749298597307805506481409846691787852369864947752647770⟩ ⟨false, 0⟩ ⟨false,
  291528100924466514088262540439350092727053357290067046211031380098665850770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_1600 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 1600 ⟨false,
  291528100924466514088262540439350092727053357290067046211031380098665850770⟩ ⟨false, 0⟩ ⟨false,
  447383523198447734385765020975033627306321569064236925954108433809111883248⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_2000 : bothSeg evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr 400 2000 ⟨false,
  447383523198447734385765020975033627306321569064236925954108433809111883248⟩ ⟨false, 0⟩ ⟨false,
  652742309782039129841088987390609381333309013730288111501554408812937678368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1487_2400 : bothLoop evalE (oGrid.idx 1487) (oGrid.dm 1487) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1487) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  652742309782039129841088987390609381333309013730288111501554408812937678368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1487 : oGrid.row evalE 1487 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1487_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1487_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1487_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1487_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1487_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1487_2000).1
    (bothLoop_sound b_1487_2400).1))))))

theorem n_row_1487 : nGrid.row evalE 1487 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1487_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1487_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1487_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1487_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1487_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1487_2000).2 (bothLoop_sound b_1487_2400).2))))))

end SandierSerfaty.CertData.Box
