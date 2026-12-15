/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1656–1667

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1656_0 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64379227218149762034310398309087721216784116943517673049603920923570838444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_400 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 400 ⟨false,
  64379227218149762034310398309087721216784116943517673049603920923570838444⟩ ⟨false, 0⟩ ⟨false,
  146337571510401292834958678493283174881630732390688590840796374108758741270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_800 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 800 ⟨false,
  146337571510401292834958678493283174881630732390688590840796374108758741270⟩ ⟨false, 0⟩ ⟨false,
  260841027785020508919533084839163872889730784420501380659330425375244845908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_1200 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 1200 ⟨false,
  260841027785020508919533084839163872889730784420501380659330425375244845908⟩ ⟨false, 0⟩ ⟨false,
  416901610652404051008657906893356330892521449698724219820033776627651747824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_1600 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 1600 ⟨false,
  416901610652404051008657906893356330892521449698724219820033776627651747824⟩ ⟨false, 0⟩ ⟨false,
  618200953232632628542863307685250275389669091873930837004653930586729415596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_2000 : bothSeg evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr 400 2000 ⟨false,
  618200953232632628542863307685250275389669091873930837004653930586729415596⟩ ⟨false, 0⟩ ⟨false,
  864045261008924317331697915784032878056899980877465461832628554437155693538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1656_2400 : bothLoop evalE (oGrid.idx 1656) (oGrid.dm 1656) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1656) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  864045261008924317331697915784032878056899980877465461832628554437155693538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1656 : oGrid.row evalE 1656 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1656_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1656_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1656_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1656_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1656_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1656_2000).1
    (bothLoop_sound b_1656_2400).1))))))

theorem n_row_1656 : nGrid.row evalE 1656 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1656_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1656_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1656_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1656_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1656_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1656_2000).2 (bothLoop_sound b_1656_2400).2))))))

theorem b_1657_0 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64703936787248516593976913992364903703611223965761434880320737783741097284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_400 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 400 ⟨false,
  64703936787248516593976913992364903703611223965761434880320737783741097284⟩ ⟨false, 0⟩ ⟨false,
  147032898561396898735397251761689871723418608306112515043735681165029356844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_800 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 800 ⟨false,
  147032898561396898735397251761689871723418608306112515043735681165029356844⟩ ⟨false, 0⟩ ⟨false,
  261875531755250429394255695696498247531380037810428965163630484933013257736⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_1200 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 1200 ⟨false,
  261875531755250429394255695696498247531380037810428965163630484933013257736⟩ ⟨false, 0⟩ ⟨false,
  418239278859559206539504352594980804979311882878772251261274397537144319602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_1600 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 1600 ⟨false,
  418239278859559206539504352594980804979311882878772251261274397537144319602⟩ ⟨false, 0⟩ ⟨false,
  619808198359505997273141069698654204570062320795150642502626941925915352472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_2000 : bothSeg evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr 400 2000 ⟨false,
  619808198359505997273141069698654204570062320795150642502626941925915352472⟩ ⟨false, 0⟩ ⟨false,
  865894270617255418273437949855197238289691113949744843458772753725015419952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1657_2400 : bothLoop evalE (oGrid.idx 1657) (oGrid.dm 1657) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1657) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  865894270617255418273437949855197238289691113949744843458772753725015419952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1657 : oGrid.row evalE 1657 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1657_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1657_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1657_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1657_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1657_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1657_2000).1
    (bothLoop_sound b_1657_2400).1))))))

theorem n_row_1657 : nGrid.row evalE 1657 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1657_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1657_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1657_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1657_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1657_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1657_2000).2 (bothLoop_sound b_1657_2400).2))))))

theorem b_1658_0 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65035260808932021883586024699292371660697130772033928294225016813213214624⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_400 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 400 ⟨false,
  65035260808932021883586024699292371660697130772033928294225016813213214624⟩ ⟨false, 0⟩ ⟨false,
  147734737811206630704456879054906100206510195352889953326071653114161503594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_800 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 800 ⟨false,
  147734737811206630704456879054906100206510195352889953326071653114161503594⟩ ⟨false, 0⟩ ⟨false,
  262916485053435824648316543314181291231057129296953214021175459609453449600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_1200 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 1200 ⟨false,
  262916485053435824648316543314181291231057129296953214021175459609453449600⟩ ⟨false, 0⟩ ⟨false,
  419583372391034121124148566742655969935774207624179690394241567893952078692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_1600 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 1600 ⟨false,
  419583372391034121124148566742655969935774207624179690394241567893952078692⟩ ⟨false, 0⟩ ⟨false,
  621421874124644060649645404191828412381766302048943216643117865572665917330⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_2000 : bothSeg evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr 400 2000 ⟨false,
  621421874124644060649645404191828412381766302048943216643117865572665917330⟩ ⟨false, 0⟩ ⟨false,
  867749733862401781277210011236506624225083313626055670659712432989108557996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1658_2400 : bothLoop evalE (oGrid.idx 1658) (oGrid.dm 1658) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1658) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  867749733862401781277210011236506624225083313626055670659712432989108557996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1658 : oGrid.row evalE 1658 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1658_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1658_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1658_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1658_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1658_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1658_2000).1
    (bothLoop_sound b_1658_2400).1))))))

theorem n_row_1658 : nGrid.row evalE 1658 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1658_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1658_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1658_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1658_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1658_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1658_2000).2 (bothLoop_sound b_1658_2400).2))))))

theorem b_1659_0 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65372780410096579123904662657101230310034259343884962875944288350871614442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_400 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 400 ⟨false,
  65372780410096579123904662657101230310034259343884962875944288350871614442⟩ ⟨false, 0⟩ ⟨false,
  148442670477146447305834083322642684587831594604590956108845377806555924476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_800 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 800 ⟨false,
  148442670477146447305834083322642684587831594604590956108845377806555924476⟩ ⟨false, 0⟩ ⟨false,
  263963468927488345219431595815810269919490252317049600078866580175044024380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_1200 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 1200 ⟨false,
  263963468927488345219431595815810269919490252317049600078866580175044024380⟩ ⟨false, 0⟩ ⟨false,
  420933472477088150611748874655123144003293839416231708793897869117670893280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_1600 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 1600 ⟨false,
  420933472477088150611748874655123144003293839416231708793897869117670893280⟩ ⟨false, 0⟩ ⟨false,
  623041561715401620026962351545574087754212238554868235249794761520363850950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_2000 : bothSeg evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr 400 2000 ⟨false,
  623041561715401620026962351545574087754212238554868235249794761520363850950⟩ ⟨false, 0⟩ ⟨false,
  869611231883049681056154897460176193434746368941158470978102435707070291594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1659_2400 : bothLoop evalE (oGrid.idx 1659) (oGrid.dm 1659) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1659) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  869611231883049681056154897460176193434746368941158470978102435707070291594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1659 : oGrid.row evalE 1659 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1659_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1659_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1659_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1659_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1659_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1659_2000).1
    (bothLoop_sound b_1659_2400).1))))))

theorem n_row_1659 : nGrid.row evalE 1659 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1659_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1659_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1659_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1659_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1659_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1659_2000).2 (bothLoop_sound b_1659_2400).2))))))

theorem b_1660_0 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65716082357288569039853372786553551476914309690070242062794582394058425902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_400 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 400 ⟨false,
  65716082357288569039853372786553551476914309690070242062794582394058425902⟩ ⟨false, 0⟩ ⟨false,
  149156283416084260297213197462626823132694196675849010310946328380055718886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_800 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 800 ⟨false,
  149156283416084260297213197462626823132694196675849010310946328380055718886⟩ ⟨false, 0⟩ ⟨false,
  265016070264878857357457495391970948750345161001056025325392051014236559326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_1200 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 1200 ⟨false,
  265016070264878857357457495391970948750345161001056025325392051014236559326⟩ ⟨false, 0⟩ ⟨false,
  422289165987610652613549205238214207050894109561879034532604124321469583632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_1600 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 1600 ⟨false,
  422289165987610652613549205238214207050894109561879034532604124321469583632⟩ ⟨false, 0⟩ ⟨false,
  624666847958846936171250420431257930494725483388942809467015077517138515284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_2000 : bothSeg evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr 400 2000 ⟨false,
  624666847958846936171250420431257930494725483388942809467015077517138515284⟩ ⟨false, 0⟩ ⟨false,
  871478351457665867525236852629223903157644397192487393388323018930863346954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1660_2400 : bothLoop evalE (oGrid.idx 1660) (oGrid.dm 1660) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1660) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  871478351457665867525236852629223903157644397192487393388323018930863346954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1660 : oGrid.row evalE 1660 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1660_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1660_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1660_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1660_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1660_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1660_2000).1
    (bothLoop_sound b_1660_2400).1))))))

theorem n_row_1660 : nGrid.row evalE 1660 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1660_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1660_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1660_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1660_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1660_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1660_2000).2 (bothLoop_sound b_1660_2400).2))))))

theorem b_1661_0 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66064758984974545659687695788593148554159705608164098260321488077209569484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_400 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 400 ⟨false,
  66064758984974545659687695788593148554159705608164098260321488077209569484⟩ ⟨false, 0⟩ ⟨false,
  149875169052710144409385483173207326019445641666065623255506565782139719062⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_800 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 800 ⟨false,
  149875169052710144409385483173207326019445641666065623255506565782139719062⟩ ⟨false, 0⟩ ⟨false,
  266073881520907560744320913387102400192185572341548896243918483860630035166⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_1200 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 1200 ⟨false,
  266073881520907560744320913387102400192185572341548896243918483860630035166⟩ ⟨false, 0⟩ ⟨false,
  423650045360390934858533952024956302464740535438097026900164650482146122532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_1600 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 1600 ⟨false,
  423650045360390934858533952024956302464740535438097026900164650482146122532⟩ ⟨false, 0⟩ ⟨false,
  626297325250031539573606279940539043271280290094289444967092670791511237398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_2000 : bothSeg evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr 400 2000 ⟨false,
  626297325250031539573606279940539043271280290094289444967092670791511237398⟩ ⟨false, 0⟩ ⟨false,
  873350684932767301376489592270774489512189318429214335600546235871212730710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1661_2400 : bothLoop evalE (oGrid.idx 1661) (oGrid.dm 1661) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1661) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  873350684932767301376489592270774489512189318429214335600546235871212730710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1661 : oGrid.row evalE 1661 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1661_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1661_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1661_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1661_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1661_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1661_2000).1
    (bothLoop_sound b_1661_2400).1))))))

theorem n_row_1661 : nGrid.row evalE 1661 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1661_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1661_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1661_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1661_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1661_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1661_2000).2 (bothLoop_sound b_1661_2400).2))))))

theorem b_1662_0 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66418411313719251677849444181266544283423304869929154057606078646266932650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_400 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 400 ⟨false,
  66418411313719251677849444181266544283423304869929154057606078646266932650⟩ ⟨false, 0⟩ ⟨false,
  150598928497714468569613155558389005248112023849266973427940857617209814384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_800 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 800 ⟨false,
  150598928497714468569613155558389005248112023849266973427940857617209814384⟩ ⟨false, 0⟩ ⟨false,
  267136503836882027984907606492099437064474316069486812259786103355346457842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_1200 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 1200 ⟨false,
  267136503836882027984907606492099437064474316069486812259786103355346457842⟩ ⟨false, 0⟩ ⟨false,
  425015711719296125692169488414478304356795391015060895814656793322401367604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_1600 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 1600 ⟨false,
  425015711719296125692169488414478304356795391015060895814656793322401367604⟩ ⟨false, 0⟩ ⟨false,
  627932594670167963106944292593593163906200222051743121191453791298866788256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_2000 : bothSeg evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr 400 2000 ⟨false,
  627932594670167963106944292593593163906200222051743121191453791298866788256⟩ ⟨false, 0⟩ ⟨false,
  875227833341098812040219818622722228562544401726488669506373045436681472964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1662_2400 : bothLoop evalE (oGrid.idx 1662) (oGrid.dm 1662) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1662) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  875227833341098812040219818622722228562544401726488669506373045436681472964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1662 : oGrid.row evalE 1662 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1662_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1662_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1662_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1662_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1662_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1662_2000).1
    (bothLoop_sound b_1662_2400).1))))))

theorem n_row_1662 : nGrid.row evalE 1662 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1662_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1662_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1662_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1662_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1662_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1662_2000).2 (bothLoop_sound b_1662_2400).2))))))

theorem b_1663_0 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66776643786468829702002389038240258536878830158250705413421056865564042182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_400 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 400 ⟨false,
  66776643786468829702002389038240258536878830158250705413421056865564042182⟩ ⟨false, 0⟩ ⟨false,
  151327166284071222889737547134927403465867426669228188216968971576882209388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_800 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 800 ⟨false,
  151327166284071222889737547134927403465867426669228188216968971576882209388⟩ ⟨false, 0⟩ ⟨false,
  268203541776400440188391086352148168857263988832863431045572049608186770946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_1200 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 1200 ⟨false,
  268203541776400440188391086352148168857263988832863431045572049608186770946⟩ ⟨false, 0⟩ ⟨false,
  426385769610554241036929152802789234636826379098166894146088703771398290498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_1600 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 1600 ⟨false,
  426385769610554241036929152802789234636826379098166894146088703771398290498⟩ ⟨false, 0⟩ ⟨false,
  629572260722912671344889886484091606230098283899879298480348562015396806208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_2000 : bothSeg evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr 400 2000 ⟨false,
  629572260722912671344889886484091606230098283899879298480348562015396806208⟩ ⟨false, 0⟩ ⟨false,
  877109401137915952350787225600906742721019417688419020512373842007272583416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1663_2400 : bothLoop evalE (oGrid.idx 1663) (oGrid.dm 1663) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1663) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  877109401137915952350787225600906742721019417688419020512373842007272583416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1663 : oGrid.row evalE 1663 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1663_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1663_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1663_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1663_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1663_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1663_2000).1
    (bothLoop_sound b_1663_2400).1))))))

theorem n_row_1663 : nGrid.row evalE 1663 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1663_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1663_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1663_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1663_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1663_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1663_2000).2 (bothLoop_sound b_1663_2400).2))))))

theorem b_1664_0 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67139071129601983523518551785343972665023573666769237346294178528618275738⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_400 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 400 ⟨false,
  67139071129601983523518551785343972665023573666769237346294178528618275738⟩ ⟨false, 0⟩ ⟨false,
  152059497228089295558283199609651474486355957510976537084341021050933333846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_800 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 800 ⟨false,
  152059497228089295558283199609651474486355957510976537084341021050933333846⟩ ⟨false, 0⟩ ⟨false,
  269274610186402772778236499015808464510495203705102555934229489880706135080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_1200 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 1200 ⟨false,
  269274610186402772778236499015808464510495203705102555934229489880706135080⟩ ⟨false, 0⟩ ⟨false,
  427759833863805201952055706816354070503566497863726357343943119654144657016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_1600 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 1600 ⟨false,
  427759833863805201952055706816354070503566497863726357343943119654144657016⟩ ⟨false, 0⟩ ⟨false,
  631215938195416940679943740689156649538152055268750258780412444424128619096⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_2000 : bothSeg evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr 400 2000 ⟨false,
  631215938195416940679943740689156649538152055268750258780412444424128619096⟩ ⟨false, 0⟩ ⟨false,
  878995003062035804054336336420269130695606521283494795532717270855035584744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1664_2400 : bothLoop evalE (oGrid.idx 1664) (oGrid.dm 1664) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1664) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  878995003062035804054336336420269130695606521283494795532717270855035584744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1664 : oGrid.row evalE 1664 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1664_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1664_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1664_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1664_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1664_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1664_2000).1
    (bothLoop_sound b_1664_2400).1))))))

theorem n_row_1664 : nGrid.row evalE 1664 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1664_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1664_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1664_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1664_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1664_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1664_2000).2 (bothLoop_sound b_1664_2400).2))))))

theorem b_1665_0 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67505315051512524027576908580989597783108149619615589931484970819871197514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_400 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 400 ⟨false,
  67505315051512524027576908580989597783108149619615589931484970819871197514⟩ ⟨false, 0⟩ ⟨false,
  152795543127995134252706157873968884431147913310964042250500658073492406932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_800 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 800 ⟨false,
  152795543127995134252706157873968884431147913310964042250500658073492406932⟩ ⟨false, 0⟩ ⟨false,
  270349330895753366146014916455403864155977310140287769896667004484144287994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_1200 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 1200 ⟨false,
  270349330895753366146014916455403864155977310140287769896667004484144287994⟩ ⟨false, 0⟩ ⟨false,
  429137526290683237406916376973167456293152979489132019416103917689774755910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_1600 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 1600 ⟨false,
  429137526290683237406916376973167456293152979489132019416103917689774755910⟩ ⟨false, 0⟩ ⟨false,
  632863248856909124855074655829762756298392228775660941419665750740099076822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_2000 : bothSeg evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr 400 2000 ⟨false,
  632863248856909124855074655829762756298392228775660941419665750740099076822⟩ ⟨false, 0⟩ ⟨false,
  880884260834419168772755784382172912487191147394735729924723707097852236906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1665_2400 : bothLoop evalE (oGrid.idx 1665) (oGrid.dm 1665) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1665) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  880884260834419168772755784382172912487191147394735729924723707097852236906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1665 : oGrid.row evalE 1665 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1665_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1665_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1665_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1665_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1665_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1665_2000).1
    (bothLoop_sound b_1665_2400).1))))))

theorem n_row_1665 : nGrid.row evalE 1665 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1665_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1665_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1665_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1665_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1665_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1665_2000).2 (bothLoop_sound b_1665_2400).2))))))

theorem b_1666_0 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67875006233638012784609514641732344538751406774560666807978412067221988142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_400 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 400 ⟨false,
  67875006233638012784609514641732344538751406774560666807978412067221988142⟩ ⟨false, 0⟩ ⟨false,
  153534934754961505113508808228960598364968889164153726064301800371452786340⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_800 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 800 ⟨false,
  153534934754961505113508808228960598364968889164153726064301800371452786340⟩ ⟨false, 0⟩ ⟨false,
  271427334706269594189740420037714412086623996488561959586265586989290807448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_1200 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 1200 ⟨false,
  271427334706269594189740420037714412086623996488561959586265586989290807448⟩ ⟨false, 0⟩ ⟨false,
  430518477675845385307884266961422429896831464763105470984294212318960457404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_1600 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 1600 ⟨false,
  430518477675845385307884266961422429896831464763105470984294212318960457404⟩ ⟨false, 0⟩ ⟨false,
  634513823449723018948477451457105152586101146207795706698051638189853000140⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_2000 : bothSeg evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr 400 2000 ⟨false,
  634513823449723018948477451457105152586101146207795706698051638189853000140⟩ ⟨false, 0⟩ ⟨false,
  882776805149198857463718488832464797095542053206586011997463002715210138450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1666_2400 : bothLoop evalE (oGrid.idx 1666) (oGrid.dm 1666) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1666) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  882776805149198857463718488832464797095542053206586011997463002715210138450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1666 : oGrid.row evalE 1666 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1666_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1666_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1666_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1666_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1666_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1666_2000).1
    (bothLoop_sound b_1666_2400).1))))))

theorem n_row_1666 : nGrid.row evalE 1666 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1666_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1666_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1666_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1666_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1666_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1666_2000).2 (bothLoop_sound b_1666_2400).2))))))

theorem b_1667_0 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68247782277441518776592814905859222545205820164859126046244114175128893540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_400 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 400 ⟨false,
  68247782277441518776592814905859222545205820164859126046244114175128893540⟩ ⟨false, 0⟩ ⟨false,
  154277309800089364733707224464408682329343581003750751241232839914049110618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_800 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 800 ⟨false,
  154277309800089364733707224464408682329343581003750751241232839914049110618⟩ ⟨false, 0⟩ ⟨false,
  272508259339703646189209077903466266512407033213390054663651221627961351446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_1200 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 1200 ⟨false,
  272508259339703646189209077903466266512407033213390054663651221627961351446⟩ ⟨false, 0⟩ ⟨false,
  431902325723953107230448146926940642236991743704709256109465431908943791440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_1600 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 1600 ⟨false,
  431902325723953107230448146926940642236991743704709256109465431908943791440⟩ ⟨false, 0⟩ ⟨false,
  636167299636279337263000246337220003897028496321968302289017237292577404988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_2000 : bothSeg evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr 400 2000 ⟨false,
  636167299636279337263000246337220003897028496321968302289017237292577404988⟩ ⟨false, 0⟩ ⟨false,
  884672273620661093828423566310572373810364223622542112299451703859538647974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1667_2400 : bothLoop evalE (oGrid.idx 1667) (oGrid.dm 1667) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1667) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  884672273620661093828423566310572373810364223622542112299451703859538647974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1667 : oGrid.row evalE 1667 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1667_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1667_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1667_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1667_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1667_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1667_2000).1
    (bothLoop_sound b_1667_2400).1))))))

theorem n_row_1667 : nGrid.row evalE 1667 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1667_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1667_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1667_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1667_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1667_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1667_2000).2 (bothLoop_sound b_1667_2400).2))))))

end SandierSerfaty.CertData.Box
