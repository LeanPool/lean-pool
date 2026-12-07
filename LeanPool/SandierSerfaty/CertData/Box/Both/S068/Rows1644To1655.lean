/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1644–1655

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1644_0 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61151445750188659319915046905743851053897363975027040713930223690548219694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_400 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 400 ⟨false,
  61151445750188659319915046905743851053897363975027040713930223690548219694⟩ ⟨false, 0⟩ ⟨false,
  138657262977883548953513823564812329378353423402694015318626370919992360966⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_800 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 800 ⟨false,
  138657262977883548953513823564812329378353423402694015318626370919992360966⟩ ⟨false, 0⟩ ⟨false,
  249085681168203838958440676132223720809718064398425275740386587235644217714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_1200 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 1200 ⟨false,
  249085681168203838958440676132223720809718064398425275740386587235644217714⟩ ⟨false, 0⟩ ⟨false,
  401506427431701372221142701981064786451937394330916940103390105967175929028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_1600 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 1600 ⟨false,
  401506427431701372221142701981064786451937394330916940103390105967175929028⟩ ⟨false, 0⟩ ⟨false,
  599571277194799350598586009158462260230711039836164155270015606810736395828⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_2000 : bothSeg evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr 400 2000 ⟨false,
  599571277194799350598586009158462260230711039836164155270015606810736395828⟩ ⟨false, 0⟩ ⟨false,
  842516222887689740015475134844502696485098458366549933312206726720150300568⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1644_2400 : bothLoop evalE (oGrid.idx 1644) (oGrid.dm 1644) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1644) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  842516222887689740015475134844502696485098458366549933312206726720150300568⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1644 : oGrid.row evalE 1644 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1644_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1644_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1644_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1644_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1644_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1644_2000).1
    (bothLoop_sound b_1644_2400).1))))))

theorem n_row_1644 : nGrid.row evalE 1644 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1644_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1644_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1644_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1644_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1644_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1644_2000).2 (bothLoop_sound b_1644_2400).2))))))

theorem b_1645_0 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61364442820353222700456431829943907788946496678229019089290423789303328892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_400 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 400 ⟨false,
  61364442820353222700456431829943907788946496678229019089290423789303328892⟩ ⟨false, 0⟩ ⟨false,
  139241054080788248759420618430280167086222128304210987179189311425764970788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_800 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 800 ⟨false,
  139241054080788248759420618430280167086222128304210987179189311425764970788⟩ ⟨false, 0⟩ ⟨false,
  250009406024339985576198844245441744640562192177880460817282587852602144756⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_1200 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 1200 ⟨false,
  250009406024339985576198844245441744640562192177880460817282587852602144756⟩ ⟨false, 0⟩ ⟨false,
  402733603165513417289238589890092365588886366428396407210062952819064168544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_1600 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 1600 ⟨false,
  402733603165513417289238589890092365588886366428396407210062952819064168544⟩ ⟨false, 0⟩ ⟨false,
  601067962703867241147541425644669220486333108485540098332951640457689725548⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_2000 : bothSeg evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr 400 2000 ⟨false,
  601067962703867241147541425644669220486333108485540098332951640457689725548⟩ ⟨false, 0⟩ ⟨false,
  844254393074967526667955039632450611358238982723872150662992247879215136200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1645_2400 : bothLoop evalE (oGrid.idx 1645) (oGrid.dm 1645) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1645) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  844254393074967526667955039632450611358238982723872150662992247879215136200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1645 : oGrid.row evalE 1645 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1645_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1645_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1645_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1645_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1645_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1645_2000).1
    (bothLoop_sound b_1645_2400).1))))))

theorem n_row_1645 : nGrid.row evalE 1645 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1645_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1645_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1645_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1645_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1645_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1645_2000).2 (bothLoop_sound b_1645_2400).2))))))

theorem b_1646_0 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61588865245974992652636406973646329594331934413980389415105026225352646862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_400 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 400 ⟨false,
  61588865245974992652636406973646329594331934413980389415105026225352646862⟩ ⟨false, 0⟩ ⟨false,
  139836484437216036643605696400862736079903521712734952758778656526408451892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_800 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 800 ⟨false,
  139836484437216036643605696400862736079903521712734952758778656526408451892⟩ ⟨false, 0⟩ ⟨false,
  250944706896592701712847351845655112265762437996147316403968338661358388334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_1200 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 1200 ⟨false,
  250944706896592701712847351845655112265762437996147316403968338661358388334⟩ ⟨false, 0⟩ ⟨false,
  403972331129217324297525918005796811724344898308927312388647061970546996012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_1600 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 1600 ⟨false,
  403972331129217324297525918005796811724344898308927312388647061970546996012⟩ ⟨false, 0⟩ ⟨false,
  602576206278186801657332758864223604391996238737448415584881936953477497978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_2000 : bothSeg evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr 400 2000 ⟨false,
  602576206278186801657332758864223604391996238737448415584881936953477497978⟩ ⟨false, 0⟩ ⟨false,
  846004144915324364117454750537480451690668941850734281997130816271646007790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1646_2400 : bothLoop evalE (oGrid.idx 1646) (oGrid.dm 1646) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1646) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  846004144915324364117454750537480451690668941850734281997130816271646007790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1646 : oGrid.row evalE 1646 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1646_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1646_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1646_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1646_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1646_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1646_2000).1
    (bothLoop_sound b_1646_2400).1))))))

theorem n_row_1646 : nGrid.row evalE 1646 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1646_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1646_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1646_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1646_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1646_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1646_2000).2 (bothLoop_sound b_1646_2400).2))))))

theorem b_1647_0 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  61824364565979548801489425562292231697679453583366585750735490406447903518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_400 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 400 ⟨false,
  61824364565979548801489425562292231697679453583366585750735490406447903518⟩ ⟨false, 0⟩ ⟨false,
  140443136626973928743971941415970614068890641051303604637841985853060934300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_800 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 800 ⟨false,
  140443136626973928743971941415970614068890641051303604637841985853060934300⟩ ⟨false, 0⟩ ⟨false,
  251891166395270244316323567147128303364318330112035919498328285421746166016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_1200 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 1200 ⟨false,
  251891166395270244316323567147128303364318330112035919498328285421746166016⟩ ⟨false, 0⟩ ⟨false,
  405222193914606275962904227130249711035547583382295598883160515777715553174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_1600 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 1600 ⟨false,
  405222193914606275962904227130249711035547583382295598883160515777715553174⟩ ⟨false, 0⟩ ⟨false,
  604095590465634328034691125864332093472374587835049366081871994213482668714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_2000 : bothSeg evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr 400 2000 ⟨false,
  604095590465634328034691125864332093472374587835049366081871994213482668714⟩ ⟨false, 0⟩ ⟨false,
  847765060907157987288647431122100601511388713804073215033975248644698264080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1647_2400 : bothLoop evalE (oGrid.idx 1647) (oGrid.dm 1647) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1647) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  847765060907157987288647431122100601511388713804073215033975248644698264080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1647 : oGrid.row evalE 1647 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1647_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1647_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1647_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1647_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1647_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1647_2000).1
    (bothLoop_sound b_1647_2400).1))))))

theorem n_row_1647 : nGrid.row evalE 1647 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1647_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1647_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1647_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1647_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1647_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1647_2000).2 (bothLoop_sound b_1647_2400).2))))))

theorem b_1648_0 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62070582184520771575311107815807619165344423693883556192100939407680928132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_400 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 400 ⟨false,
  62070582184520771575311107815807619165344423693883556192100939407680928132⟩ ⟨false, 0⟩ ⟨false,
  141060590867568509322884677572047136033536812822575236777884676475141545372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_800 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 800 ⟨false,
  141060590867568509322884677572047136033536812822575236777884676475141545372⟩ ⟨false, 0⟩ ⟨false,
  252848364768388831546558585393380008432427093788784967512831009880952165818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_1200 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 1200 ⟨false,
  252848364768388831546558585393380008432427093788784967512831009880952165818⟩ ⟨false, 0⟩ ⟨false,
  406482771751254263948516410169530912671623612097349616077218743693247180078⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_1600 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 1600 ⟨false,
  406482771751254263948516410169530912671623612097349616077218743693247180078⟩ ⟨false, 0⟩ ⟨false,
  605625695451952054994210959544065157596187738801799618893609104384495731664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_2000 : bothSeg evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr 400 2000 ⟨false,
  605625695451952054994210959544065157596187738801799618893609104384495731664⟩ ⟨false, 0⟩ ⟨false,
  849536721186799985828173513944252690477538547604211075522217903866491781668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1648_2400 : bothLoop evalE (oGrid.idx 1648) (oGrid.dm 1648) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1648) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  849536721186799985828173513944252690477538547604211075522217903866491781668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1648 : oGrid.row evalE 1648 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1648_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1648_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1648_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1648_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1648_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1648_2000).1
    (bothLoop_sound b_1648_2400).1))))))

theorem n_row_1648 : nGrid.row evalE 1648 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1648_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1648_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1648_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1648_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1648_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1648_2000).2 (bothLoop_sound b_1648_2400).2))))))

theorem b_1649_0 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62327145855269196866533511197903612428991903655129250579320043404899580024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_400 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 400 ⟨false,
  62327145855269196866533511197903612428991903655129250579320043404899580024⟩ ⟨false, 0⟩ ⟨false,
  141688421772972541257146751235895554180841566009677140303204361254011535432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_800 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 800 ⟨false,
  141688421772972541257146751235895554180841566009677140303204361254011535432⟩ ⟨false, 0⟩ ⟨false,
  253815876660439157205025502374605258617861562959287966355230611943416140520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_1200 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 1200 ⟨false,
  253815876660439157205025502374605258617861562959287966355230611943416140520⟩ ⟨false, 0⟩ ⟨false,
  407753639265282429401867432943056893312581634963334298003234870690416351574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_1600 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 1600 ⟨false,
  407753639265282429401867432943056893312581634963334298003234870690416351574⟩ ⟨false, 0⟩ ⟨false,
  607166095819514356133781772932226943464531816717186577848745209528619525958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_2000 : bothSeg evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr 400 2000 ⟨false,
  607166095819514356133781772932226943464531816717186577848745209528619525958⟩ ⟨false, 0⟩ ⟨false,
  851318700287281928942143826740373229104722324042431557690184357129447763810⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1649_2400 : bothLoop evalE (oGrid.idx 1649) (oGrid.dm 1649) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1649) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  851318700287281928942143826740373229104722324042431557690184357129447763810⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1649 : oGrid.row evalE 1649 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1649_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1649_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1649_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1649_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1649_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1649_2000).1
    (bothLoop_sound b_1649_2400).1))))))

theorem n_row_1649 : nGrid.row evalE 1649 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1649_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1649_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1649_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1649_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1649_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1649_2000).2 (bothLoop_sound b_1649_2400).2))))))

theorem b_1650_0 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62593670907344450621467433990015859625120728895420316626163039536542119144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_400 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 400 ⟨false,
  62593670907344450621467433990015859625120728895420316626163039536542119144⟩ ⟨false, 0⟩ ⟨false,
  142326199387813604772184970481273909061511922807455100188374783615872711640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_800 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 800 ⟨false,
  142326199387813604772184970481273909061511922807455100188374783615872711640⟩ ⟨false, 0⟩ ⟨false,
  254793272146574933747693351890357167839900317854287159748812212766874460806⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_1200 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 1200 ⟨false,
  254793272146574933747693351890357167839900317854287159748812212766874460806⟩ ⟨false, 0⟩ ⟨false,
  409034366513547432457990855664062718268943742498874765989890639478221411420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_1600 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 1600 ⟨false,
  409034366513547432457990855664062718268943742498874765989890639478221411420⟩ ⟨false, 0⟩ ⟨false,
  608716361581515973177839363390650723070341269091253472450697472018751529910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_2000 : bothSeg evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr 400 2000 ⟨false,
  608716361581515973177839363390650723070341269091253472450697472018751529910⟩ ⟨false, 0⟩ ⟨false,
  853110568172523519442427782450131494384131730820586789438006340034108626372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1650_2400 : bothLoop evalE (oGrid.idx 1650) (oGrid.dm 1650) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1650) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  853110568172523519442427782450131494384131730820586789438006340034108626372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1650 : oGrid.row evalE 1650 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1650_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1650_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1650_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1650_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1650_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1650_2000).1
    (bothLoop_sound b_1650_2400).1))))))

theorem n_row_1650 : nGrid.row evalE 1650 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1650_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1650_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1650_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1650_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1650_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1650_2000).2 (bothLoop_sound b_1650_2400).2))))))

theorem b_1651_0 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62869763308597215087218717763098529873593282036868991782247148360409355232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_400 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 400 ⟨false,
  62869763308597215087218717763098529873593282036868991782247148360409355232⟩ ⟨false, 0⟩ ⟨false,
  142973492466855513249021262555678012944404096251245804986777379772270755064⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_800 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 800 ⟨false,
  142973492466855513249021262555678012944404096251245804986777379772270755064⟩ ⟨false, 0⟩ ⟨false,
  255780120012094212708902428251493967549539929419404778889089332291933634766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_1200 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 1200 ⟨false,
  255780120012094212708902428251493967549539929419404778889089332291933634766⟩ ⟨false, 0⟩ ⟨false,
  410324522263122599534377576258090320074928680276897697698205338999796199894⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_1600 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 1600 ⟨false,
  410324522263122599534377576258090320074928680276897697698205338999796199894⟩ ⟨false, 0⟩ ⟨false,
  610276061461453023214956782730194571822966511197252868363578142197742825658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_2000 : bothSeg evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr 400 2000 ⟨false,
  610276061461453023214956782730194571822966511197252868363578142197742825658⟩ ⟨false, 0⟩ ⟨false,
  854911893516813525828373697495923784774293079721810885015968836244521667160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1651_2400 : bothLoop evalE (oGrid.idx 1651) (oGrid.dm 1651) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1651) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  854911893516813525828373697495923784774293079721810885015968836244521667160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1651 : oGrid.row evalE 1651 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1651_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1651_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1651_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1651_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1651_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1651_2000).1
    (bothLoop_sound b_1651_2400).1))))))

theorem n_row_1651 : nGrid.row evalE 1651 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1651_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1651_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1651_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1651_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1651_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1651_2000).2 (bothLoop_sound b_1651_2400).2))))))

theorem b_1652_0 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63155017942145721641197243171271798197146423397429302762015964455819059316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_400 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 400 ⟨false,
  63155017942145721641197243171271798197146423397429302762015964455819059316⟩ ⟨false, 0⟩ ⟨false,
  143629869090228364891399200545715170094704932581933403822801972259927041400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_800 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 800 ⟨false,
  143629869090228364891399200545715170094704932581933403822801972259927041400⟩ ⟨false, 0⟩ ⟨false,
  256775988367669341322477253216530059265312212861389416325773643088403543008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_1200 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 1200 ⟨false,
  256775988367669341322477253216530059265312212861389416325773643088403543008⟩ ⟨false, 0⟩ ⟨false,
  411623674606527707203183283346133603181648094875112019361660724649467684016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_1600 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 1600 ⟨false,
  411623674606527707203183283346133603181648094875112019361660724649467684016⟩ ⟨false, 0⟩ ⟨false,
  611844763508352642715097225935226335575471126607175085111932028230575933986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_2000 : bothSeg evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr 400 2000 ⟨false,
  611844763508352642715097225935226335575471126607175085111932028230575933986⟩ ⟨false, 0⟩ ⟨false,
  856722244320039351189409473860385248800136704501315177165047946499628468328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1652_2400 : bothLoop evalE (oGrid.idx 1652) (oGrid.dm 1652) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1652) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  856722244320039351189409473860385248800136704501315177165047946499628468328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1652 : oGrid.row evalE 1652 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1652_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1652_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1652_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1652_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1652_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1652_2000).1
    (bothLoop_sound b_1652_2400).1))))))

theorem n_row_1652 : nGrid.row evalE 1652 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1652_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1652_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1652_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1652_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1652_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1652_2000).2 (bothLoop_sound b_1652_2400).2))))))

theorem b_1653_0 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63449019366363054759665292216375608388102810908425449559730286046955711544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_400 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 400 ⟨false,
  63449019366363054759665292216375608388102810908425449559730286046955711544⟩ ⟨false, 0⟩ ⟨false,
  144294896784629376566283143317400359711302149450305570570062390434162456982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_800 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 800 ⟨false,
  144294896784629376566283143317400359711302149450305570570062390434162456982⟩ ⟨false, 0⟩ ⟨false,
  257780444770547701652243277465897188712319647988637057950443080918460687366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_1200 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 1200 ⟨false,
  257780444770547701652243277465897188712319647988637057950443080918460687366⟩ ⟨false, 0⟩ ⟨false,
  412931391082929548952082463717137340447065708327539286425149031237880150404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_1600 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 1600 ⟨false,
  412931391082929548952082463717137340447065708327539286425149031237880150404⟩ ⟨false, 0⟩ ⟨false,
  613422035217973414637702110655462163488537038094007003852172565206210375262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_2000 : bothSeg evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr 400 2000 ⟨false,
  613422035217973414637702110655462163488537038094007003852172565206210375262⟩ ⟨false, 0⟩ ⟨false,
  858541188028887385239822346366402547921465107804760012421252683469016287168⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1653_2400 : bothLoop evalE (oGrid.idx 1653) (oGrid.dm 1653) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1653) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  858541188028887385239822346366402547921465107804760012421252683469016287168⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1653 : oGrid.row evalE 1653 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1653_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1653_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1653_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1653_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1653_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1653_2000).1
    (bothLoop_sound b_1653_2400).1))))))

theorem n_row_1653 : nGrid.row evalE 1653 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1653_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1653_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1653_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1653_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1653_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1653_2000).2 (bothLoop_sound b_1653_2400).2))))))

theorem b_1654_0 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63751340996093762735388946767532015648344198727975918480580641567530337014⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_400 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 400 ⟨false,
  63751340996093762735388946767532015648344198727975918480580641567530337014⟩ ⟨false, 0⟩ ⟨false,
  144968143201069759232510015346539175923775680803606165740491620913741848820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_800 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 800 ⟨false,
  144968143201069759232510015346539175923775680803606165740491620913741848820⟩ ⟨false, 0⟩ ⟨false,
  258793056902298491645679417048730445022839819972607466543869415272692677696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_1200 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 1200 ⟨false,
  258793056902298491645679417048730445022839819972607466543869415272692677696⟩ ⟨false, 0⟩ ⟨false,
  414247239355888544246704343664266436910879527770882112935090886008911201796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_1600 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 1600 ⟨false,
  414247239355888544246704343664266436910879527770882112935090886008911201796⟩ ⟨false, 0⟩ ⟨false,
  615007444210551838043354919044472614354549019735074751802319851513221218998⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_2000 : bothSeg evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr 400 2000 ⟨false,
  615007444210551838043354919044472614354549019735074751802319851513221218998⟩ ⟨false, 0⟩ ⟨false,
  860368292214589398898583044354884381890611951990173717012246012854438020470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1654_2400 : bothLoop evalE (oGrid.idx 1654) (oGrid.dm 1654) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1654) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  860368292214589398898583044354884381890611951990173717012246012854438020470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1654 : oGrid.row evalE 1654 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1654_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1654_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1654_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1654_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1654_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1654_2000).1
    (bothLoop_sound b_1654_2400).1))))))

theorem n_row_1654 : nGrid.row evalE 1654 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1654_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1654_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1654_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1654_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1654_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1654_2000).2 (bothLoop_sound b_1654_2400).2))))))

theorem b_1655_0 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64061552693449365011116045452039042175944615772680994917010331367079994214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_400 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 400 ⟨false,
  64061552693449365011116045452039042175944615772680994917010331367079994214⟩ ⟨false, 0⟩ ⟨false,
  145649177159515520057228778065528217902791020282846837498860178171939009176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_800 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 800 ⟨false,
  145649177159515520057228778065528217902791020282846837498860178171939009176⟩ ⟨false, 0⟩ ⟨false,
  259813393613453433209296768063030760821838802639126682820840260195316254198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_1200 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 1200 ⟨false,
  259813393613453433209296768063030760821838802639126682820840260195316254198⟩ ⟨false, 0⟩ ⟨false,
  415570788257999274992445908531096205877352074437433455355247259821528790310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_1600 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 1600 ⟨false,
  415570788257999274992445908531096205877352074437433455355247259821528790310⟩ ⟨false, 0⟩ ⟨false,
  616600559275442725306620905761761465381706605827174190944244915159617010980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_2000 : bothSeg evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr 400 2000 ⟨false,
  616600559275442725306620905761761465381706605827174190944244915159617010980⟩ ⟨false, 0⟩ ⟨false,
  862203125617562866511938599531340392780078792560485971874352789974225670486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1655_2400 : bothLoop evalE (oGrid.idx 1655) (oGrid.dm 1655) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1655) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  862203125617562866511938599531340392780078792560485971874352789974225670486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1655 : oGrid.row evalE 1655 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1655_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1655_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1655_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1655_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1655_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1655_2000).1
    (bothLoop_sound b_1655_2400).1))))))

theorem n_row_1655 : nGrid.row evalE 1655 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1655_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1655_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1655_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1655_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1655_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1655_2000).2 (bothLoop_sound b_1655_2400).2))))))

end SandierSerfaty.CertData.Box
