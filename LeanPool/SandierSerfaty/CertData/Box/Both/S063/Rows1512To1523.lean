/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1512–1523

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1512_0 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66897836682492321222360939816775759566775302362602528725206739353887326984⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_400 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 400 ⟨false,
  66897836682492321222360939816775759566775302362602528725206739353887326984⟩ ⟨false, 0⟩ ⟨false,
  137573951717907366294088428402366407388861708376415340144332842288829787476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_800 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 800 ⟨false,
  137573951717907366294088428402366407388861708376415340144332842288829787476⟩ ⟨false, 0⟩ ⟨false,
  204103409038324225320623572466862991079958970494548684751511590565664066452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_1200 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 1200 ⟨false,
  204103409038324225320623572466862991079958970494548684751511590565664066452⟩ ⟨false, 0⟩ ⟨false,
  316268133274550356039249998183362824151866312145006442447388846344323938688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_1600 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 1600 ⟨false,
  316268133274550356039249998183362824151866312145006442447388846344323938688⟩ ⟨false, 0⟩ ⟨false,
  478827313364636628390267511169560524043053372032580146201808367752252507788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_2000 : bothSeg evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr 400 2000 ⟨false,
  478827313364636628390267511169560524043053372032580146201808367752252507788⟩ ⟨false, 0⟩ ⟨false,
  690123661349586573415000067390308748065472158753245335269365472293156393018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1512_2400 : bothLoop evalE (oGrid.idx 1512) (oGrid.dm 1512) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1512) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  690123661349586573415000067390308748065472158753245335269365472293156393018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1512 : oGrid.row evalE 1512 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1512_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1512_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1512_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1512_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1512_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1512_2000).1
    (bothLoop_sound b_1512_2400).1))))))

theorem n_row_1512 : nGrid.row evalE 1512 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1512_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1512_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1512_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1512_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1512_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1512_2000).2 (bothLoop_sound b_1512_2400).2))))))

theorem b_1513_0 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67366654753886535479060896832000266350523421835343321132334814537075761548⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_400 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 400 ⟨false,
  67366654753886535479060896832000266350523421835343321132334814537075761548⟩ ⟨false, 0⟩ ⟨false,
  137909565820284640271897109336337452958782669164665386594010027449036659548⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_800 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 800 ⟨false,
  137909565820284640271897109336337452958782669164665386594010027449036659548⟩ ⟨false, 0⟩ ⟨false,
  204696543497833358438550155576591598184037462634080787031822260841510281198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_1200 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 1200 ⟨false,
  204696543497833358438550155576591598184037462634080787031822260841510281198⟩ ⟨false, 0⟩ ⟨false,
  317167664860363118271653314702300507580230722547987696695856622331080502244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_1600 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 1600 ⟨false,
  317167664860363118271653314702300507580230722547987696695856622331080502244⟩ ⟨false, 0⟩ ⟨false,
  479995163644468708455999556446230003160478770792379529221935368378534863494⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_2000 : bothSeg evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr 400 2000 ⟨false,
  479995163644468708455999556446230003160478770792379529221935368378534863494⟩ ⟨false, 0⟩ ⟨false,
  691529420753660302010047273765285195348606298824353608587727031978597849676⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1513_2400 : bothLoop evalE (oGrid.idx 1513) (oGrid.dm 1513) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1513) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  691529420753660302010047273765285195348606298824353608587727031978597849676⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1513 : oGrid.row evalE 1513 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1513_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1513_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1513_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1513_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1513_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1513_2000).1
    (bothLoop_sound b_1513_2400).1))))))

theorem n_row_1513 : nGrid.row evalE 1513 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1513_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1513_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1513_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1513_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1513_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1513_2000).2 (bothLoop_sound b_1513_2400).2))))))

theorem b_1514_0 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67829999949374041506960600426623083404007721996327142194680052849256290976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_400 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 400 ⟨false,
  67829999949374041506960600426623083404007721996327142194680052849256290976⟩ ⟨false, 0⟩ ⟨false,
  138232440760607679718749329340010711973380220884959901154224421951727022044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_800 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 800 ⟨false,
  138232440760607679718749329340010711973380220884959901154224421951727022044⟩ ⟨false, 0⟩ ⟨false,
  205280904172904716185503255000477554506659416419091446044877842346411090490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_1200 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 1200 ⟨false,
  205280904172904716185503255000477554506659416419091446044877842346411090490⟩ ⟨false, 0⟩ ⟨false,
  318058402032492164739377083743045320883526680295355323465359974226105359686⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_1600 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 1600 ⟨false,
  318058402032492164739377083743045320883526680295355323465359974226105359686⟩ ⟨false, 0⟩ ⟨false,
  481154231948099747045096696307493207157389904031610689717709640687274552802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_2000 : bothSeg evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr 400 2000 ⟨false,
  481154231948099747045096696307493207157389904031610689717709640687274552802⟩ ⟨false, 0⟩ ⟨false,
  692926428926686655237166893486386043307976919837632674072568657334816757226⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1514_2400 : bothLoop evalE (oGrid.idx 1514) (oGrid.dm 1514) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1514) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  692926428926686655237166893486386043307976919837632674072568657334816757226⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1514 : oGrid.row evalE 1514 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1514_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1514_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1514_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1514_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1514_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1514_2000).1
    (bothLoop_sound b_1514_2400).1))))))

theorem n_row_1514 : nGrid.row evalE 1514 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1514_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1514_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1514_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1514_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1514_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1514_2000).2 (bothLoop_sound b_1514_2400).2))))))

theorem b_1515_0 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68287507866858908086822590733891499505979962555971315512344045091384758500⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_400 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 400 ⟨false,
  68287507866858908086822590733891499505979962555971315512344045091384758500⟩ ⟨false, 0⟩ ⟨false,
  138542496607082242172260038728279981913971389586846904618113024880829886030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_800 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 800 ⟨false,
  138542496607082242172260038728279981913971389586846904618113024880829886030⟩ ⟨false, 0⟩ ⟨false,
  205856306686188689549122816011664923543293895490120244048651785849470013420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_1200 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 1200 ⟨false,
  205856306686188689549122816011664923543293895490120244048651785849470013420⟩ ⟨false, 0⟩ ⟨false,
  318940160383769686404507810825508420726093850922946460030129989435937336070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_1600 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 1600 ⟨false,
  318940160383769686404507810825508420726093850922946460030129989435937336070⟩ ⟨false, 0⟩ ⟨false,
  482304333811892961215548374990037968262584286314553556550130778631035884140⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_2000 : bothSeg evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr 400 2000 ⟨false,
  482304333811892961215548374990037968262584286314553556550130778631035884140⟩ ⟨false, 0⟩ ⟨false,
  694314501345910818031552438243757727464632733007076871053282569790318781798⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1515_2400 : bothLoop evalE (oGrid.idx 1515) (oGrid.dm 1515) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1515) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  694314501345910818031552438243757727464632733007076871053282569790318781798⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1515 : oGrid.row evalE 1515 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1515_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1515_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1515_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1515_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1515_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1515_2000).1
    (bothLoop_sound b_1515_2400).1))))))

theorem n_row_1515 : nGrid.row evalE 1515 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1515_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1515_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1515_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1515_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1515_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1515_2000).2 (bothLoop_sound b_1515_2400).2))))))

theorem b_1516_0 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68738809907406237392893050276415700868588888994172568115184346417213566712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_400 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 400 ⟨false,
  68738809907406237392893050276415700868588888994172568115184346417213566712⟩ ⟨false, 0⟩ ⟨false,
  138839633241015035917351574017535213888086917687770742406457533404221914596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_800 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 800 ⟨false,
  138839633241015035917351574017535213888086917687770742406457533404221914596⟩ ⟨false, 0⟩ ⟨false,
  206422545036961487040029435498289046746364122320448256337474215125048902802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_1200 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 1200 ⟨false,
  206422545036961487040029435498289046746364122320448256337474215125048902802⟩ ⟨false, 0⟩ ⟨false,
  319812733883753178332099146524884504413035870335333809895005830706273380734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_1600 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 1600 ⟨false,
  319812733883753178332099146524884504413035870335333809895005830706273380734⟩ ⟨false, 0⟩ ⟨false,
  483445263149042394957338190084534006849658108022237522300987599282490019916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_2000 : bothSeg evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr 400 2000 ⟨false,
  483445263149042394957338190084534006849658108022237522300987599282490019916⟩ ⟨false, 0⟩ ⟨false,
  695693431865486950062698741991064112282870151881467231357177860742185255850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1516_2400 : bothLoop evalE (oGrid.idx 1516) (oGrid.dm 1516) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1516) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  695693431865486950062698741991064112282870151881467231357177860742185255850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1516 : oGrid.row evalE 1516 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1516_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1516_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1516_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1516_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1516_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1516_2000).1
    (bothLoop_sound b_1516_2400).1))))))

theorem n_row_1516 : nGrid.row evalE 1516 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1516_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1516_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1516_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1516_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1516_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1516_2000).2 (bothLoop_sound b_1516_2400).2))))))

theorem b_1517_0 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69183531794983159024309066117727713541161785127603697053670386741241460958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_400 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 400 ⟨false,
  69183531794983159024309066117727713541161785127603697053670386741241460958⟩ ⟨false, 0⟩ ⟨false,
  139123767560560215820389829176103057654430555224192898652959434390828163718⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_800 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 800 ⟨false,
  139123767560560215820389829176103057654430555224192898652959434390828163718⟩ ⟨false, 0⟩ ⟨false,
  206979429043314571445314213394891634594564725368254572611934243338324924444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_1200 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 1200 ⟨false,
  206979429043314571445314213394891634594564725368254572611934243338324924444⟩ ⟨false, 0⟩ ⟨false,
  320675932320914644516126335281349167570888585412658575916565861323457507710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_1600 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 1600 ⟨false,
  320675932320914644516126335281349167570888585412658575916565861323457507710⟩ ⟨false, 0⟩ ⟨false,
  484576829691761955216278076416218368438352343270242964859697382855424583072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_2000 : bothSeg evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr 400 2000 ⟨false,
  484576829691761955216278076416218368438352343270242964859697382855424583072⟩ ⟨false, 0⟩ ⟨false,
  697063030158667142510129412477122725887872257176443534808473224115900592128⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1517_2400 : bothLoop evalE (oGrid.idx 1517) (oGrid.dm 1517) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1517) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  697063030158667142510129412477122725887872257176443534808473224115900592128⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1517 : oGrid.row evalE 1517 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1517_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1517_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1517_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1517_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1517_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1517_2000).1
    (bothLoop_sound b_1517_2400).1))))))

theorem n_row_1517 : nGrid.row evalE 1517 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1517_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1517_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1517_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1517_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1517_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1517_2000).2 (bothLoop_sound b_1517_2400).2))))))

theorem b_1518_0 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69621306101661239861692917891319103698046443277929947055361527145485233752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_400 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 400 ⟨false,
  69621306101661239861692917891319103698046443277929947055361527145485233752⟩ ⟨false, 0⟩ ⟨false,
  139394803504329765908293464444378146637679294603984947395460764451364371132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_800 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 800 ⟨false,
  139394803504329765908293464444378146637679294603984947395460764451364371132⟩ ⟨false, 0⟩ ⟨false,
  207526756922108514181618493559860323511949806991500644176756735223611112896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_1200 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 1200 ⟨false,
  207526756922108514181618493559860323511949806991500644176756735223611112896⟩ ⟨false, 0⟩ ⟨false,
  321529553882594220806628637516767219753806370289626674240482918552734415508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_1600 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 1600 ⟨false,
  321529553882594220806628637516767219753806370289626674240482918552734415508⟩ ⟨false, 0⟩ ⟨false,
  485698831571238866244214624478406519037087352443573550185644055636960928504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_2000 : bothSeg evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr 400 2000 ⟨false,
  485698831571238866244214624478406519037087352443573550185644055636960928504⟩ ⟨false, 0⟩ ⟨false,
  698423094297754793183144764253814077824711885115691065749112242662794065276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1518_2400 : bothLoop evalE (oGrid.idx 1518) (oGrid.dm 1518) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1518) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  698423094297754793183144764253814077824711885115691065749112242662794065276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1518 : oGrid.row evalE 1518 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1518_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1518_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1518_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1518_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1518_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1518_2000).1
    (bothLoop_sound b_1518_2400).1))))))

theorem n_row_1518 : nGrid.row evalE 1518 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1518_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1518_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1518_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1518_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1518_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1518_2000).2 (bothLoop_sound b_1518_2400).2))))))

theorem b_1519_0 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70051757872698078894328342683747015560541750128879931321362327990422223208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_400 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 400 ⟨false,
  70051757872698078894328342683747015560541750128879931321362327990422223208⟩ ⟨false, 0⟩ ⟨false,
  139652674678201962463684645478168426543515792092114835564218225835939249974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_800 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 800 ⟨false,
  139652674678201962463684645478168426543515792092114835564218225835939249974⟩ ⟨false, 0⟩ ⟨false,
  208064352276965374659628622306246949822203171327757144508113945821203553938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_1200 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 1200 ⟨false,
  208064352276965374659628622306246949822203171327757144508113945821203553938⟩ ⟨false, 0⟩ ⟨false,
  322373422142992323348845041032088729424347992055203454567711249405831335536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_1600 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 1600 ⟨false,
  322373422142992323348845041032088729424347992055203454567711249405831335536⟩ ⟨false, 0⟩ ⟨false,
  486811092305625649686276317057792018061323397900330840793428110137702736708⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_2000 : bothSeg evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr 400 2000 ⟨false,
  486811092305625649686276317057792018061323397900330840793428110137702736708⟩ ⟨false, 0⟩ ⟨false,
  699773447742096507395491372387802380285765980199268390942056355200466419396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1519_2400 : bothLoop evalE (oGrid.idx 1519) (oGrid.dm 1519) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1519) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  699773447742096507395491372387802380285765980199268390942056355200466419396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1519 : oGrid.row evalE 1519 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1519_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1519_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1519_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1519_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1519_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1519_2000).1
    (bothLoop_sound b_1519_2400).1))))))

theorem n_row_1519 : nGrid.row evalE 1519 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1519_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1519_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1519_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1519_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1519_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1519_2000).2 (bothLoop_sound b_1519_2400).2))))))

theorem b_1520_0 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70474501474046256281460823058315492730232516660490767371169316210212296950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_400 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 400 ⟨false,
  70474501474046256281460823058315492730232516660490767371169316210212296950⟩ ⟨false, 0⟩ ⟨false,
  139897286319223554453237488195488904283128422351746147816674500123596742602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_800 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 800 ⟨false,
  139897286319223554453237488195488904283128422351746147816674500123596742602⟩ ⟨false, 0⟩ ⟨false,
  208592013129656856913669095611829119782026552855235202231479894780748240474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_1200 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 1200 ⟨false,
  208592013129656856913669095611829119782026552855235202231479894780748240474⟩ ⟨false, 0⟩ ⟨false,
  323207335094557574787008585860107879488916758753825124121366775694718093372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_1600 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 1600 ⟨false,
  323207335094557574787008585860107879488916758753825124121366775694718093372⟩ ⟨false, 0⟩ ⟨false,
  487913409831427882657689808211009926100059504584601268867140387037809907922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_2000 : bothSeg evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr 400 2000 ⟨false,
  487913409831427882657689808211009926100059504584601268867140387037809907922⟩ ⟨false, 0⟩ ⟨false,
  701113888369469776847712771157082582671303267725656990290401432099477707890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1520_2400 : bothLoop evalE (oGrid.idx 1520) (oGrid.dm 1520) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1520) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  701113888369469776847712771157082582671303267725656990290401432099477707890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1520 : oGrid.row evalE 1520 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1520_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1520_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1520_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1520_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1520_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1520_2000).1
    (bothLoop_sound b_1520_2400).1))))))

theorem n_row_1520 : nGrid.row evalE 1520 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1520_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1520_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1520_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1520_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1520_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1520_2000).2 (bothLoop_sound b_1520_2400).2))))))

theorem b_1521_0 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70889169720724587243957367306566734627201619237102125443432368708863942646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_400 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 400 ⟨false,
  70889169720724587243957367306566734627201619237102125443432368708863942646⟩ ⟨false, 0⟩ ⟨false,
  140128576084637055270058269680576964892783923210790505340226010392282210202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_800 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 800 ⟨false,
  140128576084637055270058269680576964892783923210790505340226010392282210202⟩ ⟨false, 0⟩ ⟨false,
  209109570944102911242619521033424437369239891260388221441353628216957332894⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_1200 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 1200 ⟨false,
  209109570944102911242619521033424437369239891260388221441353628216957332894⟩ ⟨false, 0⟩ ⟨false,
  324031124171985175978008445762916469049450635292640893032425270785974602044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_1600 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 1600 ⟨false,
  324031124171985175978008445762916469049450635292640893032425270785974602044⟩ ⟨false, 0⟩ ⟨false,
  489005615527502401555236524263309421571492197194063039699745499632143086344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_2000 : bothSeg evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr 400 2000 ⟨false,
  489005615527502401555236524263309421571492197194063039699745499632143086344⟩ ⟨false, 0⟩ ⟨false,
  702444247500081104262483024626001329129918651656401382969763184019811952532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1521_2400 : bothLoop evalE (oGrid.idx 1521) (oGrid.dm 1521) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1521) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  702444247500081104262483024626001329129918651656401382969763184019811952532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1521 : oGrid.row evalE 1521 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1521_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1521_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1521_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1521_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1521_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1521_2000).1
    (bothLoop_sound b_1521_2400).1))))))

theorem n_row_1521 : nGrid.row evalE 1521 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1521_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1521_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1521_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1521_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1521_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1521_2000).2 (bothLoop_sound b_1521_2400).2))))))

theorem b_1522_0 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71295378077970970185728124480182299853638886482731929543931165744882525846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_400 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 400 ⟨false,
  71295378077970970185728124480182299853638886482731929543931165744882525846⟩ ⟨false, 0⟩ ⟨false,
  140346470361171718975451918894646785254924652169942816890847180395986876400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_800 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 800 ⟨false,
  140346470361171718975451918894646785254924652169942816890847180395986876400⟩ ⟨false, 0⟩ ⟨false,
  209616840948678010065145679608627310173919890166310315670041656422345440384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_1200 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 1200 ⟨false,
  209616840948678010065145679608627310173919890166310315670041656422345440384⟩ ⟨false, 0⟩ ⟨false,
  324844604574522952416895531460659072937037688914301451112008840259830146190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_1600 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 1600 ⟨false,
  324844604574522952416895531460659072937037688914301451112008840259830146190⟩ ⟨false, 0⟩ ⟨false,
  490087524537363180805186829054934332185371788090053734838939508529821547256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_2000 : bothSeg evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr 400 2000 ⟨false,
  490087524537363180805186829054934332185371788090053734838939508529821547256⟩ ⟨false, 0⟩ ⟨false,
  703764340218871802974989908212263395191450454528139710876061695442931580834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1522_2400 : bothLoop evalE (oGrid.idx 1522) (oGrid.dm 1522) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1522) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  703764340218871802974989908212263395191450454528139710876061695442931580834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1522 : oGrid.row evalE 1522 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1522_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1522_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1522_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1522_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1522_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1522_2000).1
    (bothLoop_sound b_1522_2400).1))))))

theorem n_row_1522 : nGrid.row evalE 1522 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1522_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1522_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1522_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1522_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1522_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1522_2000).2 (bothLoop_sound b_1522_2400).2))))))

theorem b_1523_0 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71692754336758299502016358817461451789446695510550223187915674705569954966⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_400 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 400 ⟨false,
  71692754336758299502016358817461451789446695510550223187915674705569954966⟩ ⟨false, 0⟩ ⟨false,
  140550930611321897028795615670833164432513288048860578702448468489201636786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_800 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 800 ⟨false,
  140550930611321897028795615670833164432513288048860578702448468489201636786⟩ ⟨false, 0⟩ ⟨false,
  210113680123999311270456021528352083683588610822459361017053660454066179460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_1200 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 1200 ⟨false,
  210113680123999311270456021528352083683588610822459361017053660454066179460⟩ ⟨false, 0⟩ ⟨false,
  325647633253759288654430190431785295814146344139644190592317030379125131524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_1600 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 1600 ⟨false,
  325647633253759288654430190431785295814146344139644190592317030379125131524⟩ ⟨false, 0⟩ ⟨false,
  491158993756969099827771150216356585983958086498687919518273916068690768640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_2000 : bothSeg evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr 400 2000 ⟨false,
  491158993756969099827771150216356585983958086498687919518273916068690768640⟩ ⟨false, 0⟩ ⟨false,
  705074023363305684758655647139389694986112855963539484606505068065839110408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1523_2400 : bothLoop evalE (oGrid.idx 1523) (oGrid.dm 1523) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1523) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  705074023363305684758655647139389694986112855963539484606505068065839110408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1523 : oGrid.row evalE 1523 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1523_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1523_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1523_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1523_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1523_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1523_2000).1
    (bothLoop_sound b_1523_2400).1))))))

theorem n_row_1523 : nGrid.row evalE 1523 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1523_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1523_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1523_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1523_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1523_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1523_2000).2 (bothLoop_sound b_1523_2400).2))))))

end SandierSerfaty.CertData.Box
