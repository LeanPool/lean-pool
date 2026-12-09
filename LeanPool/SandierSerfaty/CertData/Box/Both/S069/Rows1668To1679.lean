/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1668–1679

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1668_0 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68623297059456518946959960661335033036201045576528336056313978626765547206⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_400 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 400 ⟨false,
  68623297059456518946959960661335033036201045576528336056313978626765547206⟩ ⟨false, 0⟩ ⟨false,
  155022322229452875852415896099636005344487115182465350501266818377313615706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_800 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 800 ⟨false,
  155022322229452875852415896099636005344487115182465350501266818377313615706⟩ ⟨false, 0⟩ ⟨false,
  273591758792787452706100919785050764164378625554800681644831074601048834190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_1200 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 1200 ⟨false,
  273591758792787452706100919785050764164378625554800681644831074601048834190⟩ ⟨false, 0⟩ ⟨false,
  433288724414717047543536122756559376221302560214830566389192159287807869864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_1600 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 1600 ⟨false,
  433288724414717047543536122756559376221302560214830566389192159287807869864⟩ ⟨false, 0⟩ ⟨false,
  637823331354130335807028771758790255789966656105880736252388662620484899150⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_2000 : bothSeg evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr 400 2000 ⟨false,
  637823331354130335807028771758790255789966656105880736252388662620484899150⟩ ⟨false, 0⟩ ⟨false,
  886570320138290062353943486493922738706616749010989656776015527361000262760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1668_2400 : bothLoop evalE (oGrid.idx 1668) (oGrid.dm 1668) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1668) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  886570320138290062353943486493922738706616749010989656776015527361000262760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1668 : oGrid.row evalE 1668 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1668_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1668_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1668_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1668_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1668_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1668_2000).1
    (bothLoop_sound b_1668_2400).1))))))

theorem n_row_1668 : nGrid.row evalE 1668 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1668_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1668_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1668_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1668_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1668_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1668_2000).2 (bothLoop_sound b_1668_2400).2))))))

theorem b_1669_0 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69001209000551545416848880588356134092600901062490991612832941044195258270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_400 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 400 ⟨false,
  69001209000551545416848880588356134092600901062490991612832941044195258270⟩ ⟨false, 0⟩ ⟨false,
  155769630553364169595254494267187306288126048957396402942448713968861441910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_800 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 800 ⟨false,
  155769630553364169595254494267187306288126048957396402942448713968861441910⟩ ⟨false, 0⟩ ⟨false,
  274677491606497358350548875297978229315983943610460396120885303195355687474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_1200 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 1200 ⟨false,
  274677491606497358350548875297978229315983943610460396120885303195355687474⟩ ⟨false, 0⟩ ⟨false,
  434677332272161539766983043777795526246103593086076757200898539303950341006⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_1600 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 1600 ⟨false,
  434677332272161539766983043777795526246103593086076757200898539303950341006⟩ ⟨false, 0⟩ ⟨false,
  639481577085224182207559523129669687741523617491595973007633849753738767912⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_2000 : bothSeg evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr 400 2000 ⟨false,
  639481577085224182207559523129669687741523617491595973007633849753738767912⟩ ⟨false, 0⟩ ⟨false,
  888470603136032203831023515122040363850232090394619896582452278237854209218⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1669_2400 : bothLoop evalE (oGrid.idx 1669) (oGrid.dm 1669) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1669) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  888470603136032203831023515122040363850232090394619896582452278237854209218⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1669 : oGrid.row evalE 1669 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1669_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1669_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1669_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1669_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1669_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1669_2000).1
    (bothLoop_sound b_1669_2400).1))))))

theorem n_row_1669 : nGrid.row evalE 1669 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1669_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1669_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1669_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1669_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1669_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1669_2000).2 (bothLoop_sound b_1669_2400).2))))))

theorem b_1670_0 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69381191515743255799353844069128899558751748749424995344555275703028320422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_400 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 400 ⟨false,
  69381191515743255799353844069128899558751748749424995344555275703028320422⟩ ⟨false, 0⟩ ⟨false,
  156518908276186530693235167395365693720187477733143765302986429694580907574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_800 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 800 ⟨false,
  156518908276186530693235167395365693720187477733143765302986429694580907574⟩ ⟨false, 0⟩ ⟨false,
  275765131315867217844835550225581140864057806632278003692434351444719849674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_1200 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 1200 ⟨false,
  275765131315867217844835550225581140864057806632278003692434351444719849674⟩ ⟨false, 0⟩ ⟨false,
  436067822814437536592029906606607037873071592454814659913779057150897837178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_1600 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 1600 ⟨false,
  436067822814437536592029906606607037873071592454814659913779057150897837178⟩ ⟨false, 0⟩ ⟨false,
  641141710305717749485151756387444182997883214041616288318398170703138434920⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_2000 : bothSeg evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr 400 2000 ⟨false,
  641141710305717749485151756387444182997883214041616288318398170703138434920⟩ ⟨false, 0⟩ ⟨false,
  890372796042108934777138066687849041499160981697153022877317259116971817044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1670_2400 : bothLoop evalE (oGrid.idx 1670) (oGrid.dm 1670) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1670) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  890372796042108934777138066687849041499160981697153022877317259116971817044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1670 : oGrid.row evalE 1670 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1670_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1670_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1670_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1670_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1670_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1670_2000).1
    (bothLoop_sound b_1670_2400).1))))))

theorem n_row_1670 : nGrid.row evalE 1670 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1670_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1670_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1670_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1670_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1670_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1670_2000).2 (bothLoop_sound b_1670_2400).2))))))

theorem b_1671_0 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69762929822845830393675540653472823684750425246343316108414641131259096694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_400 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 400 ⟨false,
  69762929822845830393675540653472823684750425246343316108414641131259096694⟩ ⟨false, 0⟩ ⟨false,
  157269840704983909462016987102753250889423884325979701550863066662612888692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_800 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 800 ⟨false,
  157269840704983909462016987102753250889423884325979701550863066662612888692⟩ ⟨false, 0⟩ ⟨false,
  276854363258637819165109905888219161393861508537971885432471882904704489164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_1200 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 1200 ⟨false,
  276854363258637819165109905888219161393861508537971885432471882904704489164⟩ ⟨false, 0⟩ ⟨false,
  437459881362471867344976192173249614185544837995406451017363681628809510126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_1600 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 1600 ⟨false,
  437459881362471867344976192173249614185544837995406451017363681628809510126⟩ ⟨false, 0⟩ ⟨false,
  642803416294625737470680819226619844683977370167465224485337043077549795636⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_2000 : bothSeg evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr 400 2000 ⟨false,
  642803416294625737470680819226619844683977370167465224485337043077549795636⟩ ⟨false, 0⟩ ⟨false,
  892276584087665694544840454404027658405248548368965426345187204820378798904⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1671_2400 : bothLoop evalE (oGrid.idx 1671) (oGrid.dm 1671) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1671) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  892276584087665694544840454404027658405248548368965426345187204820378798904⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1671 : oGrid.row evalE 1671 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1671_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1671_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1671_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1671_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1671_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1671_2000).1
    (bothLoop_sound b_1671_2400).1))))))

theorem n_row_1671 : nGrid.row evalE 1671 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1671_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1671_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1671_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1671_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1671_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1671_2000).2 (bothLoop_sound b_1671_2400).2))))))

theorem b_1672_0 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70146122016380591625526916627435238794387045289669946436703643663966433468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_400 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 400 ⟨false,
  70146122016380591625526916627435238794387045289669946436703643663966433468⟩ ⟨false, 0⟩ ⟨false,
  158022126023430655907877218971082681510704491862532777167073095722025958982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_800 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 800 ⟨false,
  158022126023430655907877218971082681510704491862532777167073095722025958982⟩ ⟨false, 0⟩ ⟨false,
  277944885649166529126482013791105120983285273114136967317906445003518254224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_1200 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 1200 ⟨false,
  277944885649166529126482013791105120983285273114136967317906445003518254224⟩ ⟨false, 0⟩ ⟨false,
  438853206113876718258573666683023423673046531710539418194001165547856565892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_1600 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 1600 ⟨false,
  438853206113876718258573666683023423673046531710539418194001165547856565892⟩ ⟨false, 0⟩ ⟨false,
  644466393207730017228282707271754497546458112507072344203468813060001269692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_2000 : bothSeg evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr 400 2000 ⟨false,
  644466393207730017228282707271754497546458112507072344203468813060001269692⟩ ⟨false, 0⟩ ⟨false,
  894181665380681215479909308217499441882895430468838769211561541886205545298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1672_2400 : bothLoop evalE (oGrid.idx 1672) (oGrid.dm 1672) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1672) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  894181665380681215479909308217499441882895430468838769211561541886205545298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1672 : oGrid.row evalE 1672 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1672_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1672_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1672_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1672_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1672_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1672_2000).1
    (bothLoop_sound b_1672_2400).1))))))

theorem n_row_1672 : nGrid.row evalE 1672 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1672_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1672_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1672_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1672_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1672_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1672_2000).2 (bothLoop_sound b_1672_2400).2))))))

theorem b_1673_0 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70530480317993084413158082910148178526699499491310564178273538175257753498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_400 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 400 ⟨false,
  70530480317993084413158082910148178526699499491310564178273538175257753498⟩ ⟨false, 0⟩ ⟨false,
  158775476542228714639755998333927911889043329283685000248495447091056754908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_800 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 800 ⟨false,
  158775476542228714639755998333927911889043329283685000248495447091056754908⟩ ⟨false, 0⟩ ⟨false,
  279036410828844400089864006629922912927323722232539205428458996576857507718⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_1200 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 1200 ⟨false,
  279036410828844400089864006629922912927323722232539205428458996576857507718⟩ ⟨false, 0⟩ ⟨false,
  440247509393366574228761610673752872710384238249081861930625819288431282504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_1600 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 1600 ⟨false,
  440247509393366574228761610673752872710384238249081861930625819288431282504⟩ ⟨false, 0⟩ ⟨false,
  646130353327996437161890977341728182592797435547968175972847326133895507372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_2000 : bothSeg evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr 400 2000 ⟨false,
  646130353327996437161890977341728182592797435547968175972847326133895507372⟩ ⟨false, 0⟩ ⟨false,
  896087752156384254806805558690744003998900855250609995723076980007245281220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1673_2400 : bothLoop evalE (oGrid.idx 1673) (oGrid.dm 1673) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1673) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  896087752156384254806805558690744003998900855250609995723076980007245281220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1673 : oGrid.row evalE 1673 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1673_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1673_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1673_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1673_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1673_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1673_2000).1
    (bothLoop_sound b_1673_2400).1))))))

theorem n_row_1673 : nGrid.row evalE 1673 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1673_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1673_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1673_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1673_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1673_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1673_2000).2 (bothLoop_sound b_1673_2400).2))))))

theorem b_1674_0 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70915735703259633011567997454491265014632109159585521129724777704120378944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_400 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 400 ⟨false,
  70915735703259633011567997454491265014632109159585521129724777704120378944⟩ ⟨false, 0⟩ ⟨false,
  159529623325914296139936207385245997879925782953376659125645506998554656964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_800 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 800 ⟨false,
  159529623325914296139936207385245997879925782953376659125645506998554656964⟩ ⟨false, 0⟩ ⟨false,
  280128669892902753342133596907474955841657360076206988214658557936710192832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_1200 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 1200 ⟨false,
  280128669892902753342133596907474955841657360076206988214658557936710192832⟩ ⟨false, 0⟩ ⟨false,
  441642522279564637607553172920579477042977909421112420161965121188656091146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_1600 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 1600 ⟨false,
  441642522279564637607553172920579477042977909421112420161965121188656091146⟩ ⟨false, 0⟩ ⟨false,
  647795027692381106355976693350915380523973254323853624018252039785633426570⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_2000 : bothSeg evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr 400 2000 ⟨false,
  647795027692381106355976693350915380523973254323853624018252039785633426570⟩ ⟨false, 0⟩ ⟨false,
  897994575404059803792162814885930388359804957961105876198589984571900506382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1674_2400 : bothLoop evalE (oGrid.idx 1674) (oGrid.dm 1674) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1674) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  897994575404059803792162814885930388359804957961105876198589984571900506382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1674 : oGrid.row evalE 1674 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1674_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1674_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1674_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1674_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1674_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1674_2000).1
    (bothLoop_sound b_1674_2400).1))))))

theorem n_row_1674 : nGrid.row evalE 1674 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1674_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1674_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1674_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1674_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1674_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1674_2000).2 (bothLoop_sound b_1674_2400).2))))))

theorem b_1675_0 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71301637340072221065810508211214613865313858895597780535687602020597484980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_400 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 400 ⟨false,
  71301637340072221065810508211214613865313858895597780535687602020597484980⟩ ⟨false, 0⟩ ⟨false,
  160284315631242871124261055059946620671363670282009330252681262080261633660⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_800 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 800 ⟨false,
  160284315631242871124261055059946620671363670282009330252681262080261633660⟩ ⟨false, 0⟩ ⟨false,
  281221412128798085879540264192934792075008329594783319393847266503563103104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_1200 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 1200 ⟨false,
  281221412128798085879540264192934792075008329594783319393847266503563103104⟩ ⟨false, 0⟩ ⟨false,
  443037994043387570761227756024969798438020720948838109299754406576168786228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_1600 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 1600 ⟨false,
  443037994043387570761227756024969798438020720948838109299754406576168786228⟩ ⟨false, 0⟩ ⟨false,
  649460165530215001879447103482306296455189332359628681829220039805942111626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_2000 : bothSeg evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr 400 2000 ⟨false,
  649460165530215001879447103482306296455189332359628681829220039805942111626⟩ ⟨false, 0⟩ ⟨false,
  899901884305433620915378376276694819394336327496655282980050716737315648270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1675_2400 : bothLoop evalE (oGrid.idx 1675) (oGrid.dm 1675) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1675) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  899901884305433620915378376276694819394336327496655282980050716737315648270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1675 : oGrid.row evalE 1675 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1675_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1675_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1675_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1675_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1675_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1675_2000).1
    (bothLoop_sound b_1675_2400).1))))))

theorem n_row_1675 : nGrid.row evalE 1675 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1675_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1675_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1675_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1675_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1675_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1675_2000).2 (bothLoop_sound b_1675_2400).2))))))

theorem b_1676_0 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71687954156669879308149821654798397866083587088457264482290317266167116178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_400 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 400 ⟨false,
  71687954156669879308149821654798397866083587088457264482290317266167116178⟩ ⟨false, 0⟩ ⟨false,
  161039322475220672426640157413695901072305853861829194787284639418926803346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_800 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 800 ⟨false,
  161039322475220672426640157413695901072305853861829194787284639418926803346⟩ ⟨false, 0⟩ ⟨false,
  282314406584243485028125523612248686198170960785062982038785185756225903846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_1200 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 1200 ⟨false,
  282314406584243485028125523612248686198170960785062982038785185756225903846⟩ ⟨false, 0⟩ ⟨false,
  444433693716076746826837130281778493456759323120153636170951717121985775186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_1600 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 1600 ⟨false,
  444433693716076746826837130281778493456759323120153636170951717121985775186⟩ ⟨false, 0⟩ ⟨false,
  651125535831235084485511352208825270471371697329114386454656342064268949022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_2000 : bothSeg evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr 400 2000 ⟨false,
  651125535831235084485511352208825270471371697329114386454656342064268949022⟩ ⟨false, 0⟩ ⟨false,
  901809447802703273479224114331720244653916263918809847468427097484644839052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1676_2400 : bothLoop evalE (oGrid.idx 1676) (oGrid.dm 1676) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1676) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  901809447802703273479224114331720244653916263918809847468427097484644839052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1676 : oGrid.row evalE 1676 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1676_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1676_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1676_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1676_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1676_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1676_2000).1
    (bothLoop_sound b_1676_2400).1))))))

theorem n_row_1676 : nGrid.row evalE 1676 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1676_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1676_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1676_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1676_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1676_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1676_2000).2 (bothLoop_sound b_1676_2400).2))))))

theorem b_1677_0 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72074483243364433620176826232676849162925972220821174885430214739380705174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_400 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 400 ⟨false,
  72074483243364433620176826232676849162925972220821174885430214739380705174⟩ ⟨false, 0⟩ ⟨false,
  161794441036830557128952093025688099533670401405475129217596711667047797426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_800 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 800 ⟨false,
  161794441036830557128952093025688099533670401405475129217596711667047797426⟩ ⟨false, 0⟩ ⟨false,
  283407450468934403621288870917402781877143071437565182656783008788188895546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_1200 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 1200 ⟨false,
  283407450468934403621288870917402781877143071437565182656783008788188895546⟩ ⟨false, 0⟩ ⟨false,
  445829418490923861386394631268038623173434896210160268157420518242679951534⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_1600 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 1600 ⟨false,
  445829418490923861386394631268038623173434896210160268157420518242679951534⟩ ⟨false, 0⟩ ⟨false,
  652790935747309775426683006944690823025268763585031072337125365577205176674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_2000 : bothSeg evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr 400 2000 ⟨false,
  652790935747309775426683006944690823025268763585031072337125365577205176674⟩ ⟨false, 0⟩ ⟨false,
  903717063000263540379757328172392785518428568094408307544032380650992419626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1677_2400 : bothLoop evalE (oGrid.idx 1677) (oGrid.dm 1677) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1677) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  903717063000263540379757328172392785518428568094408307544032380650992419626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1677 : oGrid.row evalE 1677 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1677_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1677_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1677_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1677_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1677_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1677_2000).1
    (bothLoop_sound b_1677_2400).1))))))

theorem n_row_1677 : nGrid.row evalE 1677 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1677_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1677_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1677_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1677_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1677_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1677_2000).2 (bothLoop_sound b_1677_2400).2))))))

theorem b_1678_0 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72461052824550705619324779299368379207379730125523772967259799245404528608⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_400 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 400 ⟨false,
  72461052824550705619324779299368379207379730125523772967259799245404528608⟩ ⟨false, 0⟩ ⟨false,
  162549499629042321095779294702273507826687518830696771769701343987555586274⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_800 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 800 ⟨false,
  162549499629042321095779294702273507826687518830696771769701343987555586274⟩ ⟨false, 0⟩ ⟨false,
  284500372126558887892961882908657426746050644618737803271692703365665903206⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_1200 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 1200 ⟨false,
  284500372126558887892961882908657426746050644618737803271692703365665903206⟩ ⟨false, 0⟩ ⟨false,
  447224996695280997216449154003620991110285011397254491288034029817996184652⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_1600 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 1600 ⟨false,
  447224996695280997216449154003620991110285011397254491288034029817996184652⟩ ⟨false, 0⟩ ⟨false,
  654456193564448886542421356032633398901752134968477780813356337588708912634⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_2000 : bothSeg evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr 400 2000 ⟨false,
  654456193564448886542421356032633398901752134968477780813356337588708912634⟩ ⟨false, 0⟩ ⟨false,
  905624558136716268193143250053494063659959735689155089051972185654146320606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1678_2400 : bothLoop evalE (oGrid.idx 1678) (oGrid.dm 1678) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1678) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  905624558136716268193143250053494063659959735689155089051972185654146320606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1678 : oGrid.row evalE 1678 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1678_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1678_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1678_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1678_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1678_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1678_2000).1
    (bothLoop_sound b_1678_2400).1))))))

theorem n_row_1678 : nGrid.row evalE 1678 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1678_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1678_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1678_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1678_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1678_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1678_2000).2 (bothLoop_sound b_1678_2400).2))))))

theorem b_1679_0 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72847540652622535728589686134173480826264900025836371731417347613805669634⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_400 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 400 ⟨false,
  72847540652622535728589686134173480826264900025836371731417347613805669634⟩ ⟨false, 0⟩ ⟨false,
  163304376092728835872778761495937862950793729243467370566537730836155965702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_800 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 800 ⟨false,
  163304376092728835872778761495937862950793729243467370566537730836155965702⟩ ⟨false, 0⟩ ⟨false,
  285593049428713628044223562131061005656882878206659395485831611054822468916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_1200 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 1200 ⟨false,
  285593049428713628044223562131061005656882878206659395485831611054822468916⟩ ⟨false, 0⟩ ⟨false,
  448620306184476512070117738549391704239034927289431057825443196937883019330⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_1600 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 1600 ⟨false,
  448620306184476512070117738549391704239034927289431057825443196937883019330⟩ ⟨false, 0⟩ ⟨false,
  656121187096719373576285338457783781545875085033395392728523393539575564214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_2000 : bothSeg evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr 400 2000 ⟨false,
  656121187096719373576285338457783781545875085033395392728523393539575564214⟩ ⟨false, 0⟩ ⟨false,
  907531810978786050536372176389594689472658842466549499166175814764710008472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1679_2400 : bothLoop evalE (oGrid.idx 1679) (oGrid.dm 1679) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1679) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  907531810978786050536372176389594689472658842466549499166175814764710008472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1679 : oGrid.row evalE 1679 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1679_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1679_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1679_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1679_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1679_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1679_2000).1
    (bothLoop_sound b_1679_2400).1))))))

theorem n_row_1679 : nGrid.row evalE 1679 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1679_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1679_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1679_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1679_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1679_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1679_2000).2 (bothLoop_sound b_1679_2400).2))))))

end SandierSerfaty.CertData.Box
