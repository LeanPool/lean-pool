/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1632–1643

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1632_0 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59594132004365004206332572752663968609082095900029614572753068778957555274⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_400 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 400 ⟨false,
  59594132004365004206332572752663968609082095900029614572753068778957555274⟩ ⟨false, 0⟩ ⟨false,
  132700649399347319119509543619610679702649989282038081483096598984306261172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_800 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 800 ⟨false,
  132700649399347319119509543619610679702649989282038081483096598984306261172⟩ ⟨false, 0⟩ ⟨false,
  239044918942610533096151782453302696843616369785976501375522641505692751594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_1200 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 1200 ⟨false,
  239044918942610533096151782453302696843616369785976501375522641505692751594⟩ ⟨false, 0⟩ ⟨false,
  387822406188158577748596813096891778945979251207153138850700231476748508378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_1600 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 1600 ⟨false,
  387822406188158577748596813096891778945979251207153138850700231476748508378⟩ ⟨false, 0⟩ ⟨false,
  582653609908816552655324634079383434417833931157565514096754987361879735430⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_2000 : bothSeg evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr 400 2000 ⟨false,
  582653609908816552655324634079383434417833931157565514096754987361879735430⟩ ⟨false, 0⟩ ⟨false,
  822702597416954456452900092502643187549544141331521883658291409891217709730⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1632_2400 : bothLoop evalE (oGrid.idx 1632) (oGrid.dm 1632) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1632) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  822702597416954456452900092502643187549544141331521883658291409891217709730⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1632 : oGrid.row evalE 1632 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1632_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1632_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1632_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1632_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1632_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1632_2000).1
    (bothLoop_sound b_1632_2400).1))))))

theorem n_row_1632 : nGrid.row evalE 1632 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1632_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1632_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1632_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1632_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1632_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1632_2000).2 (bothLoop_sound b_1632_2400).2))))))

theorem b_1633_0 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59648160316029964744074687086934829092968856056755217438945194454722395720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_400 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 400 ⟨false,
  59648160316029964744074687086934829092968856056755217438945194454722395720⟩ ⟨false, 0⟩ ⟨false,
  133115311792975554146813666830150726888883576681497434012595196840903156114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_800 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 800 ⟨false,
  133115311792975554146813666830150726888883576681497434012595196840903156114⟩ ⟨false, 0⟩ ⟨false,
  239800276314257519692467765414353331782061536909995897930490608172349872272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_1200 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 1200 ⟨false,
  239800276314257519692467765414353331782061536909995897930490608172349872272⟩ ⟨false, 0⟩ ⟨false,
  388881498401246549671948176771489363623851948430356095704441555218042891508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_1600 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 1600 ⟨false,
  388881498401246549671948176771489363623851948430356095704441555218042891508⟩ ⟨false, 0⟩ ⟨false,
  583982138416145613320480714806677721715144785692644047291970615121690056738⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_2000 : bothSeg evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr 400 2000 ⟨false,
  583982138416145613320480714806677721715144785692644047291970615121690056738⟩ ⟨false, 0⟩ ⟨false,
  824272323664412816732106400392962032866878067412623448863049157719506425138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1633_2400 : bothLoop evalE (oGrid.idx 1633) (oGrid.dm 1633) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1633) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  824272323664412816732106400392962032866878067412623448863049157719506425138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1633 : oGrid.row evalE 1633 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1633_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1633_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1633_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1633_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1633_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1633_2000).1
    (bothLoop_sound b_1633_2400).1))))))

theorem n_row_1633 : nGrid.row evalE 1633 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1633_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1633_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1633_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1633_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1633_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1633_2000).2 (bothLoop_sound b_1633_2400).2))))))

theorem b_1634_0 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59716605147465275518797788950406981727953546408079944184507579772039649884⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_400 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 400 ⟨false,
  59716605147465275518797788950406981727953546408079944184507579772039649884⟩ ⟨false, 0⟩ ⟨false,
  133545893605031591505341717089382646165893983831197655080151834395329411116⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_800 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 800 ⟨false,
  133545893605031591505341717089382646165893983831197655080151834395329411116⟩ ⟨false, 0⟩ ⟨false,
  240571489501600994823520107729812989634598203842514628258566743973720298694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_1200 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 1200 ⟨false,
  240571489501600994823520107729812989634598203842514628258566743973720298694⟩ ⟨false, 0⟩ ⟨false,
  389956422871733137536194230305742403307784951932460492182960393289669044078⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_1600 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 1600 ⟨false,
  389956422871733137536194230305742403307784951932460492182960393289669044078⟩ ⟨false, 0⟩ ⟨false,
  585326505549927274921654381302059626735196615681812763788402326912952440050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_2000 : bothSeg evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr 400 2000 ⟨false,
  585326505549927274921654381302059626735196615681812763788402326912952440050⟩ ⟨false, 0⟩ ⟨false,
  825857912725218773830648775858571024759633118540927433793159917701288966732⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1634_2400 : bothLoop evalE (oGrid.idx 1634) (oGrid.dm 1634) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1634) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  825857912725218773830648775858571024759633118540927433793159917701288966732⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1634 : oGrid.row evalE 1634 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1634_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1634_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1634_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1634_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1634_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1634_2000).1
    (bothLoop_sound b_1634_2400).1))))))

theorem n_row_1634 : nGrid.row evalE 1634 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1634_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1634_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1634_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1634_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1634_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1634_2000).2 (bothLoop_sound b_1634_2400).2))))))

theorem b_1635_0 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59799315362225999651157762742779372323985565469691338938761278543802970054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_400 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 400 ⟨false,
  59799315362225999651157762742779372323985565469691338938761278543802970054⟩ ⟨false, 0⟩ ⟨false,
  133992107004033231120181001162204828055776478722117352270083104037532652178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_800 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 800 ⟨false,
  133992107004033231120181001162204828055776478722117352270083104037532652178⟩ ⟨false, 0⟩ ⟨false,
  241358270703551664536046601318144675686882192316016921475521503213941382684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_1200 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 1200 ⟨false,
  241358270703551664536046601318144675686882192316016921475521503213941382684⟩ ⟨false, 0⟩ ⟨false,
  391046891779126096796320749949949664784871018053050984698821415799982622372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_1600 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 1600 ⟨false,
  391046891779126096796320749949949664784871018053050984698821415799982622372⟩ ⟨false, 0⟩ ⟨false,
  586686423444719817601902554886166127922460064361927580184680515731878872712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_2000 : bothSeg evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr 400 2000 ⟨false,
  586686423444719817601902554886166127922460064361927580184680515731878872712⟩ ⟨false, 0⟩ ⟨false,
  827459076683631172646243987648964395511594177532395317451227004168297713666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1635_2400 : bothLoop evalE (oGrid.idx 1635) (oGrid.dm 1635) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1635) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  827459076683631172646243987648964395511594177532395317451227004168297713666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1635 : oGrid.row evalE 1635 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1635_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1635_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1635_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1635_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1635_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1635_2000).1
    (bothLoop_sound b_1635_2400).1))))))

theorem n_row_1635 : nGrid.row evalE 1635 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1635_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1635_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1635_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1635_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1635_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1635_2000).2 (bothLoop_sound b_1635_2400).2))))))

theorem b_1636_0 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59896121759490833409960831978612916050457306894466123188781714151962522972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_400 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 400 ⟨false,
  59896121759490833409960831978612916050457306894466123188781714151962522972⟩ ⟨false, 0⟩ ⟨false,
  134453652004967341543148784731824976110754804022607878911697437377983142752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_800 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 800 ⟨false,
  134453652004967341543148784731824976110754804022607878911697437377983142752⟩ ⟨false, 0⟩ ⟨false,
  242160319965498876162782262331262438816413479481088765343326819851343669150⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_1200 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 1200 ⟨false,
  242160319965498876162782262331262438816413479481088765343326819851343669150⟩ ⟨false, 0⟩ ⟨false,
  392152605149486788686570051815777518008071314793860901348445790664098798792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_1600 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 1600 ⟨false,
  392152605149486788686570051815777518008071314793860901348445790664098798792⟩ ⟨false, 0⟩ ⟨false,
  588061592081721958583902425627018315889798723162917188416259114621992543422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_2000 : bothSeg evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr 400 2000 ⟨false,
  588061592081721958583902425627018315889798723162917188416259114621992543422⟩ ⟨false, 0⟩ ⟨false,
  829075515470618117073759010943982097413676203299371299718059641495181975520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1636_2400 : bothLoop evalE (oGrid.idx 1636) (oGrid.dm 1636) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1636) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  829075515470618117073759010943982097413676203299371299718059641495181975520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1636 : oGrid.row evalE 1636 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1636_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1636_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1636_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1636_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1636_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1636_2000).1
    (bothLoop_sound b_1636_2400).1))))))

theorem n_row_1636 : nGrid.row evalE 1636 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1636_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1636_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1636_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1636_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1636_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1636_2000).2 (bothLoop_sound b_1636_2400).2))))))

theorem b_1637_0 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60006833142837985480899411019312929941644929593942531229807481302943828944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_400 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 400 ⟨false,
  60006833142837985480899411019312929941644929593942531229807481302943828944⟩ ⟨false, 0⟩ ⟨false,
  134930211551624462303328185218979106896251335538540992629123055114902973736⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_800 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 800 ⟨false,
  134930211551624462303328185218979106896251335538540992629123055114902973736⟩ ⟨false, 0⟩ ⟨false,
  242977320261645120458544792156101340589333134277529394340132290773381732834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_1200 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 1200 ⟨false,
  242977320261645120458544792156101340589333134277529394340132290773381732834⟩ ⟨false, 0⟩ ⟨false,
  393273245937764503822330727977952579876197878956323700981208215501832042514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_1600 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 1600 ⟨false,
  393273245937764503822330727977952579876197878956323700981208215501832042514⟩ ⟨false, 0⟩ ⟨false,
  589451694371107032860845824186946348538021504405024105672375818331355086576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_2000 : bothSeg evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr 400 2000 ⟨false,
  589451694371107032860845824186946348538021504405024105672375818331355086576⟩ ⟨false, 0⟩ ⟨false,
  830706911946191074976716218577901750716932152001586721083933903305473668808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1637_2400 : bothLoop evalE (oGrid.idx 1637) (oGrid.dm 1637) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1637) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  830706911946191074976716218577901750716932152001586721083933903305473668808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1637 : oGrid.row evalE 1637 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1637_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1637_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1637_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1637_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1637_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1637_2000).1
    (bothLoop_sound b_1637_2400).1))))))

theorem n_row_1637 : nGrid.row evalE 1637 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1637_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1637_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1637_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1637_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1637_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1637_2000).2 (bothLoop_sound b_1637_2400).2))))))

theorem b_1638_0 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60131243771655793551119565772055390650111359700880727278228709998197549320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_400 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 400 ⟨false,
  60131243771655793551119565772055390650111359700880727278228709998197549320⟩ ⟨false, 0⟩ ⟨false,
  135421457157855195153103960246933547014047743057657986025476811704920153876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_800 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 800 ⟨false,
  135421457157855195153103960246933547014047743057657986025476811704920153876⟩ ⟨false, 0⟩ ⟨false,
  243808943136262322983962944600120157429512601319550170055461890832450320664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_1200 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 1200 ⟨false,
  243808943136262322983962944600120157429512601319550170055461890832450320664⟩ ⟨false, 0⟩ ⟨false,
  394408485669052575441047986693035617685128863468476771336206674010505324668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_1600 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 1600 ⟨false,
  394408485669052575441047986693035617685128863468476771336206674010505324668⟩ ⟨false, 0⟩ ⟨false,
  590856401793278963731435368814051653009608865986277465621043685477200113900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_2000 : bothSeg evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr 400 2000 ⟨false,
  590856401793278963731435368814051653009608865986277465621043685477200113900⟩ ⟨false, 0⟩ ⟨false,
  832352937540660773042293249774685851151574302935058480297444119752728051346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1638_2400 : bothLoop evalE (oGrid.idx 1638) (oGrid.dm 1638) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1638) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  832352937540660773042293249774685851151574302935058480297444119752728051346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1638 : oGrid.row evalE 1638 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1638_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1638_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1638_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1638_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1638_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1638_2000).1
    (bothLoop_sound b_1638_2400).1))))))

theorem n_row_1638 : nGrid.row evalE 1638 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1638_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1638_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1638_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1638_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1638_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1638_2000).2 (bothLoop_sound b_1638_2400).2))))))

theorem b_1639_0 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60269127146832394040312592871713581645870817071989285883644693185913694228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_400 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 400 ⟨false,
  60269127146832394040312592871713581645870817071989285883644693185913694228⟩ ⟨false, 0⟩ ⟨false,
  135927046522811984780441712092284017978463804335074938489454907017201622656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_800 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 800 ⟨false,
  135927046522811984780441712092284017978463804335074938489454907017201622656⟩ ⟨false, 0⟩ ⟨false,
  244654846318933525306493911422448266339672795713856032781676656379640771470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_1200 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 1200 ⟨false,
  244654846318933525306493911422448266339672795713856032781676656379640771470⟩ ⟨false, 0⟩ ⟨false,
  395557982053829882850980908093939869516866299326864800877848220596466177436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_1600 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 1600 ⟨false,
  395557982053829882850980908093939869516866299326864800877848220596466177436⟩ ⟨false, 0⟩ ⟨false,
  592275372014113623747617675457507829975377078181708154261764469145397099586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_2000 : bothSeg evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr 400 2000 ⟨false,
  592275372014113623747617675457507829975377078181708154261764469145397099586⟩ ⟨false, 0⟩ ⟨false,
  834013249869878482088587605476724582715598858620215552576468239359242280476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1639_2400 : bothLoop evalE (oGrid.idx 1639) (oGrid.dm 1639) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1639) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  834013249869878482088587605476724582715598858620215552576468239359242280476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1639 : oGrid.row evalE 1639 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1639_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1639_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1639_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1639_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1639_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1639_2000).1
    (bothLoop_sound b_1639_2400).1))))))

theorem n_row_1639 : nGrid.row evalE 1639 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1639_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1639_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1639_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1639_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1639_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1639_2000).2 (bothLoop_sound b_1639_2400).2))))))

theorem b_1640_0 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60420235808683036026541760085420198766766234614194202509620169741435381120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_400 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 400 ⟨false,
  60420235808683036026541760085420198766766234614194202509620169741435381120⟩ ⟨false, 0⟩ ⟨false,
  136446621298161233691019191862880989088708507227833194255587417652185939962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_800 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 800 ⟨false,
  136446621298161233691019191862880989088708507227833194255587417652185939962⟩ ⟨false, 0⟩ ⟨false,
  245514671491764900721244372540197509401631817112819932471503910390315174068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_1200 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 1200 ⟨false,
  245514671491764900721244372540197509401631817112819932471503910390315174068⟩ ⟨false, 0⟩ ⟨false,
  396721376755172689789503013897093716654934401606446683401129805421193495600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_1600 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 1600 ⟨false,
  396721376755172689789503013897093716654934401606446683401129805421193495600⟩ ⟨false, 0⟩ ⟨false,
  593708246652170530776558736376177593315976124684631650214031581230264297044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_2000 : bothSeg evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr 400 2000 ⟨false,
  593708246652170530776558736376177593315976124684631650214031581230264297044⟩ ⟨false, 0⟩ ⟨false,
  835687490502447637525785157106401524826672142477946884548851943595159030080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1640_2400 : bothLoop evalE (oGrid.idx 1640) (oGrid.dm 1640) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1640) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  835687490502447637525785157106401524826672142477946884548851943595159030080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1640 : oGrid.row evalE 1640 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1640_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1640_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1640_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1640_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1640_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1640_2000).1
    (bothLoop_sound b_1640_2400).1))))))

theorem n_row_1640 : nGrid.row evalE 1640 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1640_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1640_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1640_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1640_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1640_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1640_2000).2 (bothLoop_sound b_1640_2400).2))))))

theorem b_1641_0 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60584306938288624147901344913299554926932513841981974458141650053751579368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_400 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 400 ⟨false,
  60584306938288624147901344913299554926932513841981974458141650053751579368⟩ ⟨false, 0⟩ ⟨false,
  136979812639974143962709965460649385833039100950793315890030483212903783368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_800 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 800 ⟨false,
  136979812639974143962709965460649385833039100950793315890030483212903783368⟩ ⟨false, 0⟩ ⟨false,
  246388049841276497193004795903193415371421099079109767229190600857650006102⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_1200 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 1200 ⟨false,
  246388049841276497193004795903193415371421099079109767229190600857650006102⟩ ⟨false, 0⟩ ⟨false,
  397898300940645210391539039292250842396374973170460654625136609218883394984⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_1600 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 1600 ⟨false,
  397898300940645210391539039292250842396374973170460654625136609218883394984⟩ ⟨false, 0⟩ ⟨false,
  595154656830583271877262795001583312219349153731421576861536586736725871434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_2000 : bothSeg evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr 400 2000 ⟨false,
  595154656830583271877262795001583312219349153731421576861536586736725871434⟩ ⟨false, 0⟩ ⟨false,
  837375290511614187671767300386608232199426507456357488906882607547182161464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1641_2400 : bothLoop evalE (oGrid.idx 1641) (oGrid.dm 1641) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1641) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  837375290511614187671767300386608232199426507456357488906882607547182161464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1641 : oGrid.row evalE 1641 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1641_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1641_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1641_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1641_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1641_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1641_2000).1
    (bothLoop_sound b_1641_2400).1))))))

theorem n_row_1641 : nGrid.row evalE 1641 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1641_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1641_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1641_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1641_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1641_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1641_2000).2 (bothLoop_sound b_1641_2400).2))))))

theorem b_1642_0 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60761063882818773033881173343806555092680650550145776634357027365297606746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_400 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 400 ⟨false,
  60761063882818773033881173343806555092680650550145776634357027365297606746⟩ ⟨false, 0⟩ ⟨false,
  137526243454989127388350144172283212683653537135054945340590763240975308882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_800 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 800 ⟨false,
  137526243454989127388350144172283212683653537135054945340590763240975308882⟩ ⟨false, 0⟩ ⟨false,
  247274604304664549034340362775879620839099176252874576568931315718457562004⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_1200 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 1200 ⟨false,
  247274604304664549034340362775879620839099176252874576568931315718457562004⟩ ⟨false, 0⟩ ⟨false,
  399088377528561744282166134856222550084986096708336450343456573696186401096⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_1600 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 1600 ⟨false,
  399088377528561744282166134856222550084986096708336450343456573696186401096⟩ ⟨false, 0⟩ ⟨false,
  596614225423321496505671119781459740389134122278690633714528487969219085754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_2000 : bothSeg evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr 400 2000 ⟨false,
  596614225423321496505671119781459740389134122278690633714528487969219085754⟩ ⟨false, 0⟩ ⟨false,
  839076272721528511436125885230840147670771416163773649132158374884233546560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1642_2400 : bothLoop evalE (oGrid.idx 1642) (oGrid.dm 1642) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1642) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  839076272721528511436125885230840147670771416163773649132158374884233546560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1642 : oGrid.row evalE 1642 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1642_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1642_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1642_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1642_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1642_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1642_2000).1
    (bothLoop_sound b_1642_2400).1))))))

theorem n_row_1642 : nGrid.row evalE 1642 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1642_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1642_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1642_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1642_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1642_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1642_2000).2 (bothLoop_sound b_1642_2400).2))))))

theorem b_1643_0 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60950213343375235413115744868387328527900865718431508079415252997056597492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_400 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 400 ⟨false,
  60950213343375235413115744868387328527900865718431508079415252997056597492⟩ ⟨false, 0⟩ ⟨false,
  138085526230964610385606516758158215096461313934027007084819845891609992174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_800 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 800 ⟨false,
  138085526230964610385606516758158215096461313934027007084819845891609992174⟩ ⟨false, 0⟩ ⟨false,
  248173947400154183697472867797886584398632097933599348767670788080867689390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_1200 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 1200 ⟨false,
  248173947400154183697472867797886584398632097933599348767670788080867689390⟩ ⟨false, 0⟩ ⟨false,
  400291219018339207170300246844218418001766365507055365314923476586541188366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_1600 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 1600 ⟨false,
  400291219018339207170300246844218418001766365507055365314923476586541188366⟩ ⟨false, 0⟩ ⟨false,
  598086564885543305424969338060893095817988979939625457599570608688131862172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_2000 : bothSeg evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr 400 2000 ⟨false,
  598086564885543305424969338060893095817988979939625457599570608688131862172⟩ ⟨false, 0⟩ ⟨false,
  840790049537597731749446637483327822512034080085826852109611849821043489680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1643_2400 : bothLoop evalE (oGrid.idx 1643) (oGrid.dm 1643) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1643) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  840790049537597731749446637483327822512034080085826852109611849821043489680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1643 : oGrid.row evalE 1643 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1643_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1643_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1643_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1643_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1643_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1643_2000).1
    (bothLoop_sound b_1643_2400).1))))))

theorem n_row_1643 : nGrid.row evalE 1643 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1643_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1643_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1643_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1643_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1643_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1643_2000).2 (bothLoop_sound b_1643_2400).2))))))

end SandierSerfaty.CertData.Box
