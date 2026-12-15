/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1416–1427

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1416_0 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  22227863242946822215797272226011993187816523833430340408625991423597014484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_400 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 400 ⟨false,
  22227863242946822215797272226011993187816523833430340408625991423597014484⟩ ⟨false, 0⟩ ⟨false,
  67178851055249752656467623892895530529825688898031786382219711199648997890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_800 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 800 ⟨false,
  67178851055249752656467623892895530529825688898031786382219711199648997890⟩ ⟨false, 0⟩ ⟨false,
  128767274156115484910143009195867076713796397865276677444632999404016609840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_1200 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 1200 ⟨false,
  128767274156115484910143009195867076713796397865276677444632999404016609840⟩ ⟨false, 0⟩ ⟨false,
  211436264237972201091279597854514472075311591567852797513688224250823649004⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_1600 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 1600 ⟨false,
  211436264237972201091279597854514472075311591567852797513688224250823649004⟩ ⟨false, 0⟩ ⟨false,
  348303757550623913057926681970736226519131764811400866012811116843266228922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_2000 : bothSeg evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr 400 2000 ⟨false,
  348303757550623913057926681970736226519131764811400866012811116843266228922⟩ ⟨false, 0⟩ ⟨false,
  536913270822004822223697306845730328513026682777080328837896734877320830310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1416_2400 : bothLoop evalE (oGrid.idx 1416) (oGrid.dm 1416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1416) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  536913270822004822223697306845730328513026682777080328837896734877320830310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1416 : oGrid.row evalE 1416 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1416_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1416_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1416_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1416_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1416_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1416_2000).1
    (bothLoop_sound b_1416_2400).1))))))

theorem n_row_1416 : nGrid.row evalE 1416 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1416_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1416_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1416_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1416_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1416_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1416_2000).2 (bothLoop_sound b_1416_2400).2))))))

theorem b_1417_0 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  22645521119585090402738602708066694184161403102388742038155010307537088710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_400 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 400 ⟨false,
  22645521119585090402738602708066694184161403102388742038155010307537088710⟩ ⟨false, 0⟩ ⟨false,
  68062863492592032579802276538755586203626989707601850012826158616378407492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_800 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 800 ⟨false,
  68062863492592032579802276538755586203626989707601850012826158616378407492⟩ ⟨false, 0⟩ ⟨false,
  129629457355361015947525022384078022359145261821021490978921021760727246114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_1200 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 1200 ⟨false,
  129629457355361015947525022384078022359145261821021490978921021760727246114⟩ ⟨false, 0⟩ ⟨false,
  212605634355254260524415667464176076587033688044964856626667639141793747044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_1600 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 1600 ⟨false,
  212605634355254260524415667464176076587033688044964856626667639141793747044⟩ ⟨false, 0⟩ ⟨false,
  349739972741897986853492407189947073375450663556359066205466739785789895512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_2000 : bothSeg evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr 400 2000 ⟨false,
  349739972741897986853492407189947073375450663556359066205466739785789895512⟩ ⟨false, 0⟩ ⟨false,
  538584156163907264562023042620663768869389235222565212517493593618696031856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1417_2400 : bothLoop evalE (oGrid.idx 1417) (oGrid.dm 1417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1417) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  538584156163907264562023042620663768869389235222565212517493593618696031856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1417 : oGrid.row evalE 1417 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1417_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1417_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1417_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1417_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1417_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1417_2000).1
    (bothLoop_sound b_1417_2400).1))))))

theorem n_row_1417 : nGrid.row evalE 1417 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1417_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1417_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1417_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1417_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1417_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1417_2000).2 (bothLoop_sound b_1417_2400).2))))))

theorem b_1418_0 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  23063709416073914312607898197073007330006191377436046143054595225830109416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_400 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 400 ⟨false,
  23063709416073914312607898197073007330006191377436046143054595225830109416⟩ ⟨false, 0⟩ ⟨false,
  68948452004928931692609320170621270988100654950188515740873693109182823004⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_800 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 800 ⟨false,
  68948452004928931692609320170621270988100654950188515740873693109182823004⟩ ⟨false, 0⟩ ⟨false,
  130491003535566480641274057823021509902814053963378308628542224967897244620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_1200 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 1200 ⟨false,
  130491003535566480641274057823021509902814053963378308628542224967897244620⟩ ⟨false, 0⟩ ⟨false,
  213774402325920690641098836224484086949358425407281938675577748482209738746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_1600 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 1600 ⟨false,
  213774402325920690641098836224484086949358425407281938675577748482209738746⟩ ⟨false, 0⟩ ⟨false,
  351175604162906049338533953084331797242430425646226526880904529497370558666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_2000 : bothSeg evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr 400 2000 ⟨false,
  351175604162906049338533953084331797242430425646226526880904529497370558666⟩ ⟨false, 0⟩ ⟨false,
  540254494531985615199160689802993651712987822364969818209368427832481948318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1418_2400 : bothLoop evalE (oGrid.idx 1418) (oGrid.dm 1418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1418) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  540254494531985615199160689802993651712987822364969818209368427832481948318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1418 : oGrid.row evalE 1418 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1418_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1418_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1418_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1418_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1418_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1418_2000).1
    (bothLoop_sound b_1418_2400).1))))))

theorem n_row_1418 : nGrid.row evalE 1418 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1418_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1418_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1418_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1418_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1418_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1418_2000).2 (bothLoop_sound b_1418_2400).2))))))

theorem b_1419_0 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  23482427435618257927919294679969744342060891498641237045475331373447796976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_400 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 400 ⟨false,
  23482427435618257927919294679969744342060891498641237045475331373447796976⟩ ⟨false, 0⟩ ⟨false,
  69835508764613932585617700655939278397539491939466355335368580343623863248⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_800 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 800 ⟨false,
  69835508764613932585617700655939278397539491939466355335368580343623863248⟩ ⟨false, 0⟩ ⟨false,
  131351873644470997640888923416964063037895929005244064909269378333415556504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_1200 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 1200 ⟨false,
  131351873644470997640888923416964063037895929005244064909269378333415556504⟩ ⟨false, 0⟩ ⟨false,
  214942533189526149449419657490226783809175653030476754807516541812263821376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_1600 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 1600 ⟨false,
  214942533189526149449419657490226783809175653030476754807516541812263821376⟩ ⟨false, 0⟩ ⟨false,
  352610616785782942665036275873534495640625050043465863962527464716483352210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_2000 : bothSeg evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr 400 2000 ⟨false,
  352610616785782942665036275873534495640625050043465863962527464716483352210⟩ ⟨false, 0⟩ ⟨false,
  541924250831383781662066231699806731718283025339059583771117568020836038542⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1419_2400 : bothLoop evalE (oGrid.idx 1419) (oGrid.dm 1419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1419) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  541924250831383781662066231699806731718283025339059583771117568020836038542⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1419 : oGrid.row evalE 1419 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1419_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1419_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1419_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1419_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1419_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1419_2000).1
    (bothLoop_sound b_1419_2400).1))))))

theorem n_row_1419 : nGrid.row evalE 1419 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1419_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1419_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1419_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1419_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1419_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1419_2000).2 (bothLoop_sound b_1419_2400).2))))))

theorem b_1420_0 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  23901673683790422225808718126469374672528833755227432539789317720475377676⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_400 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 400 ⟨false,
  23901673683790422225808718126469374672528833755227432539789317720475377676⟩ ⟨false, 0⟩ ⟨false,
  70723939375455477814073715130555871933900881959115014867367501689022575500⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_800 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 800 ⟨false,
  70723939375455477814073715130555871933900881959115014867367501689022575500⟩ ⟨false, 0⟩ ⟨false,
  132212060946399338666194361124852775137940331337077208035111683897890570736⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_1200 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 1200 ⟨false,
  132212060946399338666194361124852775137940331337077208035111683897890570736⟩ ⟨false, 0⟩ ⟨false,
  216110023380972513827447322726046254599103860965844609213769471793329570160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_1600 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 1600 ⟨false,
  216110023380972513827447322726046254599103860965844609213769471793329570160⟩ ⟨false, 0⟩ ⟨false,
  354045006978133522061468080785857941864805692584767165421417989625114050728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_2000 : bothSeg evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr 400 2000 ⟨false,
  354045006978133522061468080785857941864805692584767165421417989625114050728⟩ ⟨false, 0⟩ ⟨false,
  543593421362801483209243675502243298804298580006400974253706629460922515596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1420_2400 : bothLoop evalE (oGrid.idx 1420) (oGrid.dm 1420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1420) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  543593421362801483209243675502243298804298580006400974253706629460922515596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1420 : oGrid.row evalE 1420 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1420_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1420_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1420_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1420_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1420_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1420_2000).1
    (bothLoop_sound b_1420_2400).1))))))

theorem n_row_1420 : nGrid.row evalE 1420 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1420_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1420_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1420_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1420_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1420_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1420_2000).2 (bothLoop_sound b_1420_2400).2))))))

theorem b_1421_0 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  24321442839135551033348355023001482044989203960593658735394892466345437602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_400 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 400 ⟨false,
  24321442839135551033348355023001482044989203960593658735394892466345437602⟩ ⟨false, 0⟩ ⟨false,
  71613618156783221445590357789797266368352996434984390138274573576864237202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_800 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 800 ⟨false,
  71613618156783221445590357789797266368352996434984390138274573576864237202⟩ ⟨false, 0⟩ ⟨false,
  133071509241425662347284546341287335130982075891604433891654215949310965170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_1200 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 1200 ⟨false,
  133071509241425662347284546341287335130982075891604433891654215949310965170⟩ ⟨false, 0⟩ ⟨false,
  217276818321285474675026337850161926918586596676726490233394105098046808862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_1600 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 1600 ⟨false,
  217276818321285474675026337850161926918586596676726490233394105098046808862⟩ ⟨false, 0⟩ ⟨false,
  355478720093809060047655734198650168983162482074054107166581988659279786200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_2000 : bothSeg evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr 400 2000 ⟨false,
  355478720093809060047655734198650168983162482074054107166581988659279786200⟩ ⟨false, 0⟩ ⟨false,
  545261951413270575340449682224033532727372969598595596900678855607253294426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1421_2400 : bothLoop evalE (oGrid.idx 1421) (oGrid.dm 1421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1421) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  545261951413270575340449682224033532727372969598595596900678855607253294426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1421 : oGrid.row evalE 1421 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1421_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1421_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1421_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1421_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1421_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1421_2000).1
    (bothLoop_sound b_1421_2400).1))))))

theorem n_row_1421 : nGrid.row evalE 1421 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1421_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1421_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1421_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1421_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1421_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1421_2000).2 (bothLoop_sound b_1421_2400).2))))))

theorem b_1422_0 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  24741738651859980730244320666216976043780740654447193470104426359071815154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_400 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 400 ⟨false,
  24741738651859980730244320666216976043780740654447193470104426359071815154⟩ ⟨false, 0⟩ ⟨false,
  72504447123547624105212838775813085155175046611900380007775056454817347056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_800 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 800 ⟨false,
  72504447123547624105212838775813085155175046611900380007775056454817347056⟩ ⟨false, 0⟩ ⟨false,
  133930219201858850839092693163582223579630046219273651009382220836620048098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_1200 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 1200 ⟨false,
  133930219201858850839092693163582223579630046219273651009382220836620048098⟩ ⟨false, 0⟩ ⟨false,
  218442921455610905456484966201061270537732136356942657809909850268680065414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_1600 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 1600 ⟨false,
  218442921455610905456484966201061270537732136356942657809909850268680065414⟩ ⟨false, 0⟩ ⟨false,
  356911759510903424275050736180698199927144520366176819182639976779367357590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_2000 : bothSeg evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr 400 2000 ⟨false,
  356911759510903424275050736180698199927144520366176819182639976779367357590⟩ ⟨false, 0⟩ ⟨false,
  546929844294151147922277705437215499335294380438963956579503992824125833952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1422_2400 : bothLoop evalE (oGrid.idx 1422) (oGrid.dm 1422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1422) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  546929844294151147922277705437215499335294380438963956579503992824125833952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1422 : oGrid.row evalE 1422 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1422_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1422_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1422_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1422_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1422_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1422_2000).1
    (bothLoop_sound b_1422_2400).1))))))

theorem n_row_1422 : nGrid.row evalE 1422 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1422_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1422_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1422_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1422_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1422_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1422_2000).2 (bothLoop_sound b_1422_2400).2))))))

theorem b_1423_0 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  25162560778337318386722847174873116299392421382115778573166730009587894284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_400 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 400 ⟨false,
  25162560778337318386722847174873116299392421382115778573166730009587894284⟩ ⟨false, 0⟩ ⟨false,
  73396295441841666487937783260253111640080169656550269878465724495628123028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_800 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 800 ⟨false,
  73396295441841666487937783260253111640080169656550269878465724495628123028⟩ ⟨false, 0⟩ ⟨false,
  134788148417605312410051346279653424091363258195022640041840493269395737060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_1200 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 1200 ⟨false,
  134788148417605312410051346279653424091363258195022640041840493269395737060⟩ ⟨false, 0⟩ ⟨false,
  219608292208831305891972598025524716932065990685860447857069433814360497930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_1600 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 1600 ⟨false,
  219608292208831305891972598025524716932065990685860447857069433814360497930⟩ ⟨false, 0⟩ ⟨false,
  358344084587369330750057609701565745505012860475839498667196709181671599176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_2000 : bothSeg evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr 400 2000 ⟨false,
  358344084587369330750057609701565745505012860475839498667196709181671599176⟩ ⟨false, 0⟩ ⟨false,
  548597059296747698687625216994473241169836473111330658837517155562551757594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1423_2400 : bothLoop evalE (oGrid.idx 1423) (oGrid.dm 1423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1423) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  548597059296747698687625216994473241169836473111330658837517155562551757594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1423 : oGrid.row evalE 1423 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1423_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1423_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1423_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1423_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1423_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1423_2000).1
    (bothLoop_sound b_1423_2400).1))))))

theorem n_row_1423 : nGrid.row evalE 1423 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1423_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1423_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1423_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1423_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1423_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1423_2000).2 (bothLoop_sound b_1423_2400).2))))))

theorem b_1424_0 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  25583910514868664920675629711234239565016703763101220007715465408578707660⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_400 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 400 ⟨false,
  25583910514868664920675629711234239565016703763101220007715465408578707660⟩ ⟨false, 0⟩ ⟨false,
  74289051364463989315957300939353837151791466495123733875577203668913043794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_800 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 800 ⟨false,
  74289051364463989315957300939353837151791466495123733875577203668913043794⟩ ⟨false, 0⟩ ⟨false,
  135645286138946545218951615664811506125499881246988179562461615965608541620⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_1200 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 1200 ⟨false,
  135645286138946545218951615664811506125499881246988179562461615965608541620⟩ ⟨false, 0⟩ ⟨false,
  220772921067240104873226160241798751444971977812769679720417964445727052968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_1600 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 1600 ⟨false,
  220772921067240104873226160241798751444971977812769679720417964445727052968⟩ ⟨false, 0⟩ ⟨false,
  359775685742692456516170863799341668004579554995767025301187507198743991940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_2000 : bothSeg evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr 400 2000 ⟨false,
  359775685742692456516170863799341668004579554995767025301187507198743991940⟩ ⟨false, 0⟩ ⟨false,
  550263586773983166185128176150408892718857715337041492817084992175839611514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1424_2400 : bothLoop evalE (oGrid.idx 1424) (oGrid.dm 1424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1424) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  550263586773983166185128176150408892718857715337041492817084992175839611514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1424 : oGrid.row evalE 1424 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1424_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1424_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1424_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1424_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1424_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1424_2000).1
    (bothLoop_sound b_1424_2400).1))))))

theorem n_row_1424 : nGrid.row evalE 1424 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1424_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1424_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1424_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1424_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1424_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1424_2000).2 (bothLoop_sound b_1424_2400).2))))))

theorem b_1425_0 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  26005791859496893334623584859413441544204427809089464945765371800395543634⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_400 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 400 ⟨false,
  26005791859496893334623584859413441544204427809089464945765371800395543634⟩ ⟨false, 0⟩ ⟨false,
  75182580972830748274618480121056627936795102290163857560138714269737341526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_800 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 800 ⟨false,
  75182580972830748274618480121056627936795102290163857560138714269737341526⟩ ⟨false, 0⟩ ⟨false,
  136501598111211271945836857888999053416863201785063122500039190241468050910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_1200 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 1200 ⟨false,
  136501598111211271945836857888999053416863201785063122500039190241468050910⟩ ⟨false, 0⟩ ⟨false,
  221936774037134261825642225212384112327901362304968098365123380435697939338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_1600 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 1600 ⟨false,
  221936774037134261825642225212384112327901362304968098365123380435697939338⟩ ⟨false, 0⟩ ⟨false,
  361206528916483851016745086146922548354652469389129626218302059029414807380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_2000 : bothSeg evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr 400 2000 ⟨false,
  361206528916483851016745086146922548354652469389129626218302059029414807380⟩ ⟨false, 0⟩ ⟨false,
  551929392598991261400721076828893408110182388918233977226180975473029666474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1425_2400 : bothLoop evalE (oGrid.idx 1425) (oGrid.dm 1425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1425) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  551929392598991261400721076828893408110182388918233977226180975473029666474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1425 : oGrid.row evalE 1425 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1425_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1425_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1425_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1425_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1425_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1425_2000).1
    (bothLoop_sound b_1425_2400).1))))))

theorem n_row_1425 : nGrid.row evalE 1425 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1425_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1425_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1425_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1425_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1425_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1425_2000).2 (bothLoop_sound b_1425_2400).2))))))

theorem b_1426_0 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  26428207788271621373183038379633061262121969018293868986193583324795087364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_400 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 400 ⟨false,
  26428207788271621373183038379633061262121969018293868986193583324795087364⟩ ⟨false, 0⟩ ⟨false,
  76076755394255277559358297030395116959373171471172381902037200042871136760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_800 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 800 ⟨false,
  76076755394255277559358297030395116959373171471172381902037200042871136760⟩ ⟨false, 0⟩ ⟨false,
  137357056584527820902826560985395868201367060494417606151253564019001281178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_1200 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 1200 ⟨false,
  137357056584527820902826560985395868201367060494417606151253564019001281178⟩ ⟨false, 0⟩ ⟨false,
  223099821954036804571985685454580905137188032723290388692585908252153049754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_1600 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 1600 ⟨false,
  223099821954036804571985685454580905137188032723290388692585908252153049754⟩ ⟨false, 0⟩ ⟨false,
  362636584877702284193675287793865775852481876188310512194303312213634201350⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_2000 : bothSeg evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr 400 2000 ⟨false,
  362636584877702284193675287793865775852481876188310512194303312213634201350⟩ ⟨false, 0⟩ ⟨false,
  553594447474338736106932758292439877799833059144733739448200963082402825846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1426_2400 : bothLoop evalE (oGrid.idx 1426) (oGrid.dm 1426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1426) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  553594447474338736106932758292439877799833059144733739448200963082402825846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1426 : oGrid.row evalE 1426 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1426_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1426_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1426_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1426_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1426_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1426_2000).1
    (bothLoop_sound b_1426_2400).1))))))

theorem n_row_1426 : nGrid.row evalE 1426 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1426_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1426_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1426_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1426_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1426_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1426_2000).2 (bothLoop_sound b_1426_2400).2))))))

theorem b_1427_0 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  26851164727671957900803981028906900500857456209085015237898085946079379638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_400 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 400 ⟨false,
  26851164727671957900803981028906900500857456209085015237898085946079379638⟩ ⟨false, 0⟩ ⟨false,
  76971437859339866653749085394816598346361573202517229403653999995566621930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_800 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 800 ⟨false,
  76971437859339866653749085394816598346361573202517229403653999995566621930⟩ ⟨false, 0⟩ ⟨false,
  138211651957617224217620290187522943637357889848873458794456274213439560968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_1200 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 1200 ⟨false,
  138211651957617224217620290187522943637357889848873458794456274213439560968⟩ ⟨false, 0⟩ ⟨false,
  224262054759543352689909244153447495369942946680189634849138232875027342246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_1600 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 1600 ⟨false,
  224262054759543352689909244153447495369942946680189634849138232875027342246⟩ ⟨false, 0⟩ ⟨false,
  364065843501500580314106870894212332236414251465571255589860605543037014080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_2000 : bothSeg evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr 400 2000 ⟨false,
  364065843501500580314106870894212332236414251465571255589860605543037014080⟩ ⟨false, 0⟩ ⟨false,
  555258741208871636932369198656379763945889198637262285276804999529578192804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1427_2400 : bothLoop evalE (oGrid.idx 1427) (oGrid.dm 1427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1427) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  555258741208871636932369198656379763945889198637262285276804999529578192804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1427 : oGrid.row evalE 1427 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1427_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1427_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1427_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1427_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1427_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1427_2000).1
    (bothLoop_sound b_1427_2400).1))))))

theorem n_row_1427 : nGrid.row evalE 1427 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1427_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1427_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1427_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1427_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1427_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1427_2000).2 (bothLoop_sound b_1427_2400).2))))))

end SandierSerfaty.CertData.Box
