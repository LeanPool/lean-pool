/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 348–359

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_348_0 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 348) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1313565214932357663384963257875616722511061044300353758332563491381256179840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_348_400 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 348) oGrid.kl oGrid.kr 400 400 ⟨false,
  1313565214932357663384963257875616722511061044300353758332563491381256179840⟩ ⟨false, 0⟩ ⟨false,
  2107096632279345063958927867770086970511448906303138961558483668412451062228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_348_800 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 348) oGrid.kl oGrid.kr 400 800 ⟨false,
  2107096632279345063958927867770086970511448906303138961558483668412451062228⟩ ⟨false, 0⟩ ⟨false,
  2358812685404514232337771850903105039299300879137693350714102997030009930688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_348_1200 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 348) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2358812685404514232337771850903105039299300879137693350714102997030009930688⟩ ⟨false, 0⟩ ⟨false,
  2334738111986076669488959810731649474606078373918337945057001505981639178412⟩ ⟨false,
  36526798759700797476771948497925853378842000425174245804437477688708461880⟩ = true := by
  decide +kernel

theorem b_348_1600 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 348) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2334738111986076669488959810731649474606078373918337945057001505981639178412⟩ ⟨false,
  36526798759700797476771948497925853378842000425174245804437477688708461880⟩ ⟨false,
  2181791141501397654493422049159726646775346616138163574695389287173907817600⟩ ⟨false,
  189473769244379812472309710069848681209573758205348616166049696496439822692⟩ = true := by
  decide +kernel

theorem b_348_2000 : bothSeg evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 348) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2181791141501397654493422049159726646775346616138163574695389287173907817600⟩ ⟨false,
  189473769244379812472309710069848681209573758205348616166049696496439822692⟩ ⟨false,
  2180306691444251418945002782914728137869252790039777821677523135285097857544⟩ ⟨false,
  198024649360062502228956424912168852391500431922963207369714419437064391636⟩ = true := by
  decide +kernel

theorem b_348_2400 : bothLoop evalE (oGrid.idx 348) (oGrid.dm 348) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 348) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2180306691444251418945002782914728137869252790039777821677523135285097857544⟩ ⟨false,
  198024649360062502228956424912168852391500431922963207369714419437064391636⟩ = true := by
  decide +kernel

theorem o_row_348 : oGrid.row evalE 348 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_348_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_348_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_348_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_348_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_348_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_348_2000).1
    (bothLoop_sound b_348_2400).1))))))

theorem n_row_348 : nGrid.row evalE 348 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_348_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_348_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_348_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_348_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_348_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_348_2000).2 (bothLoop_sound b_348_2400).2))))))

theorem b_349_0 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 349) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1307469473139499459452958639966934194654212204906188246758183345341368015122⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_349_400 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 349) oGrid.kl oGrid.kr 400 400 ⟨false,
  1307469473139499459452958639966934194654212204906188246758183345341368015122⟩ ⟨false, 0⟩ ⟨false,
  2097097394561353858596954881175388237484786085117850409086608160464259208050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_349_800 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 349) oGrid.kl oGrid.kr 400 800 ⟨false,
  2097097394561353858596954881175388237484786085117850409086608160464259208050⟩ ⟨false, 0⟩ ⟨false,
  2347196298007548477340793586793863219995915058139367808699592411021039120836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_349_1200 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 349) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2347196298007548477340793586793863219995915058139367808699592411021039120836⟩ ⟨false, 0⟩ ⟨false,
  2322630425312547249025691469050746762498873572847434394423995584697056602732⟩ ⟨false,
  36793313781647492790339176725334806045036750630403574521431125381290626650⟩ = true := by
  decide +kernel

theorem b_349_1600 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 349) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2322630425312547249025691469050746762498873572847434394423995584697056602732⟩ ⟨false,
  36793313781647492790339176725334806045036750630403574521431125381290626650⟩ ⟨false,
  2170012240119486241154969172487065004614140944981272292221972402413090878842⟩ ⟨false,
  189411498974708500661061473289016563929769378496565676723454307665256350540⟩ = true := by
  decide +kernel

theorem b_349_2000 : bothSeg evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 349) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2170012240119486241154969172487065004614140944981272292221972402413090878842⟩ ⟨false,
  189411498974708500661061473289016563929769378496565676723454307665256350540⟩ ⟨false,
  2168622417488209329835103015218080747900904092880017129415212543578008685142⟩ ⟨false,
  197882068624276947183444222840212120651905742486288353360037621157127350278⟩ = true := by
  decide +kernel

theorem b_349_2400 : bothLoop evalE (oGrid.idx 349) (oGrid.dm 349) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 349) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2168622417488209329835103015218080747900904092880017129415212543578008685142⟩ ⟨false,
  197882068624276947183444222840212120651905742486288353360037621157127350278⟩ = true := by
  decide +kernel

theorem o_row_349 : oGrid.row evalE 349 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_349_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_349_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_349_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_349_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_349_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_349_2000).1
    (bothLoop_sound b_349_2400).1))))))

theorem n_row_349 : nGrid.row evalE 349 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_349_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_349_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_349_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_349_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_349_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_349_2000).2 (bothLoop_sound b_349_2400).2))))))

theorem b_350_0 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 350) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1301394216408807796528872161899890400978525028045410865010696127082016450678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_350_400 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 350) oGrid.kl oGrid.kr 400 400 ⟨false,
  1301394216408807796528872161899890400978525028045410865010696127082016450678⟩ ⟨false, 0⟩ ⟨false,
  2087131277771054812707995433300466368232181221742138656364300611258234934386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_350_800 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 350) oGrid.kl oGrid.kr 400 800 ⟨false,
  2087131277771054812707995433300466368232181221742138656364300611258234934386⟩ ⟨false, 0⟩ ⟨false,
  2335618443421447845549941000805037518572619158031544588966964881246423015728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_350_1200 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 350) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2335618443421447845549941000805037518572619158031544588966964881246423015728⟩ ⟨false, 0⟩ ⟨false,
  2310555928597325178614429311741810601721698025851089097798799964189274503638⟩ ⟨false,
  37067308335834098558587943222074807023474574296570077453633616498326287490⟩ = true := by
  decide +kernel

theorem b_350_1600 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 350) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2310555928597325178614429311741810601721698025851089097798799964189274503638⟩ ⟨false,
  37067308335834098558587943222074807023474574296570077453633616498326287490⟩ ⟨false,
  2158274780404749146847151845891847092063331236671987819342417218639493183560⟩ ⟨false,
  189348456528410130325865409072038316681841363475671355910016362048107607568⟩ = true := by
  decide +kernel

theorem b_350_2000 : bothSeg evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 350) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2158274780404749146847151845891847092063331236671987819342417218639493183560⟩ ⟨false,
  189348456528410130325865409072038316681841363475671355910016362048107607568⟩ ⟨false,
  2156977125024424865709838830635181563497365664033231359670620157227239749252⟩ ⟨false,
  197741961564228926220607782410242722500357609505190794292840824424790810248⟩ = true := by
  decide +kernel

theorem b_350_2400 : bothLoop evalE (oGrid.idx 350) (oGrid.dm 350) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 350) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2156977125024424865709838830635181563497365664033231359670620157227239749252⟩ ⟨false,
  197741961564228926220607782410242722500357609505190794292840824424790810248⟩ = true := by
  decide +kernel

theorem o_row_350 : oGrid.row evalE 350 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_350_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_350_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_350_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_350_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_350_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_350_2000).1
    (bothLoop_sound b_350_2400).1))))))

theorem n_row_350 : nGrid.row evalE 350 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_350_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_350_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_350_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_350_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_350_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_350_2000).2 (bothLoop_sound b_350_2400).2))))))

theorem b_351_0 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 351) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1295339400786147835889278873987350406088330403935358047709550443248424563348⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_351_400 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 351) oGrid.kl oGrid.kr 400 400 ⟨false,
  1295339400786147835889278873987350406088330403935358047709550443248424563348⟩ ⟨false, 0⟩ ⟨false,
  2077198220464997002742153338954657799596005338554358373933431120491036574002⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_351_800 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 351) oGrid.kl oGrid.kr 400 800 ⟨false,
  2077198220464997002742153338954657799596005338554358373933431120491036574002⟩ ⟨false, 0⟩ ⟨false,
  2324079027288974199576579317765783170252924442199137733782854906734104365144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_351_1200 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 351) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2324079027288974199576579317765783170252924442199137733782854906734104365144⟩ ⟨false, 0⟩ ⟨false,
  2298514513580512187548908402589760062534239397866958796614296908778865120594⟩ ⟨false,
  37348750433241114440218956746032482729034631943515051330532910556728915154⟩ = true := by
  decide +kernel

theorem b_351_1600 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 351) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2298514513580512187548908402589760062534239397866958796614296908778865120594⟩ ⟨false,
  37348750433241114440218956746032482729034631943515051330532910556728915154⟩ ⟨false,
  2146578555565542049910177475856949876876293842972171305747748941139801612572⟩ ⟨false,
  189284708448211252078949883478842668386980186838302542197080878195792423176⟩ = true := by
  decide +kernel

theorem b_351_2000 : bothSeg evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 351) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2146578555565542049910177475856949876876293842972171305747748941139801612572⟩ ⟨false,
  189284708448211252078949883478842668386980186838302542197080878195792423176⟩ ⟨false,
  2145370631894452144973597981622269001829386526201426368428747541329645713948⟩ ⟨false,
  197603190471640145379295154189057170036354441552453866685585242740488448104⟩ = true := by
  decide +kernel

theorem b_351_2400 : bothLoop evalE (oGrid.idx 351) (oGrid.dm 351) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 351) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2145370631894452144973597981622269001829386526201426368428747541329645713948⟩ ⟨false,
  197603190471640145379295154189057170036354441552453866685585242740488448104⟩ = true := by
  decide +kernel

theorem o_row_351 : oGrid.row evalE 351 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_351_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_351_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_351_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_351_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_351_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_351_2000).1
    (bothLoop_sound b_351_2400).1))))))

theorem n_row_351 : nGrid.row evalE 351 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_351_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_351_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_351_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_351_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_351_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_351_2000).2 (bothLoop_sound b_351_2400).2))))))

theorem b_352_0 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 352) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1289304968714872118831751762768061349809325646868572837768214149415362221642⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_352_400 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 352) oGrid.kl oGrid.kr 400 400 ⟨false,
  1289304968714872118831751762768061349809325646868572837768214149415362221642⟩ ⟨false, 0⟩ ⟨false,
  2067298133686212072534037856428941623015485323943257027802412517020647105406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_352_800 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 352) oGrid.kl oGrid.kr 400 800 ⟨false,
  2067298133686212072534037856428941623015485323943257027802412517020647105406⟩ ⟨false, 0⟩ ⟨false,
  2312577906761185867128894482481330548104526479530832381778969500842193616044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_352_1200 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 352) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2312577906761185867128894482481330548104526479530832381778969500842193616044⟩ ⟨false, 0⟩ ⟨false,
  2286506147680370995391588310489481527922034697999546451525431053842750740846⟩ ⟨false,
  37637902918170608020598850893753807596843930105043378452668246138439081450⟩ = true := by
  decide +kernel

theorem b_352_1600 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 352) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2286506147680370995391588310489481527922034697999546451525431053842750740846⟩ ⟨false,
  37637902918170608020598850893753807596843930105043378452668246138439081450⟩ ⟨false,
  2134923523202458693895267701446885271487091789250656422563711585307579285492⟩ ⟨false,
  189220527396082909516919459936350064031786838853933407414387714673610536804⟩ = true := by
  decide +kernel

theorem b_352_2000 : bothSeg evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 352) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2134923523202458693895267701446885271487091789250656422563711585307579285492⟩ ⟨false,
  189220527396082909516919459936350064031786838853933407414387714673610536804⟩ ⟨false,
  2133802890430970050022421131484038082114410191142183051887597939529655011886⟩ ⟨false,
  197465936095176028079237086932017292174181982731695185014163640605255363052⟩ = true := by
  decide +kernel

theorem b_352_2400 : bothLoop evalE (oGrid.idx 352) (oGrid.dm 352) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 352) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2133802890430970050022421131484038082114410191142183051887597939529655011886⟩ ⟨false,
  197465936095176028079237086932017292174181982731695185014163640605255363052⟩ = true := by
  decide +kernel

theorem o_row_352 : oGrid.row evalE 352 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_352_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_352_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_352_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_352_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_352_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_352_2000).1
    (bothLoop_sound b_352_2400).1))))))

theorem n_row_352 : nGrid.row evalE 352 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_352_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_352_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_352_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_352_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_352_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_352_2000).2 (bothLoop_sound b_352_2400).2))))))

theorem b_353_0 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 353) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1283290866752687338601750297699602624187496977258678230673925127881416426698⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_353_400 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 353) oGrid.kl oGrid.kr 400 400 ⟨false,
  1283290866752687338601750297699602624187496977258678230673925127881416426698⟩ ⟨false, 0⟩ ⟨false,
  2057430935121623478899492344307298583809380680071511367558145751174107879960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_353_800 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 353) oGrid.kl oGrid.kr 400 800 ⟨false,
  2057430935121623478899492344307298583809380680071511367558145751174107879960⟩ ⟨false, 0⟩ ⟨false,
  2301115043235418893585774758690046492781207501929883466244860930915593679366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_353_1200 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 353) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2301115043235418893585774758690046492781207501929883466244860930915593679366⟩ ⟨false, 0⟩ ⟨false,
  2274530854509246266537005321948927646447231876993876064598561435074392441440⟩ ⟨false,
  37934313005662037868086133182599834276871331231869711703559503317617647304⟩ = true := by
  decide +kernel

theorem b_353_1600 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 353) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2274530854509246266537005321948927646447231876993876064598561435074392441440⟩ ⟨false,
  37934313005662037868086133182599834276871331231869711703559503317617647304⟩ ⟨false,
  2123309573370768780955371730882412661115688277775031938933461122613019362304⟩ ⟨false,
  189155594144139523449719724249114819608414930450713837368659815778990726440⟩ = true := by
  decide +kernel

theorem b_353_2000 : bothSeg evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 353) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2123309573370768780955371730882412661115688277775031938933461122613019362304⟩ ⟨false,
  189155594144139523449719724249114819608414930450713837368659815778990726440⟩ ⟨false,
  2122273838935759740853346618387544336350499307394443073017047083900176206678⟩ ⟨false,
  197331321147506113734267629452159275824471182762808339296429593388532138288⟩ = true := by
  decide +kernel

theorem b_353_2400 : bothLoop evalE (oGrid.idx 353) (oGrid.dm 353) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 353) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2122273838935759740853346618387544336350499307394443073017047083900176206678⟩ ⟨false,
  197331321147506113734267629452159275824471182762808339296429593388532138288⟩ = true := by
  decide +kernel

theorem o_row_353 : oGrid.row evalE 353 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_353_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_353_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_353_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_353_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_353_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_353_2000).1
    (bothLoop_sound b_353_2400).1))))))

theorem n_row_353 : nGrid.row evalE 353 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_353_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_353_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_353_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_353_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_353_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_353_2000).2 (bothLoop_sound b_353_2400).2))))))

theorem b_354_0 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 354) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1277297042979709466315699542958033490413616622747964166759618170233862226962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_354_400 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 354) oGrid.kl oGrid.kr 400 400 ⟨false,
  1277297042979709466315699542958033490413616622747964166759618170233862226962⟩ ⟨false, 0⟩ ⟨false,
  2047596546001760983328034304005386173003959436127991684410000265286491056282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_354_800 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 354) oGrid.kl oGrid.kr 400 800 ⟨false,
  2047596546001760983328034304005386173003959436127991684410000265286491056282⟩ ⟨false, 0⟩ ⟨false,
  2289690350490565333839281277373354772900257820633688573365919844453814737654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_354_1200 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 354) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2289690350490565333839281277373354772900257820633688573365919844453814737654⟩ ⟨false, 0⟩ ⟨false,
  2262588698720225463310857403773606899038965443308197082815267673873588168124⟩ ⟨false,
  38238083621019173252858846995538000954858612545215984916038853783430318774⟩ = true := by
  decide +kernel

theorem b_354_1600 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 354) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2262588698720225463310857403773606899038965443308197082815267673873588168124⟩ ⟨false,
  38238083621019173252858846995538000954858612545215984916038853783430318774⟩ ⟨false,
  2111736773683600602922135574816849985599736779877360917613372294883194829408⟩ ⟨false,
  189090008657644033641580675952294914394087275976052150117934232773823657490⟩ = true := by
  decide +kernel

theorem b_354_2000 : bothSeg evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 354) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2111736773683600602922135574816849985599736779877360917613372294883194829408⟩ ⟨false,
  189090008657644033641580675952294914394087275976052150117934232773823657490⟩ ⟨false,
  2110783562747710813676546021128264423924564859739813977723708875114188265160⟩ ⟨false,
  197198157196117382265526974508866818821737311232054378576087082821268563884⟩ = true := by
  decide +kernel

theorem b_354_2400 : bothLoop evalE (oGrid.idx 354) (oGrid.dm 354) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 354) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2110783562747710813676546021128264423924564859739813977723708875114188265160⟩ ⟨false,
  197198157196117382265526974508866818821737311232054378576087082821268563884⟩ = true := by
  decide +kernel

theorem o_row_354 : oGrid.row evalE 354 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_354_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_354_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_354_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_354_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_354_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_354_2000).1
    (bothLoop_sound b_354_2400).1))))))

theorem n_row_354 : nGrid.row evalE 354 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_354_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_354_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_354_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_354_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_354_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_354_2000).2 (bothLoop_sound b_354_2400).2))))))

theorem b_355_0 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 355) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1271323441999013833233384180480090137378561843370044679214352623803002881734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_355_400 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 355) oGrid.kl oGrid.kr 400 400 ⟨false,
  1271323441999013833233384180480090137378561843370044679214352623803002881734⟩ ⟨false, 0⟩ ⟨false,
  2037794892299071961146749650046786935046125682487121937638691021575755827956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_355_800 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 355) oGrid.kl oGrid.kr 400 800 ⟨false,
  2037794892299071961146749650046786935046125682487121937638691021575755827956⟩ ⟨false, 0⟩ ⟨false,
  2278303676384658113894655273043653106728284736413249535152603913410853842186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_355_1200 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 355) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2278303676384658113894655273043653106728284736413249535152603913410853842186⟩ ⟨false, 0⟩ ⟨false,
  2250678999383004754637063128285909473432620403365847275574400374704830511706⟩ ⟨false,
  38549717874974342411829408261738355737339328862218567128796226355674255260⟩ = true := by
  decide +kernel

theorem b_355_1600 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 355) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2250678999383004754637063128285909473432620403365847275574400374704830511706⟩ ⟨false,
  38549717874974342411829408261738355737339328862218567128796226355674255260⟩ ⟨false,
  2100204320179820075864212473425214117776352325624887206253639758913449683832⟩ ⟨false,
  189024397078159021184680063122433711393607406603178636449556842147055083134⟩ = true := by
  decide +kernel

theorem b_355_2000 : bothSeg evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 355) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2100204320179820075864212473425214117776352325624887206253639758913449683832⟩ ⟨false,
  189024397078159021184680063122433711393607406603178636449556842147055083134⟩ ⟨false,
  2099331269588669539418637439045439589132593109644264797049303749501012437296⟩ ⟨false,
  197067069295972359117781451071051090033534029268106992248349348505893761304⟩ = true := by
  decide +kernel

theorem b_355_2400 : bothLoop evalE (oGrid.idx 355) (oGrid.dm 355) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 355) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2099331269588669539418637439045439589132593109644264797049303749501012437296⟩ ⟨false,
  197067069295972359117781451071051090033534029268106992248349348505893761304⟩ = true := by
  decide +kernel

theorem o_row_355 : oGrid.row evalE 355 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_355_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_355_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_355_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_355_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_355_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_355_2000).1
    (bothLoop_sound b_355_2400).1))))))

theorem n_row_355 : nGrid.row evalE 355 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_355_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_355_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_355_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_355_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_355_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_355_2000).2 (bothLoop_sound b_355_2400).2))))))

theorem b_356_0 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 356) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1265370017815924298658515752945221348766637718496402762452256453922161742230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_356_400 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 356) oGrid.kl oGrid.kr 400 400 ⟨false,
  1265370017815924298658515752945221348766637718496402762452256453922161742230⟩ ⟨false, 0⟩ ⟨false,
  2028025891371190657876050855255050844556077420006756534399212896237818226910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_356_800 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 356) oGrid.kl oGrid.kr 400 800 ⟨false,
  2028025891371190657876050855255050844556077420006756534399212896237818226910⟩ ⟨false, 0⟩ ⟨false,
  2266955011120054252387854589440155292249192736699339377765464622076160973044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_356_1200 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 356) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2266955011120054252387854589440155292249192736699339377765464622076160973044⟩ ⟨false, 0⟩ ⟨false,
  2238802350538244113747964341808810304865853685363605253714951886319759705500⟩ ⟨false,
  38868552979132290577660692659780762880168240666124413104366308751874871814⟩ = true := by
  decide +kernel

theorem b_356_1600 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 356) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2238802350538244113747964341808810304865853685363605253714951886319759705500⟩ ⟨false,
  38868552979132290577660692659780762880168240666124413104366308751874871814⟩ ⟨false,
  2088712757577801397952982017238001580128689774669407638616974975819984437742⟩ ⟨false,
  188958145939575006372643017230589487617332151360322028202343219251650139572⟩ = true := by
  decide +kernel

theorem b_356_2000 : bothSeg evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 356) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2088712757577801397952982017238001580128689774669407638616974975819984437742⟩ ⟨false,
  188958145939575006372643017230589487617332151360322028202343219251650139572⟩ ⟨false,
  2087917517852535866460835995101393665099226746377213999903052223282589414320⟩ ⟨false,
  196937992280942474325830758996411493876759375466314076750024143702852122312⟩ = true := by
  decide +kernel

theorem b_356_2400 : bothLoop evalE (oGrid.idx 356) (oGrid.dm 356) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 356) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2087917517852535866460835995101393665099226746377213999903052223282589414320⟩ ⟨false,
  196937992280942474325830758996411493876759375466314076750024143702852122312⟩ = true := by
  decide +kernel

theorem o_row_356 : oGrid.row evalE 356 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_356_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_356_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_356_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_356_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_356_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_356_2000).1
    (bothLoop_sound b_356_2400).1))))))

theorem n_row_356 : nGrid.row evalE 356 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_356_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_356_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_356_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_356_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_356_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_356_2000).2 (bothLoop_sound b_356_2400).2))))))

theorem b_357_0 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 357) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1259436709635726990810346735093039799664612989872538181876549762005625194186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_357_400 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 357) oGrid.kl oGrid.kr 400 400 ⟨false,
  1259436709635726990810346735093039799664612989872538181876549762005625194186⟩ ⟨false, 0⟩ ⟨false,
  2018289465818125053843714009652735392641412680410292930035209809030628253902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_357_800 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 357) oGrid.kl oGrid.kr 400 800 ⟨false,
  2018289465818125053843714009652735392641412680410292930035209809030628253902⟩ ⟨false, 0⟩ ⟨false,
  2255644266828392249326102682108788267658063199499508307814211019293113927788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_357_1200 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 357) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2255644266828392249326102682108788267658063199499508307814211019293113927788⟩ ⟨false, 0⟩ ⟨false,
  2226958640322018874058413297286148528579149174238796086038754235135001563218⟩ ⟨false,
  39194751001480663295299528649380093076995769817431732183804873407737847732⟩ = true := by
  decide +kernel

theorem b_357_1600 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 357) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2226958640322018874058413297286148528579149174238796086038754235135001563218⟩ ⟨false,
  39194751001480663295299528649380093076995769817431732183804873407737847732⟩ ⟨false,
  2077261867382280548569034657768502625320321164141211246712420642179833843640⟩ ⟨false,
  188891523941218988784678168167025996335823779915016571510138466362905567310⟩ = true := by
  decide +kernel

theorem b_357_2000 : bothSeg evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 357) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2077261867382280548569034657768502625320321164141211246712420642179833843640⟩ ⟨false,
  188891523941218988784678168167025996335823779915016571510138466362905567310⟩ ⟨false,
  2076542154059530798253704162499030693669864024953269973560128733722325889760⟩ ⟨false,
  196810474845093352804257771089121241589569950351969730035736411208765476286⟩ = true := by
  decide +kernel

theorem b_357_2400 : bothLoop evalE (oGrid.idx 357) (oGrid.dm 357) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 357) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2076542154059530798253704162499030693669864024953269973560128733722325889760⟩ ⟨false,
  196810474845093352804257771089121241589569950351969730035736411208765476286⟩ = true := by
  decide +kernel

theorem o_row_357 : oGrid.row evalE 357 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_357_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_357_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_357_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_357_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_357_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_357_2000).1
    (bothLoop_sound b_357_2400).1))))))

theorem n_row_357 : nGrid.row evalE 357 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_357_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_357_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_357_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_357_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_357_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_357_2000).2 (bothLoop_sound b_357_2400).2))))))

theorem b_358_0 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 358) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1253523470412288459918478494274051170362628610068769936035796066342396956858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_358_400 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 358) oGrid.kl oGrid.kr 400 400 ⟨false,
  1253523470412288459918478494274051170362628610068769936035796066342396956858⟩ ⟨false, 0⟩ ⟨false,
  2008585536588696304597439421040963830180533927346887998084090368571385758472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_358_800 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 358) oGrid.kl oGrid.kr 400 800 ⟨false,
  2008585536588696304597439421040963830180533927346887998084090368571385758472⟩ ⟨false, 0⟩ ⟨false,
  2244371289957285940118799469759472393431515122368558571101724439646306345798⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_358_1200 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 358) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2244371289957285940118799469759472393431515122368558571101724439646306345798⟩ ⟨false, 0⟩ ⟨false,
  2215147908766353777436691834123836169222928106793300149771982132607725043292⟩ ⟨false,
  39527851972615506747772716747110927552732869031394610713477627342594986262⟩ = true := by
  decide +kernel

theorem b_358_1600 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 358) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2215147908766353777436691834123836169222928106793300149771982132607725043292⟩ ⟨false,
  39527851972615506747772716747110927552732869031394610713477627342594986262⟩ ⟨false,
  2065851593735824760010578223838648088161030889436315726595422414215455077426⟩ ⟨false,
  188824167003144524173886327032299008614630086388379033890037345734864952128⟩ = true := by
  decide +kernel

theorem b_358_2000 : bothSeg evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 358) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2065851593735824760010578223838648088161030889436315726595422414215455077426⟩ ⟨false,
  188824167003144524173886327032299008614630086388379033890037345734864952128⟩ ⟨false,
  2065205126156430654877049875783665282297853701162463960857003971272679843936⟩ ⟨false,
  196684989065981947286590311197731035762911847568361171694639956493618940588⟩ = true := by
  decide +kernel

theorem b_358_2400 : bothLoop evalE (oGrid.idx 358) (oGrid.dm 358) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 358) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2065205126156430654877049875783665282297853701162463960857003971272679843936⟩ ⟨false,
  196684989065981947286590311197731035762911847568361171694639956493618940588⟩ = true := by
  decide +kernel

theorem o_row_358 : oGrid.row evalE 358 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_358_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_358_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_358_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_358_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_358_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_358_2000).1
    (bothLoop_sound b_358_2400).1))))))

theorem n_row_358 : nGrid.row evalE 358 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_358_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_358_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_358_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_358_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_358_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_358_2000).2 (bothLoop_sound b_358_2400).2))))))

theorem b_359_0 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 359) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1247630246435735772421041379388412779660364608210756988894004346824844903084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_359_400 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 359) oGrid.kl oGrid.kr 400 400 ⟨false,
  1247630246435735772421041379388412779660364608210756988894004346824844903084⟩ ⟨false, 0⟩ ⟨false,
  1998914028499679071991174595472828079662758982730287271101220604121402762240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_359_800 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 359) oGrid.kl oGrid.kr 400 800 ⟨false,
  1998914028499679071991174595472828079662758982730287271101220604121402762240⟩ ⟨false, 0⟩ ⟨false,
  2233136045602383674618912099153144128462151838253973953433803036604223903170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_359_1200 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 359) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2233136045602383674618912099153144128462151838253973953433803036604223903170⟩ ⟨false, 0⟩ ⟨false,
  2203370135984880258317584557449886869553467785928808853579185946048683556918⟩ ⟨false,
  39867729015108126726045133517746315994276949326522574715794027583022367984⟩ = true := by
  decide +kernel

theorem b_359_1600 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 359) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2203370135984880258317584557449886869553467785928808853579185946048683556918⟩ ⟨false,
  39867729015108126726045133517746315994276949326522574715794027583022367984⟩ ⟨false,
  2054481831115422605579820047821910421312455977781698303927922641032211278646⟩ ⟨false,
  188756033884565779463809643145722764235288757473633124367057332599494646256⟩ = true := by
  decide +kernel

theorem b_359_2000 : bothSeg evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 359) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2054481831115422605579820047821910421312455977781698303927922641032211278646⟩ ⟨false,
  188756033884565779463809643145722764235288757473633124367057332599494646256⟩ ⟨false,
  2053906353722801725517841265193834119971576968782458475272723065019263018398⟩ ⟨false,
  196561105508354261392967463471975614451796734870788871274706525462268645558⟩ = true := by
  decide +kernel

theorem b_359_2400 : bothLoop evalE (oGrid.idx 359) (oGrid.dm 359) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 359) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2053906353722801725517841265193834119971576968782458475272723065019263018398⟩ ⟨false,
  196561105508354261392967463471975614451796734870788871274706525462268645558⟩ = true := by
  decide +kernel

theorem o_row_359 : oGrid.row evalE 359 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_359_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_359_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_359_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_359_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_359_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_359_2000).1
    (bothLoop_sound b_359_2400).1))))))

theorem n_row_359 : nGrid.row evalE 359 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_359_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_359_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_359_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_359_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_359_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_359_2000).2 (bothLoop_sound b_359_2400).2))))))

end SandierSerfaty.CertData.Box
