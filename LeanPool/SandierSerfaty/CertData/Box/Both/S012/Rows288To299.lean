/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 288–299

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_288_0 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 288) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1718916008532099401633908428279595286167470891886245575608743539870021209406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_288_400 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 288) oGrid.kl oGrid.kr 400 400 ⟨false,
  1718916008532099401633908428279595286167470891886245575608743539870021209406⟩ ⟨false, 0⟩ ⟨false,
  2770798467318230536845130519316950299747966477977360735026369401312343193734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_288_800 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 288) oGrid.kl oGrid.kr 400 800 ⟨false,
  2770798467318230536845130519316950299747966477977360735026369401312343193734⟩ ⟨false, 0⟩ ⟨false,
  3129647346499489389193704870843144818483584123047283168106522223096299225850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_288_1200 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 288) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3129647346499489389193704870843144818483584123047283168106522223096299225850⟩ ⟨false, 0⟩ ⟨false,
  3126689990294532569710264911613550598257843720218700949641027569418431596860⟩ ⟨false,
  33069462716349245092994858975062869763427383103155004888016968677007745000⟩ = true := by
  decide +kernel

theorem b_288_1600 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 288) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3126689990294532569710264911613550598257843720218700949641027569418431596860⟩ ⟨false,
  33069462716349245092994858975062869763427383103155004888016968677007745000⟩ ⟨false,
  2967704592945874637400149895601771931737405460365733192726032053573362969718⟩ ⟨false,
  192164239502045562016376580044889753114734646151991558937400114180981384182⟩ = true := by
  decide +kernel

theorem b_288_2000 : bothSeg evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 288) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2967704592945874637400149895601771931737405460365733192726032053573362969718⟩ ⟨false,
  192164239502045562016376580044889753114734646151991558937400114180981384182⟩ ⟨false,
  2956188527497748793783799801949033148476010114089858752806315352183963670942⟩ ⟨false,
  208238031303797029891785814516061722539262577100453657293378923322755863440⟩ = true := by
  decide +kernel

theorem b_288_2400 : bothLoop evalE (oGrid.idx 288) (oGrid.dm 288) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 288) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2956188527497748793783799801949033148476010114089858752806315352183963670942⟩ ⟨false,
  208238031303797029891785814516061722539262577100453657293378923322755863440⟩ = true := by
  decide +kernel

theorem o_row_288 : oGrid.row evalE 288 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_288_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_288_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_288_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_288_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_288_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_288_2000).1
    (bothLoop_sound b_288_2400).1))))))

theorem n_row_288 : nGrid.row evalE 288 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_288_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_288_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_288_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_288_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_288_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_288_2000).2 (bothLoop_sound b_288_2400).2))))))

theorem b_289_0 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 289) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1711487515554748133359448016027728282026189203928356452822477474439041237522⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_289_400 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 289) oGrid.kl oGrid.kr 400 400 ⟨false,
  1711487515554748133359448016027728282026189203928356452822477474439041237522⟩ ⟨false, 0⟩ ⟨false,
  2758658888554204283384236854876161414732299694490106544581054208158414584610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_289_800 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 289) oGrid.kl oGrid.kr 400 800 ⟨false,
  2758658888554204283384236854876161414732299694490106544581054208158414584610⟩ ⟨false, 0⟩ ⟨false,
  3115555208367317445618725882624199552648823353985262817179244377676561647314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_289_1200 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 289) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3115555208367317445618725882624199552648823353985262817179244377676561647314⟩ ⟨false, 0⟩ ⟨false,
  3112310597288762525904800791523351879150003489446650952121725477242499303504⟩ ⟨false,
  33008961244024391230004454717531676363963047377175282737993096880875622960⟩ = true := by
  decide +kernel

theorem b_289_1600 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 289) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3112310597288762525904800791523351879150003489446650952121725477242499303504⟩ ⟨false,
  33008961244024391230004454717531676363963047377175282737993096880875622960⟩ ⟨false,
  2953272065519676174376332163184808677271378056277622253169508042651566068194⟩ ⟨false,
  192138163373243352808550243995288003597204626870262943247639652127079912866⟩ = true := by
  decide +kernel

theorem b_289_2000 : bothSeg evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 289) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2953272065519676174376332163184808677271378056277622253169508042651566068194⟩ ⟨false,
  192138163373243352808550243995288003597204626870262943247639652127079912866⟩ ⟨false,
  2941980666451990859614081214987113642694468027534429676737037014675905831456⟩ ⟨false,
  208058498241037805429657852090922763238724767288131654849344493899684919798⟩ = true := by
  decide +kernel

theorem b_289_2400 : bothLoop evalE (oGrid.idx 289) (oGrid.dm 289) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 289) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2941980666451990859614081214987113642694468027534429676737037014675905831456⟩ ⟨false,
  208058498241037805429657852090922763238724767288131654849344493899684919798⟩ = true := by
  decide +kernel

theorem o_row_289 : oGrid.row evalE 289 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_289_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_289_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_289_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_289_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_289_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_289_2000).1
    (bothLoop_sound b_289_2400).1))))))

theorem n_row_289 : nGrid.row evalE 289 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_289_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_289_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_289_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_289_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_289_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_289_2000).2 (bothLoop_sound b_289_2400).2))))))

theorem b_290_0 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 290) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1704082987763921930194944451493919744377431159622819901697500397968936590302⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_290_400 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 290) oGrid.kl oGrid.kr 400 400 ⟨false,
  1704082987763921930194944451493919744377431159622819901697500397968936590302⟩ ⟨false, 0⟩ ⟨false,
  2746557567820390207306741650896929561706399298686072626355765617845701980180⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_290_800 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 290) oGrid.kl oGrid.kr 400 800 ⟨false,
  2746557567820390207306741650896929561706399298686072626355765617845701980180⟩ ⟨false, 0⟩ ⟨false,
  3101507085905521108974562951350644937145026793449323239639296879010806475742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_290_1200 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 290) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3101507085905521108974562951350644937145026793449323239639296879010806475742⟩ ⟨false, 0⟩ ⟨false,
  3097976155314245898220184121896926406802251028004375713122248682174481347720⟩ ⟨false,
  32948695653110139244898212393140360508164000346400589533702087457739349990⟩ = true := by
  decide +kernel

theorem b_290_1600 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 290) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3097976155314245898220184121896926406802251028004375713122248682174481347720⟩ ⟨false,
  32948695653110139244898212393140360508164000346400589533702087457739349990⟩ ⟨false,
  2938886384375774790466652103869850554302066042974040286500455334456784817074⟩ ⟨false,
  192111593138470087013056120263787048044633990221299160975291874523502903022⟩ = true := by
  decide +kernel

theorem b_290_2000 : bothSeg evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 290) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2938886384375774790466652103869850554302066042974040286500455334456784817074⟩ ⟨false,
  192111593138470087013056120263787048044633990221299160975291874523502903022⟩ ⟨false,
  2927818349632998058029468275001243222564369359490436282288139304274905379286⟩ ⟨false,
  207879782276856044390353080605693655741186714167235168838922282888031510134⟩ = true := by
  decide +kernel

theorem b_290_2400 : bothLoop evalE (oGrid.idx 290) (oGrid.dm 290) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 290) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2927818349632998058029468275001243222564369359490436282288139304274905379286⟩ ⟨false,
  207879782276856044390353080605693655741186714167235168838922282888031510134⟩ = true := by
  decide +kernel

theorem o_row_290 : oGrid.row evalE 290 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_290_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_290_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_290_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_290_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_290_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_290_2000).1
    (bothLoop_sound b_290_2400).1))))))

theorem n_row_290 : nGrid.row evalE 290 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_290_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_290_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_290_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_290_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_290_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_290_2000).2 (bothLoop_sound b_290_2400).2))))))

theorem b_291_0 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 291) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1696702377075331450955708996363629509095884808430305197297139592166448283138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_291_400 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 291) oGrid.kl oGrid.kr 400 400 ⟨false,
  1696702377075331450955708996363629509095884808430305197297139592166448283138⟩ ⟨false, 0⟩ ⟨false,
  2734494396254137722560189221407932820259869873126953881127587710155624880094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_291_800 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 291) oGrid.kl oGrid.kr 400 800 ⟨false,
  2734494396254137722560189221407932820259869873126953881127587710155624880094⟩ ⟨false, 0⟩ ⟨false,
  3087502921094244744759053568273314474159904723124459420128274614694671322224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_291_1200 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 291) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3087502921094244744759053568273314474159904723124459420128274614694671322224⟩ ⟨false, 0⟩ ⟨false,
  3083687089064410230100993726770399138874628850559253242753686129551926928594⟩ ⟨false,
  32888075687553320388015310877137928225152558080036393293862817405299258432⟩ = true := by
  decide +kernel

theorem b_291_1600 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 291) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3083687089064410230100993726770399138874628850559253242753686129551926928594⟩ ⟨false,
  32888075687553320388015310877137928225152558080036393293862817405299258432⟩ ⟨false,
  2924548173999076529451402379420396168590451255700555680168344717242175528252⟩ ⟨false,
  192083951231249099947046008769185913831390216446277594502213385255466329412⟩ = true := by
  decide +kernel

theorem b_291_2000 : bothSeg evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 291) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2924548173999076529451402379420396168590451255700555680168344717242175528252⟩ ⟨false,
  192083951231249099947046008769185913831390216446277594502213385255466329412⟩ ⟨false,
  2913702161172357391281216013345188165463694500381297719232480617701799302990⟩ ⟨false,
  207700655098261337222203432404814625975874122171783977340459676189955046346⟩ = true := by
  decide +kernel

theorem b_291_2400 : bothLoop evalE (oGrid.idx 291) (oGrid.dm 291) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 291) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2913702161172357391281216013345188165463694500381297719232480617701799302990⟩ ⟨false,
  207700655098261337222203432404814625975874122171783977340459676189955046346⟩ = true := by
  decide +kernel

theorem o_row_291 : oGrid.row evalE 291 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_291_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_291_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_291_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_291_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_291_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_291_2000).1
    (bothLoop_sound b_291_2400).1))))))

theorem n_row_291 : nGrid.row evalE 291 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_291_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_291_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_291_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_291_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_291_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_291_2000).2 (bothLoop_sound b_291_2400).2))))))

theorem b_292_0 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 292) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1689345584455222603372657410597717493960793487605958190937479481056905150746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_292_400 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 292) oGrid.kl oGrid.kr 400 400 ⟨false,
  1689345584455222603372657410597717493960793487605958190937479481056905150746⟩ ⟨false, 0⟩ ⟨false,
  2722469248365741996279249205542219447700520269966326837345619542174693105822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_292_800 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 292) oGrid.kl oGrid.kr 400 800 ⟨false,
  2722469248365741996279249205542219447700520269966326837345619542174693105822⟩ ⟨false, 0⟩ ⟨false,
  3073542576345830347843810339050382454128430827348061424134016679320727833358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_292_1200 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 292) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3073542576345830347843810339050382454128430827348061424134016679320727833358⟩ ⟨false, 0⟩ ⟨false,
  3069442884840323273613204300439367951256572661066957497912729439415396966302⟩ ⟨false,
  32827236809299892770664688136189180358648201122659798604823626200284334932⟩ = true := by
  decide +kernel

theorem b_292_1600 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 292) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3069442884840323273613204300439367951256572661066957497912729439415396966302⟩ ⟨false,
  32827236809299892770664688136189180358648201122659798604823626200284334932⟩ ⟨false,
  2910257076249880455636733634780784457084974861895579938315937329224517735362⟩ ⟨false,
  192055429184592158797725618121363233297457999888302381772840840313280305756⟩ = true := by
  decide +kernel

theorem b_292_2000 : bothSeg evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 292) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2910257076249880455636733634780784457084974861895579938315937329224517735362⟩ ⟨false,
  192055429184592158797725618121363233297457999888302381772840840313280305756⟩ ⟨false,
  2899631734383140193801819066524175865273809277374572452476802523423400747118⟩ ⟨false,
  207521292395423481905195506095301928615353519217646941436909747471236086736⟩ = true := by
  decide +kernel

theorem b_292_2400 : bothLoop evalE (oGrid.idx 292) (oGrid.dm 292) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 292) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2899631734383140193801819066524175865273809277374572452476802523423400747118⟩ ⟨false,
  207521292395423481905195506095301928615353519217646941436909747471236086736⟩ = true := by
  decide +kernel

theorem o_row_292 : oGrid.row evalE 292 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_292_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_292_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_292_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_292_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_292_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_292_2000).1
    (bothLoop_sound b_292_2400).1))))))

theorem n_row_292 : nGrid.row evalE 292 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_292_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_292_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_292_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_292_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_292_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_292_2000).2 (bothLoop_sound b_292_2400).2))))))

theorem b_293_0 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 293) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1682012571347521816852491091834244868235790221821190426303906787318358964792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_293_400 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 293) oGrid.kl oGrid.kr 400 400 ⟨false,
  1682012571347521816852491091834244868235790221821190426303906787318358964792⟩ ⟨false, 0⟩ ⟨false,
  2710482071338746342006551685207729116078858732688873377132331539151147923932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_293_800 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 293) oGrid.kl oGrid.kr 400 800 ⟨false,
  2710482071338746342006551685207729116078858732688873377132331539151147923932⟩ ⟨false, 0⟩ ⟨false,
  3059625927229224125121136688536294579643842138386831358539416651964435825658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_293_1200 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 293) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3059625927229224125121136688536294579643842138386831358539416651964435825658⟩ ⟨false, 0⟩ ⟨false,
  3055242870192510016280940970095441482691030452735729088756633613783684296988⟩ ⟨false,
  32766448901713854839084491310896028791754939069206742328840728454281116758⟩ = true := by
  decide +kernel

theorem b_293_1600 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 293) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3055242870192510016280940970095441482691030452735729088756633613783684296988⟩ ⟨false,
  32766448901713854839084491310896028791754939069206742328840728454281116758⟩ ⟨false,
  2896012738484409020140620496015335118583877305640339594329845839943647059090⟩ ⟨false,
  192026187677606011993179075591356024377170355548131096906564423005031620876⟩ = true := by
  decide +kernel

theorem b_293_2000 : bothSeg evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 293) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2896012738484409020140620496015335118583877305640339594329845839943647059090⟩ ⟨false,
  192026187677606011993179075591356024377170355548131096906564423005031620876⟩ ⟨false,
  2885606648122101722227881873436681848183734713095025855751526118913591036164⟩ ⟨false,
  207342609145542725212614423898136533987184213336272901971635207501959279388⟩ = true := by
  decide +kernel

theorem b_293_2400 : bothLoop evalE (oGrid.idx 293) (oGrid.dm 293) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 293) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2885606648122101722227881873436681848183734713095025855751526118913591036164⟩ ⟨false,
  207342609145542725212614423898136533987184213336272901971635207501959279388⟩ = true := by
  decide +kernel

theorem o_row_293 : oGrid.row evalE 293 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_293_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_293_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_293_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_293_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_293_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_293_2000).1
    (bothLoop_sound b_293_2400).1))))))

theorem n_row_293 : nGrid.row evalE 293 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_293_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_293_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_293_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_293_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_293_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_293_2000).2 (bothLoop_sound b_293_2400).2))))))

theorem b_294_0 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 294) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1674703287778557156981841823731978838134321031966667633928277963204196665118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_294_400 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 294) oGrid.kl oGrid.kr 400 400 ⟨false,
  1674703287778557156981841823731978838134321031966667633928277963204196665118⟩ ⟨false, 0⟩ ⟨false,
  2698532784606186740339694493861563395053426007150658690857290551969667924650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_294_800 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 294) oGrid.kl oGrid.kr 400 800 ⟨false,
  2698532784606186740339694493861563395053426007150658690857290551969667924650⟩ ⟨false, 0⟩ ⟨false,
  3045752964429899901252018791942343276680960247574868934887091009245213272268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_294_1200 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 294) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3045752964429899901252018791942343276680960247574868934887091009245213272268⟩ ⟨false, 0⟩ ⟨false,
  3041086910317281007049706386738678019865618481174083592289494847525358729372⟩ ⟨false,
  32705919664387188404276356695934494509129180429768869912146663763114161606⟩ = true := by
  decide +kernel

theorem b_294_1600 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 294) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3041086910317281007049706386738678019865618481174083592289494847525358729372⟩ ⟨false,
  32705919664387188404276356695934494509129180429768869912146663763114161606⟩ ⟨false,
  2881815101340353919183581671532800342110807823681435578850102570426257943742⟩ ⟨false,
  191996568364235564707581384819120907615392580623373805978989009416113273116⟩ = true := by
  decide +kernel

theorem b_294_2000 : bothSeg evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 294) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2881815101340353919183581671532800342110807823681435578850102570426257943742⟩ ⟨false,
  191996568364235564707581384819120907615392580623373805978989009416113273116⟩ ⟨false,
  2871626820705324259124727529601619772085093178427209153133352714350319724044⟩ ⟨false,
  207164314760226162746073028913785117529942493188099768357255458216804893468⟩ = true := by
  decide +kernel

theorem b_294_2400 : bothLoop evalE (oGrid.idx 294) (oGrid.dm 294) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 294) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2871626820705324259124727529601619772085093178427209153133352714350319724044⟩ ⟨false,
  207164314760226162746073028913785117529942493188099768357255458216804893468⟩ = true := by
  decide +kernel

theorem o_row_294 : oGrid.row evalE 294 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_294_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_294_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_294_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_294_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_294_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_294_2000).1
    (bothLoop_sound b_294_2400).1))))))

theorem n_row_294 : nGrid.row evalE 294 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_294_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_294_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_294_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_294_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_294_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_294_2000).2 (bothLoop_sound b_294_2400).2))))))

theorem b_295_0 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 295) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1667417653640197222125056822553603540460226849005831144624223646129268595984⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_295_400 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 295) oGrid.kl oGrid.kr 400 400 ⟨false,
  1667417653640197222125056822553603540460226849005831144624223646129268595984⟩ ⟨false, 0⟩ ⟨false,
  2686621285244924646534694640728410748561231199416165022175781632659270869950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_295_800 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 295) oGrid.kl oGrid.kr 400 800 ⟨false,
  2686621285244924646534694640728410748561231199416165022175781632659270869950⟩ ⟨false, 0⟩ ⟨false,
  3031923557284684958350813533625278003107891378362121549832435388498605194504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_295_1200 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 295) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3031923557284684958350813533625278003107891378362121549832435388498605194504⟩ ⟨false, 0⟩ ⟨false,
  3026974639951353218959193417955105453228850872107550161323475507397945076682⟩ ⟨false,
  32645449876612228567121168787170647457940797716267661038515192259383386848⟩ = true := by
  decide +kernel

theorem b_295_1600 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 295) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3026974639951353218959193417955105453228850872107550161323475507397945076682⟩ ⟨false,
  32645449876612228567121168787170647457940797716267661038515192259383386848⟩ ⟨false,
  2867664041001107148746721942578945706144323985253728078648246409580133111270⟩ ⟨false,
  191966338591679577071772039320833282021659306819778940485452172969857463790⟩ = true := by
  decide +kernel

theorem b_295_2000 : bothSeg evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 295) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2867664041001107148746721942578945706144323985253728078648246409580133111270⟩ ⟨false,
  191966338591679577071772039320833282021659306819778940485452172969857463790⟩ ⟨false,
  2857692066770899305250506199365048669208263816125437720968959134486615517732⟩ ⟨false,
  206986193795275559933811505496605453786420286083091667467495590831530531274⟩ = true := by
  decide +kernel

theorem b_295_2400 : bothLoop evalE (oGrid.idx 295) (oGrid.dm 295) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 295) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2857692066770899305250506199365048669208263816125437720968959134486615517732⟩ ⟨false,
  206986193795275559933811505496605453786420286083091667467495590831530531274⟩ = true := by
  decide +kernel

theorem o_row_295 : oGrid.row evalE 295 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_295_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_295_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_295_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_295_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_295_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_295_2000).1
    (bothLoop_sound b_295_2400).1))))))

theorem n_row_295 : nGrid.row evalE 295 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_295_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_295_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_295_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_295_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_295_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_295_2000).2 (bothLoop_sound b_295_2400).2))))))

theorem b_296_0 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 296) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1660155607029930543719240250597986954701509654963599498831840813667084194868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_296_400 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 296) oGrid.kl oGrid.kr 400 400 ⟨false,
  1660155607029930543719240250597986954701509654963599498831840813667084194868⟩ ⟨false, 0⟩ ⟨false,
  2674747476908203510359361267088375524393284513294505397300498472174803961764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_296_800 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 296) oGrid.kl oGrid.kr 400 800 ⟨false,
  2674747476908203510359361267088375524393284513294505397300498472174803961764⟩ ⟨false, 0⟩ ⟨false,
  3018137564352406125468781580020489326646223937582407223570263238368462222178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_296_1200 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 296) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3018137564352406125468781580020489326646223937582407223570263238368462222178⟩ ⟨false, 0⟩ ⟨false,
  3012905694983123522027458835715989848805728098446521403045762132642990217598⟩ ⟨false,
  32585046714745218801318422268793224918082918170328643551958761612384634076⟩ = true := by
  decide +kernel

theorem b_296_1600 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 296) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3012905694983123522027458835715989848805728098446521403045762132642990217598⟩ ⟨false,
  32585046714745218801318422268793224918082918170328643551958761612384634076⟩ ⟨false,
  2853559460726317830854880669101207391647908970687310933627674746221924425028⟩ ⟨false,
  191935444624578502261684141344389178849636033688756971621030629683235491006⟩ = true := by
  decide +kernel

theorem b_296_2000 : bothSeg evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 296) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2853559460726317830854880669101207391647908970687310933627674746221924425028⟩ ⟨false,
  191935444624578502261684141344389178849636033688756971621030629683235491006⟩ ⟨false,
  2843802255399948514533033822612669087546507901986636535649329276539768379044⟩ ⟨false,
  206808288425736288168158541079435149790631227961513285154594961036255245912⟩ = true := by
  decide +kernel

theorem b_296_2400 : bothLoop evalE (oGrid.idx 296) (oGrid.dm 296) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 296) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2843802255399948514533033822612669087546507901986636535649329276539768379044⟩ ⟨false,
  206808288425736288168158541079435149790631227961513285154594961036255245912⟩ = true := by
  decide +kernel

theorem o_row_296 : oGrid.row evalE 296 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_296_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_296_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_296_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_296_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_296_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_296_2000).1
    (bothLoop_sound b_296_2400).1))))))

theorem n_row_296 : nGrid.row evalE 296 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_296_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_296_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_296_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_296_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_296_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_296_2000).2 (bothLoop_sound b_296_2400).2))))))

theorem b_297_0 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 297) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1652917098290790647604883374320898806452858043451098189153024353250939201720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_297_400 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 297) oGrid.kl oGrid.kr 400 400 ⟨false,
  1652917098290790647604883374320898806452858043451098189153024353250939201720⟩ ⟨false, 0⟩ ⟨false,
  2662911272249666971235718792764171340977603869977465124467513580703500702438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_297_800 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 297) oGrid.kl oGrid.kr 400 800 ⟨false,
  2662911272249666971235718792764171340977603869977465124467513580703500702438⟩ ⟨false, 0⟩ ⟨false,
  3004394935004998379441692275796065362721881727201834929447671491265246446420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_297_1200 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 297) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3004394935004998379441692275796065362721881727201834929447671491265246446420⟩ ⟨false, 0⟩ ⟨false,
  2998879796576257529359877829910181211419360009954230385185398703339776385654⟩ ⟨false,
  32524668323688557344797764485652056059829512183827488628675959923920263656⟩ = true := by
  decide +kernel

theorem b_297_1600 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 297) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2998879796576257529359877829910181211419360009954230385185398703339776385654⟩ ⟨false,
  32524668323688557344797764485652056059829512183827488628675959923920263656⟩ ⟨false,
  2839501234002738970440284963838792522680934945550154005867375143284746600630⟩ ⟨false,
  191903897017050212148620678411598092742436646527151785369149856962927377172⟩ = true := by
  decide +kernel

theorem b_297_2000 : bothSeg evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 297) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2839501234002738970440284963838792522680934945550154005867375143284746600630⟩ ⟨false,
  191903897017050212148620678411598092742436646527151785369149856962927377172⟩ ⟨false,
  2829957229481835220457045424838149843735034380246816453147683422395756677646⟩ ⟨false,
  206630806216736982530253692545128298451601940078589522498647860221940371048⟩ = true := by
  decide +kernel

theorem b_297_2400 : bothLoop evalE (oGrid.idx 297) (oGrid.dm 297) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 297) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2829957229481835220457045424838149843735034380246816453147683422395756677646⟩ ⟨false,
  206630806216736982530253692545128298451601940078589522498647860221940371048⟩ = true := by
  decide +kernel

theorem o_row_297 : oGrid.row evalE 297 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_297_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_297_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_297_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_297_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_297_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_297_2000).1
    (bothLoop_sound b_297_2400).1))))))

theorem n_row_297 : nGrid.row evalE 297 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_297_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_297_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_297_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_297_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_297_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_297_2000).2 (bothLoop_sound b_297_2400).2))))))

theorem b_298_0 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 298) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1645702066786704921984657859215147899294049865902974075558947937140024027556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_298_400 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 298) oGrid.kl oGrid.kr 400 400 ⟨false,
  1645702066786704921984657859215147899294049865902974075558947937140024027556⟩ ⟨false, 0⟩ ⟨false,
  2651112591736409810429045128787460954480847370358065315301990690585322842246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_298_800 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 298) oGrid.kl oGrid.kr 400 800 ⟨false,
  2651112591736409810429045128787460954480847370358065315301990690585322842246⟩ ⟨false, 0⟩ ⟨false,
  2990695582050621854377594739961794094541805560580853635077628923045727331838⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_298_1200 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 298) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2990695582050621854377594739961794094541805560580853635077628923045727331838⟩ ⟨false, 0⟩ ⟨false,
  2984896493175510564469823266786834602908665297371204930720456438534615085690⟩ ⟨false,
  32464506611867925046615341413115617289247331439588229400328173065145429600⟩ = true := by
  decide +kernel

theorem b_298_1600 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 298) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2984896493175510564469823266786834602908665297371204930720456438534615085690⟩ ⟨false,
  32464506611867925046615341413115617289247331439588229400328173065145429600⟩ ⟨false,
  2825489096416047452796498472103905069769913945260088426744999386771639941138⟩ ⟨false,
  191871903371331036719940136096045150427998683550704733375785224828120574152⟩ = true := by
  decide +kernel

theorem b_298_2000 : bothSeg evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 298) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2825489096416047452796498472103905069769913945260088426744999386771639941138⟩ ⟨false,
  191871903371331036719940136096045150427998683550704733375785224828120574152⟩ ⟨false,
  2816156668732182993202085004041848460663813751552978384979016515339352748916⟩ ⟨false,
  206453796822497507515678870419149738092933539943329952377012444296977380890⟩ = true := by
  decide +kernel

theorem b_298_2400 : bothLoop evalE (oGrid.idx 298) (oGrid.dm 298) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 298) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2816156668732182993202085004041848460663813751552978384979016515339352748916⟩ ⟨false,
  206453796822497507515678870419149738092933539943329952377012444296977380890⟩ = true := by
  decide +kernel

theorem o_row_298 : oGrid.row evalE 298 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_298_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_298_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_298_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_298_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_298_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_298_2000).1
    (bothLoop_sound b_298_2400).1))))))

theorem n_row_298 : nGrid.row evalE 298 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_298_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_298_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_298_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_298_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_298_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_298_2000).2 (bothLoop_sound b_298_2400).2))))))

theorem b_299_0 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 299) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1638510435698460644672118152244858387141004483890870454378861505193904421636⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_299_400 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 299) oGrid.kl oGrid.kr 400 400 ⟨false,
  1638510435698460644672118152244858387141004483890870454378861505193904421636⟩ ⟨false, 0⟩ ⟨false,
  2639351337361901144532289179747404379479530076879763416922734596450392394776⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_299_800 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 299) oGrid.kl oGrid.kr 400 800 ⟨false,
  2639351337361901144532289179747404379479530076879763416922734596450392394776⟩ ⟨false, 0⟩ ⟨false,
  2977039356314282565770222380064940053139412044568578071337665979647988375536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_299_1200 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 299) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2977039356314282565770222380064940053139412044568578071337665979647988375536⟩ ⟨false, 0⟩ ⟨false,
  2970956079048196195299566115479286843967252904587730439207472236992714588440⟩ ⟨false,
  32406322042928313910281111361855911938571656518701146744894179622779898860⟩ = true := by
  decide +kernel

theorem b_299_1600 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 299) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2970956079048196195299566115479286843967252904587730439207472236992714588440⟩ ⟨false,
  32406322042928313910281111361855911938571656518701146744894179622779898860⟩ ⟨false,
  2811523563894066464242484126238204842657665284355932124126389222321687116000⟩ ⟨false,
  191838837197058044967363100602937913248159276750499461825977194293807371300⟩ = true := by
  decide +kernel

theorem b_299_2000 : bothSeg evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 299) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2811523563894066464242484126238204842657665284355932124126389222321687116000⟩ ⟨false,
  191838837197058044967363100602937913248159276750499461825977194293807371300⟩ ⟨false,
  2802401074086428780260806910777620222529261577662856338040894824268180816798⟩ ⟨false,
  206276547491460003766503968358935595320540093312680816721572791115785651224⟩ = true := by
  decide +kernel

theorem b_299_2400 : bothLoop evalE (oGrid.idx 299) (oGrid.dm 299) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 299) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2802401074086428780260806910777620222529261577662856338040894824268180816798⟩ ⟨false,
  206276547491460003766503968358935595320540093312680816721572791115785651224⟩ = true := by
  decide +kernel

theorem o_row_299 : oGrid.row evalE 299 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_299_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_299_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_299_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_299_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_299_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_299_2000).1
    (bothLoop_sound b_299_2400).1))))))

theorem n_row_299 : nGrid.row evalE 299 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_299_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_299_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_299_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_299_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_299_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_299_2000).2 (bothLoop_sound b_299_2400).2))))))

end SandierSerfaty.CertData.Box
