/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 168–179

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_168_0 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 168) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2804384398625818704660146428716730473509203166129397396448234310435869206952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_168_400 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 168) oGrid.kl oGrid.kr 400 400 ⟨false,
  2804384398625818704660146428716730473509203166129397396448234310435869206952⟩ ⟨false, 0⟩ ⟨false,
  4533763203508221648395823010071835128785451066253407142073854139799474089858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_168_800 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 168) oGrid.kl oGrid.kr 400 800 ⟨false,
  4533763203508221648395823010071835128785451066253407142073854139799474089858⟩ ⟨false, 0⟩ ⟨false,
  5170599592192255822317941212143384116703931260775129726578693398200164113106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_168_1200 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 168) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5170599592192255822317941212143384116703931260775129726578693398200164113106⟩ ⟨false, 0⟩ ⟨false,
  5248827813507730343860967236358835627325572762530259781136878223595465236596⟩ ⟨false,
  13866155330099560088595073674660661204432077521021973975753874156090966378⟩ = true := by
  decide +kernel

theorem b_168_1600 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 168) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5248827813507730343860967236358835627325572762530259781136878223595465236596⟩ ⟨false,
  13866155330099560088595073674660661204432077521021973975753874156090966378⟩ ⟨false,
  5073420381526197275061412277969147919147607677898870621637070483023775546016⟩ ⟨false,
  189579681518554880406544562869119381470554693913080256810238983346443711020⟩ = true := by
  decide +kernel

theorem b_168_2000 : bothSeg evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 168) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5073420381526197275061412277969147919147607677898870621637070483023775546016⟩ ⟨false,
  189579681518554880406544562869119381470554693913080256810238983346443711020⟩ ⟨false,
  5033230685433614785255346689365996832781905585949567504253636723360027659008⟩ ⟨false,
  230579897107035600077708402932594772927716341529220975246770366472268012646⟩ = true := by
  decide +kernel

theorem b_168_2400 : bothLoop evalE (oGrid.idx 168) (oGrid.dm 168) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 168) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5033230685433614785255346689365996832781905585949567504253636723360027659008⟩ ⟨false,
  230579897107035600077708402932594772927716341529220975246770366472268012646⟩ = true := by
  decide +kernel

theorem o_row_168 : oGrid.row evalE 168 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_168_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_168_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_168_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_168_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_168_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_168_2000).1
    (bothLoop_sound b_168_2400).1))))))

theorem n_row_168 : nGrid.row evalE 168 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_168_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_168_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_168_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_168_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_168_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_168_2000).2 (bothLoop_sound b_168_2400).2))))))

theorem b_169_0 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 169) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2793572678690072592447153779987238995311798829291813233999333162026814413718⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_169_400 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 169) oGrid.kl oGrid.kr 400 400 ⟨false,
  2793572678690072592447153779987238995311798829291813233999333162026814413718⟩ ⟨false, 0⟩ ⟨false,
  4516315437264189253677335175000009663381482918678531140622516395609960738082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_169_800 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 169) oGrid.kl oGrid.kr 400 800 ⟨false,
  4516315437264189253677335175000009663381482918678531140622516395609960738082⟩ ⟨false, 0⟩ ⟨false,
  5150466206439120295359658084560814589377865481106266541068791124665582647822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_169_1200 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 169) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5150466206439120295359658084560814589377865481106266541068791124665582647822⟩ ⟨false, 0⟩ ⟨false,
  5227664850374856565302682197625371364769663385195621824154941629489281585402⟩ ⟨false,
  14225102372587453322155069763923503764511485066873385683125503143371076448⟩ = true := by
  decide +kernel

theorem b_169_1600 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 169) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5227664850374856565302682197625371364769663385195621824154941629489281585402⟩ ⟨false,
  14225102372587453322155069763923503764511485066873385683125503143371076448⟩ ⟨false,
  5052541003802762058285472995422971248908328896935587240570910761204378013602⟩ ⟨false,
  189655945458074454478761376621621538746570310124937491564681699653262213556⟩ = true := by
  decide +kernel

theorem b_169_2000 : bothSeg evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 169) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5052541003802762058285472995422971248908328896935587240570910761204378013602⟩ ⟨false,
  189655945458074454478761376621621538746570310124937491564681699653262213556⟩ ⟨false,
  5012596333308690570581844892109407577714971111601163832445968116423038519926⟩ ⟨false,
  230412893960322219814401784727429072195912727838775660679696954387858338234⟩ = true := by
  decide +kernel

theorem b_169_2400 : bothLoop evalE (oGrid.idx 169) (oGrid.dm 169) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 169) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5012596333308690570581844892109407577714971111601163832445968116423038519926⟩ ⟨false,
  230412893960322219814401784727429072195912727838775660679696954387858338234⟩ = true := by
  decide +kernel

theorem o_row_169 : oGrid.row evalE 169 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_169_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_169_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_169_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_169_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_169_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_169_2000).1
    (bothLoop_sound b_169_2400).1))))))

theorem n_row_169 : nGrid.row evalE 169 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_169_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_169_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_169_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_169_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_169_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_169_2000).2 (bothLoop_sound b_169_2400).2))))))

theorem b_170_0 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 170) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2782793804816771060162966330215666925532859198792762753564230778719593542780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_170_400 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 170) oGrid.kl oGrid.kr 400 400 ⟨false,
  2782793804816771060162966330215666925532859198792762753564230778719593542780⟩ ⟨false, 0⟩ ⟨false,
  4498918363312843854535488850249558339936846323277785429384557751678975928318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_170_800 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 170) oGrid.kl oGrid.kr 400 800 ⟨false,
  4498918363312843854535488850249558339936846323277785429384557751678975928318⟩ ⟨false, 0⟩ ⟨false,
  5130389858435613305846857618643902027191215950092296131226866886293663286482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_170_1200 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 170) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5130389858435613305846857618643902027191215950092296131226866886293663286482⟩ ⟨false, 0⟩ ⟨false,
  5206559394514119519763827257879634954608801087519519051619228350318403019200⟩ ⟨false,
  14586125889599355687228529316450349535659026481492012230309551390544346768⟩ = true := by
  decide +kernel

theorem b_170_1600 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 170) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5206559394514119519763827257879634954608801087519519051619228350318403019200⟩ ⟨false,
  14586125889599355687228529316450349535659026481492012230309551390544346768⟩ ⟨false,
  5031722194327662455756724258602821424695073032704827800451819181788079485422⟩ ⟨false,
  189731214317116430359584176103883275623298431953496194984079547568161850268⟩ = true := by
  decide +kernel

theorem b_170_2000 : bothSeg evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 170) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5031722194327662455756724258602821424695073032704827800451819181788079485422⟩ ⟨false,
  189731214317116430359584176103883275623298431953496194984079547568161850268⟩ ⟨false,
  4992021759917419425882219517051392779697697506051379254109677948492018802866⟩ ⟨false,
  230245593907148737923776991661765790303526332480847882881274263139611413436⟩ = true := by
  decide +kernel

theorem b_170_2400 : bothLoop evalE (oGrid.idx 170) (oGrid.dm 170) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 170) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4992021759917419425882219517051392779697697506051379254109677948492018802866⟩ ⟨false,
  230245593907148737923776991661765790303526332480847882881274263139611413436⟩ = true := by
  decide +kernel

theorem o_row_170 : oGrid.row evalE 170 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_170_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_170_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_170_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_170_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_170_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_170_2000).1
    (bothLoop_sound b_170_2400).1))))))

theorem n_row_170 : nGrid.row evalE 170 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_170_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_170_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_170_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_170_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_170_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_170_2000).2 (bothLoop_sound b_170_2400).2))))))

theorem b_171_0 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 171) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2772047709579076705571762704450222805424031764979438071877609621388550564356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_171_400 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 171) oGrid.kl oGrid.kr 400 400 ⟨false,
  2772047709579076705571762704450222805424031764979438071877609621388550564356⟩ ⟨false, 0⟩ ⟨false,
  4481571897536753139635631519706542965429382543929338889704229562972556750908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_171_800 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 171) oGrid.kl oGrid.kr 400 800 ⟨false,
  4481571897536753139635631519706542965429382543929338889704229562972556750908⟩ ⟨false, 0⟩ ⟨false,
  5110370470875598035263187800493268392265844670569341644107952679998497323188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_171_1200 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 171) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5110370470875598035263187800493268392265844670569341644107952679998497323188⟩ ⟨false, 0⟩ ⟨false,
  5185511611646606972436893957094986207435764059345544603338687900926933703356⟩ ⟨false,
  14948994184530612062334919895189046982555898540887330729757822675849796994⟩ = true := by
  decide +kernel

theorem b_171_1600 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 171) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5185511611646606972436893957094986207435764059345544603338687900926933703356⟩ ⟨false,
  14948994184530612062334919895189046982555898540887330729757822675849796994⟩ ⟨false,
  5010964051270886866311699066479208473253157203801219986722524442241875976182⟩ ⟨false,
  189805529264228034952221188545434077688868759630880551244133718377160791614⟩ = true := by
  decide +kernel

theorem b_171_2000 : bothSeg evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 171) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5010964051270886866311699066479208473253157203801219986722524442241875976182⟩ ⟨false,
  189805529264228034952221188545434077688868759630880551244133718377160791614⟩ ⟨false,
  4971507082453349978039166862948137568830131658187358204993683298680270425362⟩ ⟨false,
  230078284006132945355973166082829745303363271704823816788691986303766424946⟩ = true := by
  decide +kernel

theorem b_171_2400 : bothLoop evalE (oGrid.idx 171) (oGrid.dm 171) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 171) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4971507082453349978039166862948137568830131658187358204993683298680270425362⟩ ⟨false,
  230078284006132945355973166082829745303363271704823816788691986303766424946⟩ = true := by
  decide +kernel

theorem o_row_171 : oGrid.row evalE 171 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_171_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_171_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_171_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_171_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_171_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_171_2000).1
    (bothLoop_sound b_171_2400).1))))))

theorem n_row_171 : nGrid.row evalE 171 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_171_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_171_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_171_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_171_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_171_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_171_2000).2 (bothLoop_sound b_171_2400).2))))))

theorem b_172_0 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 172) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2761334258895375359778288359058511657428925451411174065484664728417359612352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_172_400 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 172) oGrid.kl oGrid.kr 400 400 ⟨false,
  2761334258895375359778288359058511657428925451411174065484664728417359612352⟩ ⟨false, 0⟩ ⟨false,
  4464275862334753356479758883856961381007659927309965703118688286095777542480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_172_800 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 172) oGrid.kl oGrid.kr 400 800 ⟨false,
  4464275862334753356479758883856961381007659927309965703118688286095777542480⟩ ⟨false, 0⟩ ⟨false,
  5090407858350762514270958757167352882963194876821862759663170721373351847600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_172_1200 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 172) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5090407858350762514270958757167352882963194876821862759663170721373351847600⟩ ⟨false, 0⟩ ⟨false,
  5164521489731438676949922267241486791218225774436554519559263576356839982156⟩ ⟨false,
  15313541125476831647224481428863638013572552360029122765367689577079175604⟩ = true := by
  decide +kernel

theorem b_172_1600 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 172) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5164521489731438676949922267241486791218225774436554519559263576356839982156⟩ ⟨false,
  15313541125476831647224481428863638013572552360029122765367689577079175604⟩ ⟨false,
  4990266060703099055927821199626223485564350125945095184835906664335009333240⟩ ⟨false,
  189878735839823773140346467667279003038054024806372043785145613053249798684⟩ = true := by
  decide +kernel

theorem b_172_2000 : bothSeg evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 172) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4990266060703099055927821199626223485564350125945095184835906664335009333240⟩ ⟨false,
  189878735839823773140346467667279003038054024806372043785145613053249798684⟩ ⟨false,
  4951051847451117774550853429296052084460190148991956411921471660783657688332⟩ ⟨false,
  229910365958437441358291538610329659295845367932862936096968574923461891416⟩ = true := by
  decide +kernel

theorem b_172_2400 : bothLoop evalE (oGrid.idx 172) (oGrid.dm 172) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 172) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4951051847451117774550853429296052084460190148991956411921471660783657688332⟩ ⟨false,
  229910365958437441358291538610329659295845367932862936096968574923461891416⟩ = true := by
  decide +kernel

theorem o_row_172 : oGrid.row evalE 172 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_172_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_172_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_172_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_172_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_172_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_172_2000).1
    (bothLoop_sound b_172_2400).1))))))

theorem n_row_172 : nGrid.row evalE 172 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_172_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_172_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_172_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_172_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_172_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_172_2000).2 (bothLoop_sound b_172_2400).2))))))

theorem b_173_0 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 173) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2750653374138980427267281493697629268542023827928014182936060859493680467264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_173_400 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 173) oGrid.kl oGrid.kr 400 400 ⟨false,
  2750653374138980427267281493697629268542023827928014182936060859493680467264⟩ ⟨false, 0⟩ ⟨false,
  4447030146424515675425959056322131549766640147035041063454158259997028008008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_173_800 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 173) oGrid.kl oGrid.kr 400 800 ⟨false,
  4447030146424515675425959056322131549766640147035041063454158259997028008008⟩ ⟨false, 0⟩ ⟨false,
  5070501897108460076857588098077286454392704629928474427351135301464019139182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_173_1200 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 173) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5070501897108460076857588098077286454392704629928474427351135301464019139182⟩ ⟨false, 0⟩ ⟨false,
  5143589129125438796814727226337666355754203230799909874931214488871083292606⟩ ⟨false,
  15679524660289717343042145743555450432372478133035214679847255663240457638⟩ = true := by
  decide +kernel

theorem b_173_1600 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 173) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5143589129125438796814727226337666355754203230799909874931214488871083292606⟩ ⟨false,
  15679524660289717343042145743555450432372478133035214679847255663240457638⟩ ⟨false,
  4969628738344662343096795693402602060611532528187279791544510470495225108474⟩ ⟨false,
  189950539391815573092685975792099299560998108873724260182302717507810885760⟩ = true := by
  decide +kernel

theorem b_173_2000 : bothSeg evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 173) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4969628738344662343096795693402602060611532528187279791544510470495225108474⟩ ⟨false,
  189950539391815573092685975792099299560998108873724260182302717507810885760⟩ ⟨false,
  4930656560964679684518825441614831240542561327814707060112997670052496801180⟩ ⟨false,
  229742012743030391130857708815492141546149828173078829531642846003657474308⟩ = true := by
  decide +kernel

theorem b_173_2400 : bothLoop evalE (oGrid.idx 173) (oGrid.dm 173) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 173) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4930656560964679684518825441614831240542561327814707060112997670052496801180⟩ ⟨false,
  229742012743030391130857708815492141546149828173078829531642846003657474308⟩ = true := by
  decide +kernel

theorem o_row_173 : oGrid.row evalE 173 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_173_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_173_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_173_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_173_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_173_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_173_2000).1
    (bothLoop_sound b_173_2400).1))))))

theorem n_row_173 : nGrid.row evalE 173 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_173_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_173_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_173_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_173_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_173_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_173_2000).2 (bothLoop_sound b_173_2400).2))))))

theorem b_174_0 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 174) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2740004993406637229179855667777885574433174633652953213023783035165824283912⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_174_400 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 174) oGrid.kl oGrid.kr 400 400 ⟨false,
  2740004993406637229179855667777885574433174633652953213023783035165824283912⟩ ⟨false, 0⟩ ⟨false,
  4429834632263290595396804249772871930845249328524925161789811060601184164108⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_174_800 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 174) oGrid.kl oGrid.kr 400 800 ⟨false,
  4429834632263290595396804249772871930845249328524925161789811060601184164108⟩ ⟨false, 0⟩ ⟨false,
  5050652472330712094234240453207544956976708921983456128738797882440896939104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_174_1200 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 174) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5050652472330712094234240453207544956976708921983456128738797882440896939104⟩ ⟨false, 0⟩ ⟨false,
  5122714565759927082378885046998772130502779610171518114975156980381608199964⟩ ⟨false,
  16046813317329527891367619568147872990142173360748988689119406705471145726⟩ = true := by
  decide +kernel

theorem b_174_1600 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 174) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5122714565759927082378885046998772130502779610171518114975156980381608199964⟩ ⟨false,
  16046813317329527891367619568147872990142173360748988689119406705471145726⟩ ⟨false,
  4949051319686518054737758403436992935549086915988941935934699048506325382228⟩ ⟨false,
  190021274425067369851197051456033737528630612959494780366212140191761187378⟩ = true := by
  decide +kernel

theorem b_174_2000 : bothSeg evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 174) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4949051319686518054737758403436992935549086915988941935934699048506325382228⟩ ⟨false,
  190021274425067369851197051456033737528630612959494780366212140191761187378⟩ ⟨false,
  4910320499844133698067956481171592050585603031264901159108424573235811926580⟩ ⟨false,
  229573079885432768263019125393831598918883319697632813181774474752866783704⟩ = true := by
  decide +kernel

theorem b_174_2400 : bothLoop evalE (oGrid.idx 174) (oGrid.dm 174) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 174) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4910320499844133698067956481171592050585603031264901159108424573235811926580⟩ ⟨false,
  229573079885432768263019125393831598918883319697632813181774474752866783704⟩ = true := by
  decide +kernel

theorem o_row_174 : oGrid.row evalE 174 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_174_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_174_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_174_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_174_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_174_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_174_2000).1
    (bothLoop_sound b_174_2400).1))))))

theorem n_row_174 : nGrid.row evalE 174 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_174_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_174_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_174_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_174_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_174_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_174_2000).2 (bothLoop_sound b_174_2400).2))))))

theorem b_175_0 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 175) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2729389000426622470419345079842764061673523008285303746193035215737425528318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_175_400 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 175) oGrid.kl oGrid.kr 400 400 ⟨false,
  2729389000426622470419345079842764061673523008285303746193035215737425528318⟩ ⟨false, 0⟩ ⟨false,
  4412689199912927838765902945847271036886144569789869185993060609630082536978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_175_800 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 175) oGrid.kl oGrid.kr 400 800 ⟨false,
  4412689199912927838765902945847271036886144569789869185993060609630082536978⟩ ⟨false, 0⟩ ⟨false,
  5030859467774446173271206422296393366664663990004478997138093681752917136108⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_175_1200 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 175) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5030859467774446173271206422296393366664663990004478997138093681752917136108⟩ ⟨false, 0⟩ ⟨false,
  5101897872352220366926487116477513962023207404565794679671859389826134218690⟩ ⟨false,
  16415204000594013373939682929872539770312003187182455176979503309146281884⟩ = true := by
  decide +kernel

theorem b_175_1600 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 175) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5101897872352220366926487116477513962023207404565794679671859389826134218690⟩ ⟨false,
  16415204000594013373939682929872539770312003187182455176979503309146281884⟩ ⟨false,
  4928533828055042246779571932194367581625687410516309290486018039176283771580⟩ ⟨false,
  190091420718622954840538212888656149603368324799169566364811675033468779668⟩ = true := by
  decide +kernel

theorem b_175_2000 : bothSeg evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 175) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4928533828055042246779571932194367581625687410516309290486018039176283771580⟩ ⟨false,
  190091420718622954840538212888656149603368324799169566364811675033468779668⟩ ⟨false,
  4890043725392030408800420259847948836541886329924771616276670193253061717676⟩ ⟨false,
  229404276743113628109952972127093983135771503534679454168303876860995324212⟩ = true := by
  decide +kernel

theorem b_175_2400 : bothLoop evalE (oGrid.idx 175) (oGrid.dm 175) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 175) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4890043725392030408800420259847948836541886329924771616276670193253061717676⟩ ⟨false,
  229404276743113628109952972127093983135771503534679454168303876860995324212⟩ = true := by
  decide +kernel

theorem o_row_175 : oGrid.row evalE 175 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_175_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_175_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_175_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_175_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_175_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_175_2000).1
    (bothLoop_sound b_175_2400).1))))))

theorem n_row_175 : nGrid.row evalE 175 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_175_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_175_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_175_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_175_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_175_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_175_2000).2 (bothLoop_sound b_175_2400).2))))))

theorem b_176_0 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 176) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2718805344175927131474145025165134997567482555982967276399766543720765231590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_176_400 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 176) oGrid.kl oGrid.kr 400 400 ⟨false,
  2718805344175927131474145025165134997567482555982967276399766543720765231590⟩ ⟨false, 0⟩ ⟨false,
  4395593773183613004065705399515745000683407503816990506750828699170368950696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_176_800 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 176) oGrid.kl oGrid.kr 400 800 ⟨false,
  4395593773183613004065705399515745000683407503816990506750828699170368950696⟩ ⟨false, 0⟩ ⟨false,
  5011122796297915792965323690662313952036403198258257937281587588166521691358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_176_1200 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 176) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5011122796297915792965323690662313952036403198258257937281587588166521691358⟩ ⟨false, 0⟩ ⟨false,
  5081139185668616195974187036357637161136548154524248552618952242418928345724⟩ ⟨false,
  16784497771048297102450123738474357488353303474325638235139311866923850368⟩ = true := by
  decide +kernel

theorem b_176_1600 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 176) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5081139185668616195974187036357637161136548154524248552618952242418928345724⟩ ⟨false,
  16784497771048297102450123738474357488353303474325638235139311866923850368⟩ ⟨false,
  4908076420880682250657485897011091602699382650500601314269709293586985696822⟩ ⟨false,
  190160369773389129603548935652319188362443356822001139062343725398129053468⟩ = true := by
  decide +kernel

theorem b_176_2000 : bothSeg evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 176) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4908076420880682250657485897011091602699382650500601314269709293586985696822⟩ ⟨false,
  190160369773389129603548935652319188362443356822001139062343725398129053468⟩ ⟨false,
  4869826424246595343051574680475927640445642675186759264837746680500277759130⟩ ⟨false,
  229234948810846446245229337597380792067999576526413366533600199316009140262⟩ = true := by
  decide +kernel

theorem b_176_2400 : bothLoop evalE (oGrid.idx 176) (oGrid.dm 176) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 176) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4869826424246595343051574680475927640445642675186759264837746680500277759130⟩ ⟨false,
  229234948810846446245229337597380792067999576526413366533600199316009140262⟩ = true := by
  decide +kernel

theorem o_row_176 : oGrid.row evalE 176 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_176_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_176_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_176_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_176_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_176_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_176_2000).1
    (bothLoop_sound b_176_2400).1))))))

theorem n_row_176 : nGrid.row evalE 176 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_176_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_176_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_176_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_176_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_176_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_176_2000).2 (bothLoop_sound b_176_2400).2))))))

theorem b_177_0 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 177) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2708253916556198668780345102484599056798919176930193947398204620714542026010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_177_400 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 177) oGrid.kl oGrid.kr 400 400 ⟨false,
  2708253916556198668780345102484599056798919176930193947398204620714542026010⟩ ⟨false, 0⟩ ⟨false,
  4378548219440105485729772332331733003655739332198043561813601290718081847854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_177_800 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 177) oGrid.kl oGrid.kr 400 800 ⟨false,
  4378548219440105485729772332331733003655739332198043561813601290718081847854⟩ ⟨false, 0⟩ ⟨false,
  4991442322747775988176086930399540395804141726589107843387117173276980033164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_177_1200 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 177) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4991442322747775988176086930399540395804141726589107843387117173276980033164⟩ ⟨false, 0⟩ ⟨false,
  5060438556424924451390840130164976083920403727600314582778815370028464101792⟩ ⟨false,
  17154445024049825436382292086833093317379952897240243845204108728573452790⟩ = true := by
  decide +kernel

theorem b_177_1600 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 177) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5060438556424924451390840130164976083920403727600314582778815370028464101792⟩ ⟨false,
  17154445024049825436382292086833093317379952897240243845204108728573452790⟩ ⟨false,
  4887678872190941225258860222867891246327702377153159648639790514471361393716⟩ ⟨false,
  190228095061935404177204367850056747287357171182594674426408199294239974690⟩ = true := by
  decide +kernel

theorem b_177_2000 : bothSeg evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 177) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4887678872190941225258860222867891246327702377153159648639790514471361393716⟩ ⟨false,
  190228095061935404177204367850056747287357171182594674426408199294239974690⟩ ⟨false,
  4849668393882443530957042423385260891705932693043236603708005690906551704302⟩ ⟨false,
  229064759720057084836437249397904042351274577120823469719912345848302741160⟩ = true := by
  decide +kernel

theorem b_177_2400 : bothLoop evalE (oGrid.idx 177) (oGrid.dm 177) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 177) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4849668393882443530957042423385260891705932693043236603708005690906551704302⟩ ⟨false,
  229064759720057084836437249397904042351274577120823469719912345848302741160⟩ = true := by
  decide +kernel

theorem o_row_177 : oGrid.row evalE 177 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_177_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_177_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_177_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_177_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_177_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_177_2000).1
    (bothLoop_sound b_177_2400).1))))))

theorem n_row_177 : nGrid.row evalE 177 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_177_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_177_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_177_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_177_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_177_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_177_2000).2 (bothLoop_sound b_177_2400).2))))))

theorem b_178_0 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 178) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2697734643706337146049351760986916966963028610045206590979681590595642616192⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_178_400 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 178) oGrid.kl oGrid.kr 400 400 ⟨false,
  2697734643706337146049351760986916966963028610045206590979681590595642616192⟩ ⟨false, 0⟩ ⟨false,
  4361552394402052395008377436647461781732189663113615112291858908406406187682⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_178_800 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 178) oGrid.kl oGrid.kr 400 800 ⟨false,
  4361552394402052395008377436647461781732189663113615112291858908406406187682⟩ ⟨false, 0⟩ ⟨false,
  4971817918085106697337677629567865377536074181720849101557175993706408513990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_178_1200 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 178) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4971817918085106697337677629567865377536074181720849101557175993706408513990⟩ ⟨false, 0⟩ ⟨false,
  5039796030474307512780215471568109027409522798301780517016446571711705320108⟩ ⟨false,
  17524933764155951471608093091490883974011195170508203138449179021539059858⟩ = true := by
  decide +kernel

theorem b_178_1600 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 178) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5039796030474307512780215471568109027409522798301780517016446571711705320108⟩ ⟨false,
  17524933764155951471608093091490883974011195170508203138449179021539059858⟩ ⟨false,
  4867340863593897682858468447830964471930562704729162180009334015959509395570⟩ ⟨false,
  190294756137692465773710972560623749735288423367108066599250949892730051216⟩ = true := by
  decide +kernel

theorem b_178_2000 : bothSeg evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 178) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4867340863593897682858468447830964471930562704729162180009334015959509395570⟩ ⟨false,
  190294756137692465773710972560623749735288423367108066599250949892730051216⟩ ⟨false,
  4829569359698121617870503011025093449413200673436290278917606275650196824006⟩ ⟨false,
  228894382980116055998767812023552154001468249534682747665103073689215642298⟩ = true := by
  decide +kernel

theorem b_178_2400 : bothLoop evalE (oGrid.idx 178) (oGrid.dm 178) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 178) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4829569359698121617870503011025093449413200673436290278917606275650196824006⟩ ⟨false,
  228894382980116055998767812023552154001468249534682747665103073689215642298⟩ = true := by
  decide +kernel

theorem o_row_178 : oGrid.row evalE 178 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_178_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_178_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_178_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_178_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_178_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_178_2000).1
    (bothLoop_sound b_178_2400).1))))))

theorem n_row_178 : nGrid.row evalE 178 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_178_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_178_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_178_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_178_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_178_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_178_2000).2 (bothLoop_sound b_178_2400).2))))))

theorem b_179_0 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 179) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2687247433685594904122984311792220520659395837376224003620820801774926581404⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_179_400 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 179) oGrid.kl oGrid.kr 400 400 ⟨false,
  2687247433685594904122984311792220520659395837376224003620820801774926581404⟩ ⟨false, 0⟩ ⟨false,
  4344606192712606805093345109155352106162538429876122477367611656962780425296⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_179_800 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 179) oGrid.kl oGrid.kr 400 800 ⟨false,
  4344606192712606805093345109155352106162538429876122477367611656962780425296⟩ ⟨false, 0⟩ ⟨false,
  4952249446350790719627184124828827944439569354408572107608865813694346947818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_179_1200 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 179) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4952249446350790719627184124828827944439569354408572107608865813694346947818⟩ ⟨false, 0⟩ ⟨false,
  5019211728105189311057747224946322618651494773545675980887874117745275496334⟩ ⟨false,
  17895683051834234657223442585872189990114700532502452258414368105633421524⟩ = true := by
  decide +kernel

theorem b_179_1600 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 179) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5019211728105189311057747224946322618651494773545675980887874117745275496334⟩ ⟨false,
  17895683051834234657223442585872189990114700532502452258414368105633421524⟩ ⟨false,
  4847062415696360366461785160065338484954159717364139418824989023483059803568⟩ ⟨false,
  190360371882643093911882199325348869173130505522163931949291581167629154168⟩ = true := by
  decide +kernel

theorem b_179_2000 : bothSeg evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 179) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4847062415696360366461785160065338484954159717364139418824989023483059803568⟩ ⟨false,
  190360371882643093911882199325348869173130505522163931949291581167629154168⟩ ⟨false,
  4809529350800973719994306870872979506451027915369584838755845198649312892824⟩ ⟨false,
  228723246635651430058143709665625605450847279860758681100018792530233457268⟩ = true := by
  decide +kernel

theorem b_179_2400 : bothLoop evalE (oGrid.idx 179) (oGrid.dm 179) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 179) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4809529350800973719994306870872979506451027915369584838755845198649312892824⟩ ⟨false,
  228723246635651430058143709665625605450847279860758681100018792530233457268⟩ = true := by
  decide +kernel

theorem o_row_179 : oGrid.row evalE 179 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_179_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_179_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_179_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_179_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_179_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_179_2000).1
    (bothLoop_sound b_179_2400).1))))))

theorem n_row_179 : nGrid.row evalE 179 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_179_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_179_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_179_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_179_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_179_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_179_2000).2 (bothLoop_sound b_179_2400).2))))))

end SandierSerfaty.CertData.Box
