/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 132–143

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_132_0 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 132) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3216229445375467430961315108933751307115273151324534423217511092160498026864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_132_400 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 132) oGrid.kl oGrid.kr 400 400 ⟨false,
  3216229445375467430961315108933751307115273151324534423217511092160498026864⟩ ⟨false, 0⟩ ⟨false,
  5196656465782292839396762931964389877837691558269417114308432094909903060972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_132_800 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 132) oGrid.kl oGrid.kr 400 800 ⟨false,
  5196656465782292839396762931964389877837691558269417114308432094909903060972⟩ ⟨false, 0⟩ ⟨false,
  5934420254872330734303964880258096624267565498008534323189552319784379102554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_132_1200 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 132) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5934420254872330734303964880258096624267565498008534323189552319784379102554⟩ ⟨false, 0⟩ ⟨false,
  6048790010596567836425619948672578858488388040717284255613229932884625529278⟩ ⟨false,
  3572079911716938958137891581861591324953911121874409344782854128312473422⟩ = true := by
  decide +kernel

theorem b_132_1600 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 132) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6048790010596567836425619948672578858488388040717284255613229932884625529278⟩ ⟨false,
  3572079911716938958137891581861591324953911121874409344782854128312473422⟩ ⟨false,
  5866542718452630002269475082004191874568120002441269920793444834830882030466⟩ ⟨false,
  186097670974964777251884811368660408397239900744446236851443865550310662916⟩ = true := by
  decide +kernel

theorem b_132_2000 : bothSeg evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 132) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5866542718452630002269475082004191874568120002441269920793444834830882030466⟩ ⟨false,
  186097670974964777251884811368660408397239900744446236851443865550310662916⟩ ⟨false,
  5816754463782033071681023589519799294253204972834533892558616945807957647312⟩ ⟨false,
  236636528854885325770774452892335916996025531552874431595222733698335200126⟩ = true := by
  decide +kernel

theorem b_132_2400 : bothLoop evalE (oGrid.idx 132) (oGrid.dm 132) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 132) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5816754463782033071681023589519799294253204972834533892558616945807957647312⟩ ⟨false,
  236636528854885325770774452892335916996025531552874431595222733698335200126⟩ = true := by
  decide +kernel

theorem o_row_132 : oGrid.row evalE 132 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_132_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_132_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_132_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_132_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_132_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_132_2000).1
    (bothLoop_sound b_132_2400).1))))))

theorem n_row_132 : nGrid.row evalE 132 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_132_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_132_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_132_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_132_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_132_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_132_2000).2 (bothLoop_sound b_132_2400).2))))))

theorem b_133_0 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 133) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3204175562335746954567520427515116772573591911193431453252286016882761474720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_133_400 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 133) oGrid.kl oGrid.kr 400 400 ⟨false,
  3204175562335746954567520427515116772573591911193431453252286016882761474720⟩ ⟨false, 0⟩ ⟨false,
  5177303085326445666046659662807045777508860023435672211060644898443452720434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_133_800 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 133) oGrid.kl oGrid.kr 400 800 ⟨false,
  5177303085326445666046659662807045777508860023435672211060644898443452720434⟩ ⟨false, 0⟩ ⟨false,
  5912151405164191182305128623253667507663414926714997786304391574991895304632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_133_1200 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 133) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5912151405164191182305128623253667507663414926714997786304391574991895304632⟩ ⟨false, 0⟩ ⟨false,
  6025563760610585134932133475937726237575381307499971880947396264323715050358⟩ ⟨false,
  3767052213809892556923869190274146979563442529296172653114626770610024194⟩ = true := by
  decide +kernel

theorem b_133_1600 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 133) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6025563760610585134932133475937726237575381307499971880947396264323715050358⟩ ⟨false,
  3767052213809892556923869190274146979563442529296172653114626770610024194⟩ ⟨false,
  5843395102955811116734577784879379416456432622861846944622562590215088669334⟩ ⟨false,
  186214433746512173411713895161405907296175291412248054504121444723582004774⟩ = true := by
  decide +kernel

theorem b_133_2000 : bothSeg evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 133) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5843395102955811116734577784879379416456432622861846944622562590215088669334⟩ ⟨false,
  186214433746512173411713895161405907296175291412248054504121444723582004774⟩ ⟨false,
  5793899695550941756749592441705990569110511419683798621369852734459067136014⟩ ⟨false,
  236461888313025161537334690355765089733946884818776815324162979378572101700⟩ = true := by
  decide +kernel

theorem b_133_2400 : bothLoop evalE (oGrid.idx 133) (oGrid.dm 133) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 133) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5793899695550941756749592441705990569110511419683798621369852734459067136014⟩ ⟨false,
  236461888313025161537334690355765089733946884818776815324162979378572101700⟩ = true := by
  decide +kernel

theorem o_row_133 : oGrid.row evalE 133 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_133_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_133_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_133_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_133_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_133_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_133_2000).1
    (bothLoop_sound b_133_2400).1))))))

theorem n_row_133 : nGrid.row evalE 133 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_133_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_133_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_133_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_133_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_133_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_133_2000).2 (bothLoop_sound b_133_2400).2))))))

theorem b_134_0 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 134) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3192157788771444389640055600511596596296957295406602630070144756408940332466⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_134_400 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 134) oGrid.kl oGrid.kr 400 400 ⟨false,
  3192157788771444389640055600511596596296957295406602630070144756408940332466⟩ ⟨false, 0⟩ ⟨false,
  5158004804401226841129637623992719379094773204887297403756911543924180962662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_134_800 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 134) oGrid.kl oGrid.kr 400 800 ⟨false,
  5158004804401226841129637623992719379094773204887297403756911543924180962662⟩ ⟨false, 0⟩ ⟨false,
  5889944087664196971578631556700911531532561191079915712731078940761686322004⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_134_1200 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 134) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5889944087664196971578631556700911531532561191079915712731078940761686322004⟩ ⟨false, 0⟩ ⟨false,
  6002395710368158087059533492823157685330316309046240328988975972316111797738⟩ ⟨false,
  3967840523312064717294114885109632587647199817775067749934811872328118748⟩ = true := by
  decide +kernel

theorem b_134_1600 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 134) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6002395710368158087059533492823157685330316309046240328988975972316111797738⟩ ⟨false,
  3967840523312064717294114885109632587647199817775067749934811872328118748⟩ ⟨false,
  5820312602641701844510970471903683637611131937157410690943696869001044478932⟩ ⟨false,
  186330399158854657261919766218911103536973842646692197885745829631004642780⟩ = true := by
  decide +kernel

theorem b_134_2000 : bothSeg evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 134) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5820312602641701844510970471903683637611131937157410690943696869001044478932⟩ ⟨false,
  186330399158854657261919766218911103536973842646692197885745829631004642780⟩ ⟨false,
  5771108261629350046043136386885103200993838303975961835609598921490928619066⟩ ⟨false,
  236288531474920903983955943705756063134852412763996195892868198349464222320⟩ = true := by
  decide +kernel

theorem b_134_2400 : bothLoop evalE (oGrid.idx 134) (oGrid.dm 134) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 134) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5771108261629350046043136386885103200993838303975961835609598921490928619066⟩ ⟨false,
  236288531474920903983955943705756063134852412763996195892868198349464222320⟩ = true := by
  decide +kernel

theorem o_row_134 : oGrid.row evalE 134 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_134_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_134_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_134_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_134_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_134_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_134_2000).1
    (bothLoop_sound b_134_2400).1))))))

theorem n_row_134 : nGrid.row evalE 134 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_134_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_134_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_134_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_134_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_134_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_134_2000).2 (bothLoop_sound b_134_2400).2))))))

theorem b_135_0 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 135) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3180176025248059175066819873503898108942323071993073547160808808411434470732⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_135_400 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 135) oGrid.kl oGrid.kr 400 400 ⟨false,
  3180176025248059175066819873503898108942323071993073547160808808411434470732⟩ ⟨false, 0⟩ ⟨false,
  5138761505744303915880914873760240672546196441322206097487415867882803499832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_135_800 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 135) oGrid.kl oGrid.kr 400 800 ⟨false,
  5138761505744303915880914873760240672546196441322206097487415867882803499832⟩ ⟨false, 0⟩ ⟨false,
  5867798150046458684645143612334599881496012626817784900555880808548319389746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_135_1200 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 135) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5867798150046458684645143612334599881496012626817784900555880808548319389746⟩ ⟨false, 0⟩ ⟨false,
  5979285756692653084577521995876215334827729437452379520049347882972068537792⟩ ⟨false,
  4174418036155990068048964415372166843864846048610349753625900334507763690⟩ = true := by
  decide +kernel

theorem b_135_1600 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 135) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5979285756692653084577521995876215334827729437452379520049347882972068537792⟩ ⟨false,
  4174418036155990068048964415372166843864846048610349753625900334507763690⟩ ⟨false,
  5797295293889523680019365972407255220280772160834810773465148691809701332192⟩ ⟨false,
  186445500001060172818458752847795773377693154043607928105987954057857221424⟩ = true := by
  decide +kernel

theorem b_135_2000 : bothSeg evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 135) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5797295293889523680019365972407255220280772160834810773465148691809701332192⟩ ⟨false,
  186445500001060172818458752847795773377693154043607928105987954057857221424⟩ ⟨false,
  5748380264869187133807603974767140922662272290468242332871822152523146649752⟩ ⟨false,
  236115876077665949184809199954197976046138313165928665451389541224705908668⟩ = true := by
  decide +kernel

theorem b_135_2400 : bothLoop evalE (oGrid.idx 135) (oGrid.dm 135) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 135) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5748380264869187133807603974767140922662272290468242332871822152523146649752⟩ ⟨false,
  236115876077665949184809199954197976046138313165928665451389541224705908668⟩ = true := by
  decide +kernel

theorem o_row_135 : oGrid.row evalE 135 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_135_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_135_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_135_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_135_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_135_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_135_2000).1
    (bothLoop_sound b_135_2400).1))))))

theorem n_row_135 : nGrid.row evalE 135 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_135_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_135_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_135_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_135_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_135_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_135_2000).2 (bothLoop_sound b_135_2400).2))))))

theorem b_136_0 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 136) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3168230247905840655004576728780443755678232627190830052988747669039384404890⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_136_400 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 136) oGrid.kl oGrid.kr 400 400 ⟨false,
  3168230247905840655004576728780443755678232627190830052988747669039384404890⟩ ⟨false, 0⟩ ⟨false,
  5119573081997941063137783486754735649887235378188187043666713499021879573898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_136_800 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 136) oGrid.kl oGrid.kr 400 800 ⟨false,
  5119573081997941063137783486754735649887235378188187043666713499021879573898⟩ ⟨false, 0⟩ ⟨false,
  5845713486989954902802281468047300483219788343767283766278449698158226696280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_136_1200 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 136) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5845713486989954902802281468047300483219788343767283766278449698158226696280⟩ ⟨false, 0⟩ ⟨false,
  5956233769793354799527626505921419718773570260286139811696899889990241750856⟩ ⟨false,
  4386797893171210803142082591168182444793854822210724065112083854969030370⟩ = true := by
  decide +kernel

theorem b_136_1600 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 136) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5956233769793354799527626505921419718773570260286139811696899889990241750856⟩ ⟨false,
  4386797893171210803142082591168182444793854822210724065112083854969030370⟩ ⟨false,
  5774343100023545776540694186585389481835570981762047654922148633704933764442⟩ ⟨false,
  186558965437662302302610439132477361768069877191675105093556113609788445238⟩ = true := by
  decide +kernel

theorem b_136_2000 : bothSeg evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 136) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5774343100023545776540694186585389481835570981762047654922148633704933764442⟩ ⟨false,
  186558965437662302302610439132477361768069877191675105093556113609788445238⟩ ⟨false,
  5725715638787855625029007407944081990071910463729130422521972197228531395934⟩ ⟨false,
  235943378994426131723666309748177373276888565537183868516184896922765437638⟩ = true := by
  decide +kernel

theorem b_136_2400 : bothLoop evalE (oGrid.idx 136) (oGrid.dm 136) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 136) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5725715638787855625029007407944081990071910463729130422521972197228531395934⟩ ⟨false,
  235943378994426131723666309748177373276888565537183868516184896922765437638⟩ = true := by
  decide +kernel

theorem o_row_136 : oGrid.row evalE 136 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_136_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_136_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_136_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_136_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_136_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_136_2000).1
    (bothLoop_sound b_136_2400).1))))))

theorem n_row_136 : nGrid.row evalE 136 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_136_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_136_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_136_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_136_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_136_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_136_2000).2 (bothLoop_sound b_136_2400).2))))))

theorem b_137_0 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 137) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3156320334267592029895329570991342013383260716975558371742072467511436401650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_137_400 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 137) oGrid.kl oGrid.kr 400 400 ⟨false,
  3156320334267592029895329570991342013383260716975558371742072467511436401650⟩ ⟨false, 0⟩ ⟨false,
  5100439407803351516640414600722606528755879441257981164443217947675442801812⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_137_800 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 137) oGrid.kl oGrid.kr 400 800 ⟨false,
  5100439407803351516640414600722606528755879441257981164443217947675442801812⟩ ⟨false, 0⟩ ⟨false,
  5823690000004334890244397292725619309882230928880261229758538840857098311928⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_137_1200 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 137) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5823690000004334890244397292725619309882230928880261229758538840857098311928⟩ ⟨false, 0⟩ ⟨false,
  5933239663854449533526324475175303743979809477538682985320271030223869180812⟩ ⟨false,
  4604976109925554229290967202044597761862162407530700791742108606543467494⟩ = true := by
  decide +kernel

theorem b_137_1600 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 137) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5933239663854449533526324475175303743979809477538682985320271030223869180812⟩ ⟨false,
  4604976109925554229290967202044597761862162407530700791742108606543467494⟩ ⟨false,
  5751455604743056342202191289182784869006411335139084946314307439865186507296⟩ ⟨false,
  186671261264018033411713259748080289812295434367437340882293194907146491576⟩ = true := by
  decide +kernel

theorem b_137_2000 : bothSeg evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 137) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5751455604743056342202191289182784869006411335139084946314307439865186507296⟩ ⟨false,
  186671261264018033411713259748080289812295434367437340882293194907146491576⟩ ⟨false,
  5703113994586438407865704815680188386474198468742843830989761626139247123154⟩ ⟨false,
  235771491097333572843797845727619212686680281824378130049215635644061034806⟩ = true := by
  decide +kernel

theorem b_137_2400 : bothLoop evalE (oGrid.idx 137) (oGrid.dm 137) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 137) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5703113994586438407865704815680188386474198468742843830989761626139247123154⟩ ⟨false,
  235771491097333572843797845727619212686680281824378130049215635644061034806⟩ = true := by
  decide +kernel

theorem o_row_137 : oGrid.row evalE 137 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_137_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_137_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_137_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_137_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_137_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_137_2000).1
    (bothLoop_sound b_137_2400).1))))))

theorem n_row_137 : nGrid.row evalE 137 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_137_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_137_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_137_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_137_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_137_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_137_2000).2 (bothLoop_sound b_137_2400).2))))))

theorem b_138_0 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 138) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3144446168407637664960402859341939248108670761005600070120915789150470617898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_138_400 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 138) oGrid.kl oGrid.kr 400 400 ⟨false,
  3144446168407637664960402859341939248108670761005600070120915789150470617898⟩ ⟨false, 0⟩ ⟨false,
  5081360352865709454876697278345266963101215044644806457141485874909698766950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_138_800 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 138) oGrid.kl oGrid.kr 400 800 ⟨false,
  5081360352865709454876697278345266963101215044644806457141485874909698766950⟩ ⟨false, 0⟩ ⟨false,
  5801727529226359550177446771369304688920519218372519809574039910145250882350⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_138_1200 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 138) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5801727529226359550177446771369304688920519218372519809574039910145250882350⟩ ⟨false, 0⟩ ⟨false,
  5910303361857523832998134063520521600752081819814963295344344283373987245546⟩ ⟨false,
  4828899852339792844150780857818059588387281360896549180258751713017514270⟩ = true := by
  decide +kernel

theorem b_138_1600 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 138) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5910303361857523832998134063520521600752081819814963295344344283373987245546⟩ ⟨false,
  4828899852339792844150780857818059588387281360896549180258751713017514270⟩ ⟨false,
  5728632911955433719966792800700725386180405391243297444333897334136676052456⟩ ⟨false,
  186782078131495875410562365144932911667990264971075221539585432462843101520⟩ = true := by
  decide +kernel

theorem b_138_2000 : bothSeg evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 138) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5728632911955433719966792800700725386180405391243297444333897334136676052456⟩ ⟨false,
  186782078131495875410562365144932911667990264971075221539585432462843101520⟩ ⟨false,
  5680575471728779609423499310367424857873886241459528657556125217801066327646⟩ ⟨false,
  235599682672919002830080086331277603258610924984003833389876180853503876462⟩ = true := by
  decide +kernel

theorem b_138_2400 : bothLoop evalE (oGrid.idx 138) (oGrid.dm 138) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 138) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5680575471728779609423499310367424857873886241459528657556125217801066327646⟩ ⟨false,
  235599682672919002830080086331277603258610924984003833389876180853503876462⟩ = true := by
  decide +kernel

theorem o_row_138 : oGrid.row evalE 138 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_138_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_138_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_138_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_138_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_138_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_138_2000).1
    (bothLoop_sound b_138_2400).1))))))

theorem n_row_138 : nGrid.row evalE 138 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_138_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_138_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_138_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_138_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_138_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_138_2000).2 (bothLoop_sound b_138_2400).2))))))

theorem b_139_0 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 139) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3132607683140279844333899610988473193247892745284496107367824148590523792684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_139_400 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 139) oGrid.kl oGrid.kr 400 400 ⟨false,
  3132607683140279844333899610988473193247892745284496107367824148590523792684⟩ ⟨false, 0⟩ ⟨false,
  5062335817677379005392778565054850304868519102788091887374403857965629332538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_139_800 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 139) oGrid.kl oGrid.kr 400 800 ⟨false,
  5062335817677379005392778565054850304868519102788091887374403857965629332538⟩ ⟨false, 0⟩ ⟨false,
  5779825976151089157504769910510002609606236779317500250414417820519779053280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_139_1200 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 139) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5779825976151089157504769910510002609606236779317500250414417820519779053280⟩ ⟨false, 0⟩ ⟨false,
  5887424793770881099401195844084204961824233597757125389967904667686266798014⟩ ⟨false,
  5058530514427984043999261904037982417868379390344135722726874419397167120⟩ = true := by
  decide +kernel

theorem b_139_1600 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 139) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5887424793770881099401195844084204961824233597757125389967904667686266798014⟩ ⟨false,
  5058530514427984043999261904037982417868379390344135722726874419397167120⟩ ⟨false,
  5705875097314130763874370790859775080944634204543934393197843456591470614314⟩ ⟨false,
  186891269661117773371721210453390213358797103320082716283396859981161631460⟩ = true := by
  decide +kernel

theorem b_139_2000 : bothSeg evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 139) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5705875097314130763874370790859775080944634204543934393197843456591470614314⟩ ⟨false,
  186891269661117773371721210453390213358797103320082716283396859981161631460⟩ ⟨false,
  5658100153505894883519672399690105198236935884584266180380616249009067102372⟩ ⟨false,
  235428077491478974031094856421388540361361402773047191975177043484846513392⟩ = true := by
  decide +kernel

theorem b_139_2400 : bothLoop evalE (oGrid.idx 139) (oGrid.dm 139) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 139) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5658100153505894883519672399690105198236935884584266180380616249009067102372⟩ ⟨false,
  235428077491478974031094856421388540361361402773047191975177043484846513392⟩ = true := by
  decide +kernel

theorem o_row_139 : oGrid.row evalE 139 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_139_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_139_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_139_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_139_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_139_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_139_2000).1
    (bothLoop_sound b_139_2400).1))))))

theorem n_row_139 : nGrid.row evalE 139 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_139_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_139_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_139_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_139_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_139_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_139_2000).2 (bothLoop_sound b_139_2400).2))))))

theorem b_140_0 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 140) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3120804763041290354978774983994908121543854036705758322782692455819109889336⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_140_400 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 140) oGrid.kl oGrid.kr 400 400 ⟨false,
  3120804763041290354978774983994908121543854036705758322782692455819109889336⟩ ⟨false, 0⟩ ⟨false,
  5043365654422194785870442370670795473893477400217102324306899248430294122450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_140_800 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 140) oGrid.kl oGrid.kr 400 800 ⟨false,
  5043365654422194785870442370670795473893477400217102324306899248430294122450⟩ ⟨false, 0⟩ ⟨false,
  5757985219014682072960189621556407091708606397290952592549873237286575895878⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_140_1200 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 140) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5757985219014682072960189621556407091708606397290952592549873237286575895878⟩ ⟨false, 0⟩ ⟨false,
  5864603827967471211557760539318078806815520381647331995720686211309761738238⟩ ⟨false,
  5293866735730868399857138673332999337782440985940748325152447049922750534⟩ = true := by
  decide +kernel

theorem b_140_1600 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 140) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5864603827967471211557760539318078806815520381647331995720686211309761738238⟩ ⟨false,
  5293866735730868399857138673332999337782440985940748325152447049922750534⟩ ⟨false,
  5683181531063631811724512502959070807732662142986508217923941796653693168498⟩ ⟨false,
  187000227404930228948768983928062843852436803400733440687218469905699619600⟩ = true := by
  decide +kernel

theorem b_140_2000 : bothSeg evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 140) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5683181531063631811724512502959070807732662142986508217923941796653693168498⟩ ⟨false,
  187000227404930228948768983928062843852436803400733440687218469905699619600⟩ ⟨false,
  5635687428756101480827385484855910191156578278842778421513095033772373227626⟩ ⟨false,
  235257703858615637660473264463161819484659520630080933176320904538574364782⟩ = true := by
  decide +kernel

theorem b_140_2400 : bothLoop evalE (oGrid.idx 140) (oGrid.dm 140) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 140) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5635687428756101480827385484855910191156578278842778421513095033772373227626⟩ ⟨false,
  235257703858615637660473264463161819484659520630080933176320904538574364782⟩ = true := by
  decide +kernel

theorem o_row_140 : oGrid.row evalE 140 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_140_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_140_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_140_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_140_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_140_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_140_2000).1
    (bothLoop_sound b_140_2400).1))))))

theorem n_row_140 : nGrid.row evalE 140 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_140_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_140_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_140_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_140_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_140_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_140_2000).2 (bothLoop_sound b_140_2400).2))))))

theorem b_141_0 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 141) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3109037262466390978374946131929379063950723103854933906002482141478707362040⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_141_400 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 141) oGrid.kl oGrid.kr 400 400 ⟨false,
  3109037262466390978374946131929379063950723103854933906002482141478707362040⟩ ⟨false, 0⟩ ⟨false,
  5024449633038318367583324042504006497979265266715740725737406884794308900528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_141_800 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 141) oGrid.kl oGrid.kr 400 800 ⟨false,
  5024449633038318367583324042504006497979265266715740725737406884794308900528⟩ ⟨false, 0⟩ ⟨false,
  5736204997774377682886851082820605129164583212584366975201467583133880201356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_141_1200 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 141) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5736204997774377682886851082820605129164583212584366975201467583133880201356⟩ ⟨false, 0⟩ ⟨false,
  5841840272823713101285981412449735485024285466401052842513028222554208701636⟩ ⟨false,
  5534831300650103127670376431352267246869576390332946110519576416301313856⟩ = true := by
  decide +kernel

theorem b_141_1600 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 141) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5841840272823713101285981412449735485024285466401052842513028222554208701636⟩ ⟨false,
  5534831300650103127670376431352267246869576390332946110519576416301313856⟩ ⟨false,
  5660552315781971377439095946166655224097578908512512659757750343090251605134⟩ ⟨false,
  187107984143263768699988503874726281262326495990543964089914944288181607172⟩ = true := by
  decide +kernel

theorem b_141_2000 : bothSeg evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 141) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5660552315781971377439095946166655224097578908512512659757750343090251605134⟩ ⟨false,
  187107984143263768699988503874726281262326495990543964089914944288181607172⟩ ⟨false,
  5613337455001012522336828782136042039710625185778403101884803804353357985736⟩ ⟨false,
  235087951117332772524925472098652118856654149027243448379114768430358500126⟩ = true := by
  decide +kernel

theorem b_141_2400 : bothLoop evalE (oGrid.idx 141) (oGrid.dm 141) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 141) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5613337455001012522336828782136042039710625185778403101884803804353357985736⟩ ⟨false,
  235087951117332772524925472098652118856654149027243448379114768430358500126⟩ = true := by
  decide +kernel

theorem o_row_141 : oGrid.row evalE 141 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_141_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_141_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_141_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_141_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_141_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_141_2000).1
    (bothLoop_sound b_141_2400).1))))))

theorem n_row_141 : nGrid.row evalE 141 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_141_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_141_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_141_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_141_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_141_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_141_2000).2 (bothLoop_sound b_141_2400).2))))))

theorem b_142_0 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 142) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3097305173941359841670821303490348659746116516594740940010484344268541984744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_142_400 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 142) oGrid.kl oGrid.kr 400 400 ⟨false,
  3097305173941359841670821303490348659746116516594740940010484344268541984744⟩ ⟨false, 0⟩ ⟨false,
  5005587759988187058225564421665304143746244657379109724792714321639379423390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_142_800 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 142) oGrid.kl oGrid.kr 400 800 ⟨false,
  5005587759988187058225564421665304143746244657379109724792714321639379423390⟩ ⟨false, 0⟩ ⟨false,
  5714485311312805102498803887221983687603006493856087355013914122070166495380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_142_1200 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 142) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5714485311312805102498803887221983687603006493856087355013914122070166495380⟩ ⟨false, 0⟩ ⟨false,
  5819134181682251843769225048535683140602498062361426119030564301206137981678⟩ ⟨false,
  5781617123725506743255930763674058792595723266561246456391059737452250794⟩ = true := by
  decide +kernel

theorem b_142_1600 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 142) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5819134181682251843769225048535683140602498062361426119030564301206137981678⟩ ⟨false,
  5781617123725506743255930763674058792595723266561246456391059737452250794⟩ ⟨false,
  5637987472399822487456636390168607570492555937753296016401376764729686147430⟩ ⟨false,
  187214350682725064447651034628355225942297733518873024310918343863949461280⟩ = true := by
  decide +kernel

theorem b_142_2000 : bothSeg evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 142) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5637987472399822487456636390168607570492555937753296016401376764729686147430⟩ ⟨false,
  187214350682725064447651034628355225942297733518873024310918343863949461280⟩ ⟨false,
  5591050244808400718123472306479730461729294182848244751961536744083692803318⟩ ⟨false,
  234918237987665237437443592823537055876663937166034965208714911407066382064⟩ = true := by
  decide +kernel

theorem b_142_2400 : bothLoop evalE (oGrid.idx 142) (oGrid.dm 142) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 142) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5591050244808400718123472306479730461729294182848244751961536744083692803318⟩ ⟨false,
  234918237987665237437443592823537055876663937166034965208714911407066382064⟩ = true := by
  decide +kernel

theorem o_row_142 : oGrid.row evalE 142 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_142_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_142_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_142_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_142_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_142_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_142_2000).1
    (bothLoop_sound b_142_2400).1))))))

theorem n_row_142 : nGrid.row evalE 142 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_142_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_142_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_142_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_142_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_142_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_142_2000).2 (bothLoop_sound b_142_2400).2))))))

theorem b_143_0 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 143) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3085608369929876494035820158872688785097792189156662163963689612403776056852⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_143_400 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 143) oGrid.kl oGrid.kr 400 400 ⟨false,
  3085608369929876494035820158872688785097792189156662163963689612403776056852⟩ ⟨false, 0⟩ ⟨false,
  4986779858687215608232835607572405122739019563345929710825223471554172782596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_143_800 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 143) oGrid.kl oGrid.kr 400 800 ⟨false,
  4986779858687215608232835607572405122739019563345929710825223471554172782596⟩ ⟨false, 0⟩ ⟨false,
  5692826014306846894041198031534267361982751362247626269426325390328565480440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_143_1200 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 143) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5692826014306846894041198031534267361982751362247626269426325390328565480440⟩ ⟨false, 0⟩ ⟨false,
  5796485494051458022780791132434189206274927348198750214276199098749660512636⟩ ⟨false,
  6033947319369313971046712419206900625924261928185776709896249034190907804⟩ = true := by
  decide +kernel

theorem b_143_1600 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 143) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5796485494051458022780791132434189206274927348198750214276199098749660512636⟩ ⟨false,
  6033947319369313971046712419206900625924261928185776709896249034190907804⟩ ⟨false,
  5615486540068684841588734211175113314583907505592603111943211585736762075456⟩ ⟨false,
  187319628415178771915916208907323258656442226147711713699613163808478893422⟩ = true := by
  decide +kernel

theorem b_143_2000 : bothSeg evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 143) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5615486540068684841588734211175113314583907505592603111943211585736762075456⟩ ⟨false,
  187319628415178771915916208907323258656442226147711713699613163808478893422⟩ ⟨false,
  5568825375434378956481820376501568897476258842477432359899263508105539418100⟩ ⟨false,
  234749194395663581873344551667353490845355960559301948683608269210699549496⟩ = true := by
  decide +kernel

theorem b_143_2400 : bothLoop evalE (oGrid.idx 143) (oGrid.dm 143) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 143) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5568825375434378956481820376501568897476258842477432359899263508105539418100⟩ ⟨false,
  234749194395663581873344551667353490845355960559301948683608269210699549496⟩ = true := by
  decide +kernel

theorem o_row_143 : oGrid.row evalE 143 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_143_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_143_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_143_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_143_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_143_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_143_2000).1
    (bothLoop_sound b_143_2400).1))))))

theorem n_row_143 : nGrid.row evalE 143 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_143_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_143_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_143_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_143_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_143_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_143_2000).2 (bothLoop_sound b_143_2400).2))))))

end SandierSerfaty.CertData.Box
