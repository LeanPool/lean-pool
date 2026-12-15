/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1620–1631

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1620_0 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60093875038323670177273624687461796202035008911125628966927643429858689022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_400 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 400 ⟨false,
  60093875038323670177273624687461796202035008911125628966927643429858689022⟩ ⟨false, 0⟩ ⟨false,
  129045488874205015340790036461634774848472877965416140217431071502897084610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_800 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 800 ⟨false,
  129045488874205015340790036461634774848472877965416140217431071502897084610⟩ ⟨false, 0⟩ ⟨false,
  231296446618691716004133408346114072977258344925661544458266403436638106896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_1200 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 1200 ⟨false,
  231296446618691716004133408346114072977258344925661544458266403436638106896⟩ ⟨false, 0⟩ ⟨false,
  376427285385499130373581450945963888266690923697540101503934344694440205388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_1600 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 1600 ⟨false,
  376427285385499130373581450945963888266690923697540101503934344694440205388⟩ ⟨false, 0⟩ ⟨false,
  568025766842235387907460636911515054115438571704383115383763576033270716278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_2000 : bothSeg evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr 400 2000 ⟨false,
  568025766842235387907460636911515054115438571704383115383763576033270716278⟩ ⟨false, 0⟩ ⟨false,
  805182286449898947445608462722139777227178249267910515952893659868427981482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1620_2400 : bothLoop evalE (oGrid.idx 1620) (oGrid.dm 1620) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1620) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  805182286449898947445608462722139777227178249267910515952893659868427981482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1620 : oGrid.row evalE 1620 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1620_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1620_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1620_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1620_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1620_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1620_2000).1
    (bothLoop_sound b_1620_2400).1))))))

theorem n_row_1620 : nGrid.row evalE 1620 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1620_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1620_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1620_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1620_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1620_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1620_2000).2 (bothLoop_sound b_1620_2400).2))))))

theorem b_1621_0 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59971546962050922633544658134510102043593875726074501038658100141723047362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_400 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 400 ⟨false,
  59971546962050922633544658134510102043593875726074501038658100141723047362⟩ ⟨false, 0⟩ ⟨false,
  129253595833320258184004279164076132228268511588435943062031693705910608958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_800 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 800 ⟨false,
  129253595833320258184004279164076132228268511588435943062031693705910608958⟩ ⟨false, 0⟩ ⟨false,
  231846014155625360914566295941460665574215396349620317128429303263130111460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_1200 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 1200 ⟨false,
  231846014155625360914566295941460665574215396349620317128429303263130111460⟩ ⟨false, 0⟩ ⟨false,
  377280868922485591123721013229054918886921553785258172482658338269275017748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_1600 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 1600 ⟨false,
  377280868922485591123721013229054918886921553785258172482658338269275017748⟩ ⟨false, 0⟩ ⟨false,
  569148706706953478136529644038112270910352493949207605006234504665282632510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_2000 : bothSeg evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr 400 2000 ⟨false,
  569148706706953478136529644038112270910352493949207605006234504665282632510⟩ ⟨false, 0⟩ ⟨false,
  806546129863495732226633713049335444464055934233751596671342336617387546720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1621_2400 : bothLoop evalE (oGrid.idx 1621) (oGrid.dm 1621) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1621) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  806546129863495732226633713049335444464055934233751596671342336617387546720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1621 : oGrid.row evalE 1621 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1621_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1621_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1621_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1621_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1621_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1621_2000).1
    (bothLoop_sound b_1621_2400).1))))))

theorem n_row_1621 : nGrid.row evalE 1621 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1621_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1621_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1621_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1621_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1621_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1621_2000).2 (bothLoop_sound b_1621_2400).2))))))

theorem b_1622_0 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59863618728072974125021689211368734096910881982192610204439430555326757524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_400 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 400 ⟨false,
  59863618728072974125021689211368734096910881982192610204439430555326757524⟩ ⟨false, 0⟩ ⟨false,
  129479558949554749001526955833645117502640511777008900049553891640545338222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_800 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 800 ⟨false,
  129479558949554749001526955833645117502640511777008900049553891640545338222⟩ ⟨false, 0⟩ ⟨false,
  232413373883015697536557047752778546077884263391053009844579143809269208102⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_1200 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 1200 ⟨false,
  232413373883015697536557047752778546077884263391053009844579143809269208102⟩ ⟨false, 0⟩ ⟨false,
  378152221330379032844803840259528365494631315391785876888662332947150099788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_1600 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 1600 ⟨false,
  378152221330379032844803840259528365494631315391785876888662332947150099788⟩ ⟨false, 0⟩ ⟨false,
  570289422357851379872262306975198338990075712441713894721835921330519198662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_2000 : bothSeg evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr 400 2000 ⟨false,
  570289422357851379872262306975198338990075712441713894721835921330519198662⟩ ⟨false, 0⟩ ⟨false,
  807927773859156271940919027730325560519431543572762507815998100625365454826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1622_2400 : bothLoop evalE (oGrid.idx 1622) (oGrid.dm 1622) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1622) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  807927773859156271940919027730325560519431543572762507815998100625365454826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1622 : oGrid.row evalE 1622 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1622_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1622_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1622_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1622_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1622_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1622_2000).1
    (bothLoop_sound b_1622_2400).1))))))

theorem n_row_1622 : nGrid.row evalE 1622 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1622_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1622_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1622_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1622_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1622_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1622_2000).2 (bothLoop_sound b_1622_2400).2))))))

theorem b_1623_0 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59770228024679347790641311863395211550232380329599189229735850195557528010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_400 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 400 ⟨false,
  59770228024679347790641311863395211550232380329599189229735850195557528010⟩ ⟨false, 0⟩ ⟨false,
  129723333036478452609390091327389221723759246069022070068893814387924142964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_800 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 800 ⟨false,
  129723333036478452609390091327389221723759246069022070068893814387924142964⟩ ⟨false, 0⟩ ⟨false,
  232998480644702778476575821084146853216041657803782827203714287773698702460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_1200 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 1200 ⟨false,
  232998480644702778476575821084146853216041657803782827203714287773698702460⟩ ⟨false, 0⟩ ⟨false,
  379041297432702914377850874285511462023258104762316896300932124809202576958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_1600 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 1600 ⟨false,
  379041297432702914377850874285511462023258104762316896300932124809202576958⟩ ⟨false, 0⟩ ⟨false,
  571447868572449879072664692359200995395546982126897076960512275386162089568⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_2000 : bothSeg evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr 400 2000 ⟨false,
  571447868572449879072664692359200995395546982126897076960512275386162089568⟩ ⟨false, 0⟩ ⟨false,
  809327173163270134026341304569271187455888443689681809683509381222174888614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1623_2400 : bothLoop evalE (oGrid.idx 1623) (oGrid.dm 1623) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1623) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  809327173163270134026341304569271187455888443689681809683509381222174888614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1623 : oGrid.row evalE 1623 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1623_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1623_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1623_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1623_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1623_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1623_2000).1
    (bothLoop_sound b_1623_2400).1))))))

theorem n_row_1623 : nGrid.row evalE 1623 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1623_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1623_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1623_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1623_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1623_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1623_2000).2 (bothLoop_sound b_1623_2400).2))))))

theorem b_1624_0 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59691493503124262835635116664639774109579826725719122189355471392036300674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_400 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 400 ⟨false,
  59691493503124262835635116664639774109579826725719122189355471392036300674⟩ ⟨false, 0⟩ ⟨false,
  129984859484626009639230338033215843266319900655575012822093630121377577502⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_800 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 800 ⟨false,
  129984859484626009639230338033215843266319900655575012822093630121377577502⟩ ⟨false, 0⟩ ⟨false,
  233601275861502135260628255603556226213256808299143124415276629924398453796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_1200 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 1200 ⟨false,
  233601275861502135260628255603556226213256808299143124415276629924398453796⟩ ⟨false, 0⟩ ⟨false,
  379948038630033311215023227310634745142621578445411469022001545433615672392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_1600 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 1600 ⟨false,
  379948038630033311215023227310634745142621578445411469022001545433615672392⟩ ⟨false, 0⟩ ⟨false,
  572623986705410940644675464834051230442845371610082301264376099681158864844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_2000 : bothSeg evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr 400 2000 ⟨false,
  572623986705410940644675464834051230442845371610082301264376099681158864844⟩ ⟨false, 0⟩ ⟨false,
  810744269079437798442566874191704737791937029462690769125333455552577899450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1624_2400 : bothLoop evalE (oGrid.idx 1624) (oGrid.dm 1624) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1624) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  810744269079437798442566874191704737791937029462690769125333455552577899450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1624 : oGrid.row evalE 1624 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1624_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1624_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1624_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1624_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1624_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1624_2000).1
    (bothLoop_sound b_1624_2400).1))))))

theorem n_row_1624 : nGrid.row evalE 1624 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1624_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1624_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1624_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1624_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1624_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1624_2000).2 (bothLoop_sound b_1624_2400).2))))))

theorem b_1625_0 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59627493888001650615306714214913394575918619478245889328050770017156764336⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_400 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 400 ⟨false,
  59627493888001650615306714214913394575918619478245889328050770017156764336⟩ ⟨false, 0⟩ ⟨false,
  130264039932661977310781420709503180810597625829489160017952249766771964550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_800 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 800 ⟨false,
  130264039932661977310781420709503180810597625829489160017952249766771964550⟩ ⟨false, 0⟩ ⟨false,
  234221661202369914579742198970488492268591214857150361415299340041594267362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_1200 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 1200 ⟨false,
  234221661202369914579742198970488492268591214857150361415299340041594267362⟩ ⟨false, 0⟩ ⟨false,
  380872346571163868449868273735616587264930823366307519657335227341768240724⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_1600 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 1600 ⟨false,
  380872346571163868449868273735616587264930823366307519657335227341768240724⟩ ⟨false, 0⟩ ⟨false,
  573817678359702516007644467128416885222818049464601830277701091364633431628⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_2000 : bothSeg evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr 400 2000 ⟨false,
  573817678359702516007644467128416885222818049464601830277701091364633431628⟩ ⟨false, 0⟩ ⟨false,
  812178963159635389053187611469427559383403845954358039715317431782304756630⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1625_2400 : bothLoop evalE (oGrid.idx 1625) (oGrid.dm 1625) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1625) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  812178963159635389053187611469427559383403845954358039715317431782304756630⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1625 : oGrid.row evalE 1625 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1625_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1625_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1625_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1625_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1625_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1625_2000).1
    (bothLoop_sound b_1625_2400).1))))))

theorem n_row_1625 : nGrid.row evalE 1625 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1625_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1625_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1625_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1625_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1625_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1625_2000).2 (bothLoop_sound b_1625_2400).2))))))

theorem b_1626_0 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59578291887390459066146704554014993088031596221435367667791124935575652780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_400 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 400 ⟨false,
  59578291887390459066146704554014993088031596221435367667791124935575652780⟩ ⟨false, 0⟩ ⟨false,
  130560766131526796366417749456039724296760532200152532908014738403504636986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_800 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 800 ⟨false,
  130560766131526796366417749456039724296760532200152532908014738403504636986⟩ ⟨false, 0⟩ ⟨false,
  234859528448548741063084266014783962728881728835171322783039823737209629998⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_1200 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 1200 ⟨false,
  234859528448548741063084266014783962728881728835171322783039823737209629998⟩ ⟨false, 0⟩ ⟨false,
  381814113017251480656532758237384904746052938330195230896491193695229548494⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_1600 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 1600 ⟨false,
  381814113017251480656532758237384904746052938330195230896491193695229548494⟩ ⟨false, 0⟩ ⟨false,
  575028835250744077793129781292749485722613711366985773587258053487950396644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_2000 : bothSeg evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr 400 2000 ⟨false,
  575028835250744077793129781292749485722613711366985773587258053487950396644⟩ ⟨false, 0⟩ ⟨false,
  813631147068360132181897541544496794281713496325331169683907870346396410126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1626_2400 : bothLoop evalE (oGrid.idx 1626) (oGrid.dm 1626) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1626) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  813631147068360132181897541544496794281713496325331169683907870346396410126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1626 : oGrid.row evalE 1626 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1626_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1626_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1626_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1626_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1626_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1626_2000).1
    (bothLoop_sound b_1626_2400).1))))))

theorem n_row_1626 : nGrid.row evalE 1626 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1626_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1626_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1626_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1626_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1626_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1626_2000).2 (bothLoop_sound b_1626_2400).2))))))

theorem b_1627_0 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59543924958970312583338400094846775639315372287824848887584323885707797654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_400 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 400 ⟨false,
  59543924958970312583338400094846775639315372287824848887584323885707797654⟩ ⟨false, 0⟩ ⟨false,
  130874905482094092272970719272381518034077916194396531965428787985917160856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_800 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 800 ⟨false,
  130874905482094092272970719272381518034077916194396531965428787985917160856⟩ ⟨false, 0⟩ ⟨false,
  235514745031224914682789067998279169739897912569707181138870947676917170556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_1200 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 1200 ⟨false,
  235514745031224914682789067998279169739897912569707181138870947676917170556⟩ ⟨false, 0⟩ ⟨false,
  382773205379473306801187160265847250986902034087840281780767558638126048654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_1600 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 1600 ⟨false,
  382773205379473306801187160265847250986902034087840281780767558638126048654⟩ ⟨false, 0⟩ ⟨false,
  576257324744063489784069929257992016807121435752318364228699386057821735016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_2000 : bothSeg evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr 400 2000 ⟨false,
  576257324744063489784069929257992016807121435752318364228699386057821735016⟩ ⟨false, 0⟩ ⟨false,
  815100688120287150445909675121411353916324815741369433497131106318941300596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1627_2400 : bothLoop evalE (oGrid.idx 1627) (oGrid.dm 1627) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1627) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  815100688120287150445909675121411353916324815741369433497131106318941300596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1627 : oGrid.row evalE 1627 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1627_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1627_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1627_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1627_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1627_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1627_2000).1
    (bothLoop_sound b_1627_2400).1))))))

theorem n_row_1627 : nGrid.row evalE 1627 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1627_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1627_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1627_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1627_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1627_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1627_2000).2 (bothLoop_sound b_1627_2400).2))))))

theorem b_1628_0 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59524402731913383594955864004974841835532786466793153875481733592683863028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_400 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 400 ⟨false,
  59524402731913383594955864004974841835532786466793153875481733592683863028⟩ ⟨false, 0⟩ ⟨false,
  131206301579603490047590334115033008919958324376441837426348253156300736560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_800 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 800 ⟨false,
  131206301579603490047590334115033008919958324376441837426348253156300736560⟩ ⟨false, 0⟩ ⟨false,
  236187154575961122146138566289378583052754966883747423709992545922485284342⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_1200 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 1200 ⟨false,
  236187154575961122146138566289378583052754966883747423709992545922485284342⟩ ⟨false, 0⟩ ⟨false,
  383749467263459299540461751627445834946741205908099768228799525125604807702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_1600 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 1600 ⟨false,
  383749467263459299540461751627445834946741205908099768228799525125604807702⟩ ⟨false, 0⟩ ⟨false,
  577502990399729391447943764744390285936385578084477534421350527285006763736⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_2000 : bothSeg evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr 400 2000 ⟨false,
  577502990399729391447943764744390285936385578084477534421350527285006763736⟩ ⟨false, 0⟩ ⟨false,
  816587429824701771221367997248204627694577650468880051668803658936681084094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1628_2400 : bothLoop evalE (oGrid.idx 1628) (oGrid.dm 1628) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1628) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  816587429824701771221367997248204627694577650468880051668803658936681084094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1628 : oGrid.row evalE 1628 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1628_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1628_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1628_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1628_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1628_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1628_2000).1
    (bothLoop_sound b_1628_2400).1))))))

theorem n_row_1628 : nGrid.row evalE 1628 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1628_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1628_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1628_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1628_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1628_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1628_2000).2 (bothLoop_sound b_1628_2400).2))))))

theorem b_1629_0 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59519710211550662297489814499027736995501068708763490474373303226524165384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_400 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 400 ⟨false,
  59519710211550662297489814499027736995501068708763490474373303226524165384⟩ ⟨false, 0⟩ ⟨false,
  131554776527694118428886274470747623349349666997968567605561782332719680050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_800 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 800 ⟨false,
  131554776527694118428886274470747623349349666997968567605561782332719680050⟩ ⟨false, 0⟩ ⟨false,
  236876579216729837995193973416848551478507044353437437304505599823225309558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_1200 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 1200 ⟨false,
  236876579216729837995193973416848551478507044353437437304505599823225309558⟩ ⟨false, 0⟩ ⟨false,
  384742720783325424626161327543685341075953769730854933497004732585184642080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_1600 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 1600 ⟨false,
  384742720783325424626161327543685341075953769730854933497004732585184642080⟩ ⟨false, 0⟩ ⟨false,
  578765654286384272782996853927625366063541774569045181269081019987302354506⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_2000 : bothSeg evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr 400 2000 ⟨false,
  578765654286384272782996853927625366063541774569045181269081019987302354506⟩ ⟨false, 0⟩ ⟨false,
  818091194199532525459975076951848555737847664251583504106569364059995960526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1629_2400 : bothLoop evalE (oGrid.idx 1629) (oGrid.dm 1629) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1629) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  818091194199532525459975076951848555737847664251583504106569364059995960526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1629 : oGrid.row evalE 1629 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1629_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1629_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1629_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1629_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1629_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1629_2000).1
    (bothLoop_sound b_1629_2400).1))))))

theorem n_row_1629 : nGrid.row evalE 1629 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1629_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1629_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1629_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1629_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1629_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1629_2000).2 (bothLoop_sound b_1629_2400).2))))))

theorem b_1630_0 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59529809894273748442440231800955593233330564439790762057119593741234434896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_400 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 400 ⟨false,
  59529809894273748442440231800955593233330564439790762057119593741234434896⟩ ⟨false, 0⟩ ⟨false,
  131920136555040111437438806314659872183071037288386095500214805604140568864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_800 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 800 ⟨false,
  131920136555040111437438806314659872183071037288386095500214805604140568864⟩ ⟨false, 0⟩ ⟨false,
  237582825212548723456842380071013178268923827540885195997767344769756743586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_1200 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 1200 ⟨false,
  237582825212548723456842380071013178268923827540885195997767344769756743586⟩ ⟨false, 0⟩ ⟨false,
  385752772178308878458386920447189678000946312176340541233794932222108936546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_1600 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 1600 ⟨false,
  385752772178308878458386920447189678000946312176340541233794932222108936546⟩ ⟨false, 0⟩ ⟨false,
  580045122597879547519474175274215580162788421117249665477694566573247050366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_2000 : bothSeg evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr 400 2000 ⟨false,
  580045122597879547519474175274215580162788421117249665477694566573247050366⟩ ⟨false, 0⟩ ⟨false,
  819611787387986144898916097940552193062074303359933045786417303211464752586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1630_2400 : bothLoop evalE (oGrid.idx 1630) (oGrid.dm 1630) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1630) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  819611787387986144898916097940552193062074303359933045786417303211464752586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1630 : oGrid.row evalE 1630 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1630_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1630_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1630_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1630_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1630_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1630_2000).1
    (bothLoop_sound b_1630_2400).1))))))

theorem n_row_1630 : nGrid.row evalE 1630 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1630_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1630_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1630_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1630_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1630_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1630_2000).2 (bothLoop_sound b_1630_2400).2))))))

theorem b_1631_0 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59554646755086592699008200963273644862325414507914969992708969232444786168⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_400 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 400 ⟨false,
  59554646755086592699008200963273644862325414507914969992708969232444786168⟩ ⟨false, 0⟩ ⟨false,
  132302173855092761837323381255173263655608055494661071896916041919870333100⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_800 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 800 ⟨false,
  132302173855092761837323381255173263655608055494661071896916041919870333100⟩ ⟨false, 0⟩ ⟨false,
  238305684787222677553777204557732946755974941343861371951762978771563240932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_1200 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 1200 ⟨false,
  238305684787222677553777204557732946755974941343861371951762978771563240932⟩ ⟨false, 0⟩ ⟨false,
  386779413652509958296751294974082352209510569738318656504769021234790345914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_1600 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 1600 ⟨false,
  386779413652509958296751294974082352209510569738318656504769021234790345914⟩ ⟨false, 0⟩ ⟨false,
  581341187493017279185357164943901133211081422455042350699114545986580794992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_2000 : bothSeg evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr 400 2000 ⟨false,
  581341187493017279185357164943901133211081422455042350699114545986580794992⟩ ⟨false, 0⟩ ⟨false,
  821149001498289212173717608485884874385884721139399467123596762586749136052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1631_2400 : bothLoop evalE (oGrid.idx 1631) (oGrid.dm 1631) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1631) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  821149001498289212173717608485884874385884721139399467123596762586749136052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1631 : oGrid.row evalE 1631 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1631_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1631_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1631_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1631_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1631_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1631_2000).1
    (bothLoop_sound b_1631_2400).1))))))

theorem n_row_1631 : nGrid.row evalE 1631 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1631_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1631_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1631_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1631_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1631_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1631_2000).2 (bothLoop_sound b_1631_2400).2))))))

end SandierSerfaty.CertData.Box
