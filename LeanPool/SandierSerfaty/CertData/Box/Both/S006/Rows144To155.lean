/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 144–155

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_144_0 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 144) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3073946733229534242816905181389312491238280987953095329548248652060313330764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_144_400 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 144) oGrid.kl oGrid.kr 400 400 ⟨false,
  3073946733229534242816905181389312491238280987953095329548248652060313330764⟩ ⟨false, 0⟩ ⟨false,
  4968025844283500371698977981147778010351235175451733006085440278525648785646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_144_800 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 144) oGrid.kl oGrid.kr 400 800 ⟨false,
  4968025844283500371698977981147778010351235175451733006085440278525648785646⟩ ⟨false, 0⟩ ⟨false,
  5671227004896356968049112246132074588987356259815160515705473794219576329922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_144_1200 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 144) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5671227004896356968049112246132074588987356259815160515705473794219576329922⟩ ⟨false, 0⟩ ⟨false,
  5773894159963402406194437682500882436515580326293280579524324299181351793188⟩ ⟨false,
  6291755764714848513351356458524091302088943090397073460770515114225986864⟩ = true := by
  decide +kernel

theorem b_144_1600 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 144) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5773894159963402406194437682500882436515580326293280579524324299181351793188⟩ ⟨false,
  6291755764714848513351356458524091302088943090397073460770515114225986864⟩ ⟨false,
  5593049774700290882266057493212626207466142184945286871127841989994519006514⟩ ⟨false,
  187423350183925136822356602066887234053335913546467484592007268788007533218⟩ = true := by
  decide +kernel

theorem b_144_2000 : bothSeg evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 144) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5593049774700290882266057493212626207466142184945286871127841989994519006514⟩ ⟨false,
  187423350183925136822356602066887234053335913546467484592007268788007533218⟩ ⟨false,
  5546663132890334412917856155903436718943045088679488576809080689083438233272⟩ ⟨false,
  234579951096167960916787444777994845146427236054173728558362380288003110462⟩ = true := by
  decide +kernel

theorem b_144_2400 : bothLoop evalE (oGrid.idx 144) (oGrid.dm 144) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 144) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5546663132890334412917856155903436718943045088679488576809080689083438233272⟩ ⟨false,
  234579951096167960916787444777994845146427236054173728558362380288003110462⟩ = true := by
  decide +kernel

theorem o_row_144 : oGrid.row evalE 144 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_144_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_144_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_144_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_144_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_144_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_144_2000).1
    (bothLoop_sound b_144_2400).1))))))

theorem n_row_144 : nGrid.row evalE 144 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_144_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_144_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_144_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_144_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_144_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_144_2000).2 (bothLoop_sound b_144_2400).2))))))

theorem b_145_0 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 145) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3062320192518740292843718351363337346212628998747605381263709886973467197604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_145_400 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 145) oGrid.kl oGrid.kr 400 400 ⟨false,
  3062320192518740292843718351363337346212628998747605381263709886973467197604⟩ ⟨false, 0⟩ ⟨false,
  4949325517105481728361931674165819319288690725610605420208929268670343360110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_145_800 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 145) oGrid.kl oGrid.kr 400 800 ⟨false,
  4949325517105481728361931674165819319288690725610605420208929268670343360110⟩ ⟨false, 0⟩ ⟨false,
  5649688067966957937635217541013144088438947192354054169653253775049525240644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_145_1200 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 145) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5649688067966957937635217541013144088438947192354054169653253775049525240644⟩ ⟨false, 0⟩ ⟨false,
  5751359939832809175688829449188756692658059202355780549027789055797523849920⟩ ⟨false,
  6555028381525507515896078765374440231457733985007267817687738902870472018⟩ = true := by
  decide +kernel

theorem b_145_1600 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 145) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5751359939832809175688829449188756692658059202355780549027789055797523849920⟩ ⟨false,
  6555028381525507515896078765374440231457733985007267817687738902870472018⟩ ⟨false,
  5570676630981423836961899911501260513753402702410041561621908795186086922406⟩ ⟨false,
  187526222684674591200939599069257244739602581939498026041383281765310499484⟩ = true := by
  decide +kernel

theorem b_145_2000 : bothSeg evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 145) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5570676630981423836961899911501260513753402702410041561621908795186086922406⟩ ⟨false,
  187526222684674591200939599069257244739602581939498026041383281765310499484⟩ ⟨false,
  5524563005464476828099064056450358587337070217623234460566163165930150331828⟩ ⟨false,
  234411510893655788397519179566045866434429555493131328310266142379070203726⟩ = true := by
  decide +kernel

theorem b_145_2400 : bothLoop evalE (oGrid.idx 145) (oGrid.dm 145) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 145) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5524563005464476828099064056450358587337070217623234460566163165930150331828⟩ ⟨false,
  234411510893655788397519179566045866434429555493131328310266142379070203726⟩ = true := by
  decide +kernel

theorem o_row_145 : oGrid.row evalE 145 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_145_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_145_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_145_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_145_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_145_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_145_2000).1
    (bothLoop_sound b_145_2400).1))))))

theorem n_row_145 : nGrid.row evalE 145 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_145_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_145_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_145_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_145_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_145_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_145_2000).2 (bothLoop_sound b_145_2400).2))))))

theorem b_146_0 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 146) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3050728703878293171624393189443730790040860972229648350745489746931700685586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_146_400 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 146) oGrid.kl oGrid.kr 400 400 ⟨false,
  3050728703878293171624393189443730790040860972229648350745489746931700685586⟩ ⟨false, 0⟩ ⟨false,
  4930678869764482464770355782907152639279323251304588276881947505625703297764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_146_800 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 146) oGrid.kl oGrid.kr 400 800 ⟨false,
  4930678869764482464770355782907152639279323251304588276881947505625703297764⟩ ⟨false, 0⟩ ⟨false,
  5628209216316887642785987387279830735684529622180605471333778531427489276556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_146_1200 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 146) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5628209216316887642785987387279830735684529622180605471333778531427489276556⟩ ⟨false, 0⟩ ⟨false,
  5728883040403135335977297355674927545249547561092492031856397673020545985948⟩ ⟨false,
  6823593275805733361998284282908128526422944153461436929449903515018297676⟩ = true := by
  decide +kernel

theorem b_146_1600 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 146) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5728883040403135335977297355674927545249547561092492031856397673020545985948⟩ ⟨false,
  6823593275805733361998284282908128526422944153461436929449903515018297676⟩ ⟨false,
  5548367508060668428304973930433701892048025776018517742145526017779932046726⟩ ⟨false,
  187627806360979656649767407864450058169972451190373156395815866366972125866⟩ = true := by
  decide +kernel

theorem b_146_2000 : bothSeg evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 146) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5548367508060668428304973930433701892048025776018517742145526017779932046726⟩ ⟨false,
  187627806360979656649767407864450058169972451190373156395815866366972125866⟩ ⟨false,
  5502525376234587447670940973668737166155101672032004601603034988867587039618⟩ ⟨false,
  234243254354380810359450820431625986657196939608581030394531626205341598540⟩ = true := by
  decide +kernel

theorem b_146_2400 : bothLoop evalE (oGrid.idx 146) (oGrid.dm 146) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 146) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5502525376234587447670940973668737166155101672032004601603034988867587039618⟩ ⟨false,
  234243254354380810359450820431625986657196939608581030394531626205341598540⟩ = true := by
  decide +kernel

theorem o_row_146 : oGrid.row evalE 146 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_146_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_146_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_146_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_146_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_146_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_146_2000).1
    (bothLoop_sound b_146_2400).1))))))

theorem n_row_146 : nGrid.row evalE 146 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_146_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_146_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_146_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_146_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_146_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_146_2000).2 (bothLoop_sound b_146_2400).2))))))

theorem b_147_0 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 147) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3039172074791285704206406447830831079853024055295697935434076852991394429794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_147_400 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 147) oGrid.kl oGrid.kr 400 400 ⟨false,
  3039172074791285704206406447830831079853024055295697935434076852991394429794⟩ ⟨false, 0⟩ ⟨false,
  4912085601920500612992765645405658564784471385147735897053528623878117725164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_147_800 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 147) oGrid.kl oGrid.kr 400 800 ⟨false,
  4912085601920500612992765645405658564784471385147735897053528623878117725164⟩ ⟨false, 0⟩ ⟨false,
  5606790138402017534921553652335629990567901277841468879403763973843965725944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_147_1200 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 147) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5606790138402017534921553652335629990567901277841468879403763973843965725944⟩ ⟨false, 0⟩ ⟨false,
  5706463208727873856583545124762937552910542528334647528143505005006375141452⟩ ⟨false,
  7097386233757527480788536713788668432825760417832008019531610241762597418⟩ = true := by
  decide +kernel

theorem b_147_1600 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 147) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5706463208727873856583545124762937552910542528334647528143505005006375141452⟩ ⟨false,
  7097386233757527480788536713788668432825760417832008019531610241762597418⟩ ⟨false,
  5526121620218683451615628717973761627533639140860797377752721519589037859708⟩ ⟨false,
  187728581831364405343982069310167490408091974514326570000701651993281261752⟩ = true := by
  decide +kernel

theorem b_147_2000 : bothSeg evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 147) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5526121620218683451615628717973761627533639140860797377752721519589037859708⟩ ⟨false,
  187728581831364405343982069310167490408091974514326570000701651993281261752⟩ ⟨false,
  5480549536820121620349414106906083156683298238387778792027508983765570483554⟩ ⟨false,
  234075556305370702966568413750626207492279400824304286925994768169730860922⟩ = true := by
  decide +kernel

theorem b_147_2400 : bothLoop evalE (oGrid.idx 147) (oGrid.dm 147) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 147) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5480549536820121620349414106906083156683298238387778792027508983765570483554⟩ ⟨false,
  234075556305370702966568413750626207492279400824304286925994768169730860922⟩ = true := by
  decide +kernel

theorem o_row_147 : oGrid.row evalE 147 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_147_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_147_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_147_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_147_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_147_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_147_2000).1
    (bothLoop_sound b_147_2400).1))))))

theorem n_row_147 : nGrid.row evalE 147 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_147_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_147_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_147_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_147_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_147_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_147_2000).2 (bothLoop_sound b_147_2400).2))))))

theorem b_148_0 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 148) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3027650271235118897005153145676494869426011839731660133908116301318368927950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_148_400 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 148) oGrid.kl oGrid.kr 400 400 ⟨false,
  3027650271235118897005153145676494869426011839731660133908116301318368927950⟩ ⟨false, 0⟩ ⟨false,
  4893545765836848976727516963431129069166023975333470974756250336847992766178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_148_800 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 148) oGrid.kl oGrid.kr 400 800 ⟨false,
  4893545765836848976727516963431129069166023975333470974756250336847992766178⟩ ⟨false, 0⟩ ⟨false,
  5585430877351334278876863923418217290335316937536576501880239643546670053018⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_148_1200 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 148) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5585430877351334278876863923418217290335316937536576501880239643546670053018⟩ ⟨false, 0⟩ ⟨false,
  5684100533513680752435004982745757399240374552245574284649076557738166856112⟩ ⟨false,
  7376349054159482549880598697317501379592359972737901536532365079588501116⟩ = true := by
  decide +kernel

theorem b_148_1600 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 148) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5684100533513680752435004982745757399240374552245574284649076557738166856112⟩ ⟨false,
  7376349054159482549880598697317501379592359972737901536532365079588501116⟩ ⟨false,
  5503939347425146214500265349699217959934635268567107025851332086909257629864⟩ ⟨false,
  187828035649651396545154976515420561961431559094584161684532475466075011046⟩ = true := by
  decide +kernel

theorem b_148_2000 : bothSeg evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 148) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5503939347425146214500265349699217959934635268567107025851332086909257629864⟩ ⟨false,
  187828035649651396545154976515420561961431559094584161684532475466075011046⟩ ⟨false,
  5458635873611670998329646649015723364831224593151469694243151111598077139814⟩ ⟨false,
  233908173549449241529092037859006783402929420444359796949036120613730746580⟩ = true := by
  decide +kernel

theorem b_148_2400 : bothLoop evalE (oGrid.idx 148) (oGrid.dm 148) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 148) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5458635873611670998329646649015723364831224593151469694243151111598077139814⟩ ⟨false,
  233908173549449241529092037859006783402929420444359796949036120613730746580⟩ = true := by
  decide +kernel

theorem o_row_148 : oGrid.row evalE 148 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_148_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_148_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_148_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_148_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_148_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_148_2000).1
    (bothLoop_sound b_148_2400).1))))))

theorem n_row_148 : nGrid.row evalE 148 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_148_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_148_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_148_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_148_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_148_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_148_2000).2 (bothLoop_sound b_148_2400).2))))))

theorem b_149_0 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 149) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3016163182019335530235064396665452675812441545397261254967654901281982096790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_149_400 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 149) oGrid.kl oGrid.kr 400 400 ⟨false,
  3016163182019335530235064396665452675812441545397261254967654901281982096790⟩ ⟨false, 0⟩ ⟨false,
  4875059129980282952016886495483895964234981458571542301049538710071372046612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_149_800 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 149) oGrid.kl oGrid.kr 400 800 ⟨false,
  4875059129980282952016886495483895964234981458571542301049538710071372046612⟩ ⟨false, 0⟩ ⟨false,
  5564131211958132442513821615833368866562396887040728353694154527379612040394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_149_1200 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 149) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5564131211958132442513821615833368866562396887040728353694154527379612040394⟩ ⟨false, 0⟩ ⟨false,
  5661794867338562926353636672131670558677440725114901583794117331566553750422⟩ ⟨false,
  7660432700778002931634017770354899966715839596166858282312310772285313388⟩ = true := by
  decide +kernel

theorem b_149_1600 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 149) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5661794867338562926353636672131670558677440725114901583794117331566553750422⟩ ⟨false,
  7660432700778002931634017770354899966715839596166858282312310772285313388⟩ ⟨false,
  5481820421826440529499616855984774029408064630368536670713199146007353875780⟩ ⟨false,
  187926092734853007186953086020044908449523451423870474194013970191060756362⟩ = true := by
  decide +kernel

theorem b_149_2000 : bothSeg evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 149) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5481820421826440529499616855984774029408064630368536670713199146007353875780⟩ ⟨false,
  187926092734853007186953086020044908449523451423870474194013970191060756362⟩ ⟨false,
  5436784145933444907483252336309278779906408109841296691883517816752009421544⟩ ⟨false,
  233740498559800192234009724918466027579493826749884570666670215325839082950⟩ = true := by
  decide +kernel

theorem b_149_2400 : bothLoop evalE (oGrid.idx 149) (oGrid.dm 149) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 149) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5436784145933444907483252336309278779906408109841296691883517816752009421544⟩ ⟨false,
  233740498559800192234009724918466027579493826749884570666670215325839082950⟩ = true := by
  decide +kernel

theorem o_row_149 : oGrid.row evalE 149 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_149_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_149_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_149_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_149_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_149_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_149_2000).1
    (bothLoop_sound b_149_2400).1))))))

theorem n_row_149 : nGrid.row evalE 149 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_149_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_149_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_149_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_149_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_149_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_149_2000).2 (bothLoop_sound b_149_2400).2))))))

theorem b_150_0 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 150) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3004710714197445667670911135569815150079183921994240201992614910662485825712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_150_400 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 150) oGrid.kl oGrid.kr 400 400 ⟨false,
  3004710714197445667670911135569815150079183921994240201992614910662485825712⟩ ⟨false, 0⟩ ⟨false,
  4856625578775515066210463699905429449806264917418898382157010102293021286066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_150_800 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 150) oGrid.kl oGrid.kr 400 800 ⟨false,
  4856625578775515066210463699905429449806264917418898382157010102293021286066⟩ ⟨false, 0⟩ ⟨false,
  5542891028461732991604951097609581262944319712349162894409204238952949968692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_150_1200 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 150) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5542891028461732991604951097609581262944319712349162894409204238952949968692⟩ ⟨false, 0⟩ ⟨false,
  5639546295173172873125446697279464620186903595150370820714906428031628494980⟩ ⟨false,
  7949461487788922440505723271532292388117764397763066239619173908264258258⟩ = true := by
  decide +kernel

theorem b_150_1600 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 150) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5639546295173172873125446697279464620186903595150370820714906428031628494980⟩ ⟨false,
  7949461487788922440505723271532292388117764397763066239619173908264258258⟩ ⟨false,
  5459764649242371128520821303698550950115448435596377144837280699266854357358⟩ ⟨false,
  188022898332631272026216988853926447593425993160960926547349037225102724294⟩ = true := by
  decide +kernel

theorem b_150_2000 : bothSeg evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 150) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5459764649242371128520821303698550950115448435596377144837280699266854357358⟩ ⟨false,
  188022898332631272026216988853926447593425993160960926547349037225102724294⟩ ⟨false,
  5414994203974309798494667405372096440079386374425363914332982619807679040458⟩ ⟨false,
  233573319265715965930494953147709382315964360025099780992067935523877455550⟩ = true := by
  decide +kernel

theorem b_150_2400 : bothLoop evalE (oGrid.idx 150) (oGrid.dm 150) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 150) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5414994203974309798494667405372096440079386374425363914332982619807679040458⟩ ⟨false,
  233573319265715965930494953147709382315964360025099780992067935523877455550⟩ = true := by
  decide +kernel

theorem o_row_150 : oGrid.row evalE 150 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_150_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_150_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_150_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_150_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_150_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_150_2000).1
    (bothLoop_sound b_150_2400).1))))))

theorem n_row_150 : nGrid.row evalE 150 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_150_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_150_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_150_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_150_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_150_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_150_2000).2 (bothLoop_sound b_150_2400).2))))))

theorem b_151_0 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 151) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2993292791717570561444187050733760215069815172532112440806985101559715035306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_151_400 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 151) oGrid.kl oGrid.kr 400 400 ⟨false,
  2993292791717570561444187050733760215069815172532112440806985101559715035306⟩ ⟨false, 0⟩ ⟨false,
  4838245004041936800373518605938726750649157946777971956740597517776182333360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_151_800 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 151) oGrid.kl oGrid.kr 400 800 ⟨false,
  4838245004041936800373518605938726750649157946777971956740597517776182333360⟩ ⟨false, 0⟩ ⟨false,
  5521710201568161044147235952903506330724483486600223911622113945708325840688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_151_1200 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 151) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5521710201568161044147235952903506330724483486600223911622113945708325840688⟩ ⟨false, 0⟩ ⟨false,
  5617354719359022157157346900766623787214182086917533548908777832331845835660⟩ ⟨false,
  8243388155003881957398680498136470668758513026555391708049312172698265360⟩ = true := by
  decide +kernel

theorem b_151_1600 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 151) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5617354719359022157157346900766623787214182086917533548908777832331845835660⟩ ⟨false,
  8243388155003881957398680498136470668758513026555391708049312172698265360⟩ ⟨false,
  5437771941366377739456539670736470372844293038534721506883765818410642456032⟩ ⟨false,
  188118959644277319052174030178395222322142510694982230607096898052227562254⟩ = true := by
  decide +kernel

theorem b_151_2000 : bothSeg evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 151) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5437771941366377739456539670736470372844293038534721506883765818410642456032⟩ ⟨false,
  188118959644277319052174030178395222322142510694982230607096898052227562254⟩ ⟨false,
  5393265949623257048112262961110780357037430430056166126779815211597804205142⟩ ⟨false,
  233406513083394980754191979579417832645789689095721508365050033407160198538⟩ = true := by
  decide +kernel

theorem b_151_2400 : bothLoop evalE (oGrid.idx 151) (oGrid.dm 151) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 151) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5393265949623257048112262961110780357037430430056166126779815211597804205142⟩ ⟨false,
  233406513083394980754191979579417832645789689095721508365050033407160198538⟩ = true := by
  decide +kernel

theorem o_row_151 : oGrid.row evalE 151 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_151_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_151_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_151_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_151_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_151_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_151_2000).1
    (bothLoop_sound b_151_2400).1))))))

theorem n_row_151 : nGrid.row evalE 151 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_151_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_151_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_151_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_151_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_151_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_151_2000).2 (bothLoop_sound b_151_2400).2))))))

theorem b_152_0 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 152) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2981909319818265823957830089856750861026039263715300977979145408480066620842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_152_400 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 152) oGrid.kl oGrid.kr 400 400 ⟨false,
  2981909319818265823957830089856750861026039263715300977979145408480066620842⟩ ⟨false, 0⟩ ⟨false,
  4819917305583768503467812827727158459737275502558447443289237272911217467692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_152_800 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 152) oGrid.kl oGrid.kr 400 800 ⟨false,
  4819917305583768503467812827727158459737275502558447443289237272911217467692⟩ ⟨false, 0⟩ ⟨false,
  5500588635554660142058919798532753843098889031017479357740312950615776258066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_152_1200 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 152) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5500588635554660142058919798532753843098889031017479357740312950615776258066⟩ ⟨false, 0⟩ ⟨false,
  5595220172911916347311351126212137019093080373566361403298451037894795501240⟩ ⟨false,
  8542071371599515635027161305653366739701581101069116871260067433582527208⟩ = true := by
  decide +kernel

theorem b_152_1600 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 152) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5595220172911916347311351126212137019093080373566361403298451037894795501240⟩ ⟨false,
  8542071371599515635027161305653366739701581101069116871260067433582527208⟩ ⟨false,
  5415842155802039156250525745332937785361170797508230976218234959046987724302⟩ ⟨false,
  188213680159101815899768169345814749141026916574413640465975913105347834772⟩ = true := by
  decide +kernel

theorem b_152_2000 : bothSeg evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 152) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5415842155802039156250525745332937785361170797508230976218234959046987724302⟩ ⟨false,
  188213680159101815899768169345814749141026916574413640465975913105347834772⟩ ⟨false,
  5371599281583815326645499678672069999062298974704401613488114910591232620772⟩ ⟨false,
  233239805073600763485690536880458062939919637646980858958161373465612309884⟩ = true := by
  decide +kernel

theorem b_152_2400 : bothLoop evalE (oGrid.idx 152) (oGrid.dm 152) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 152) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5371599281583815326645499678672069999062298974704401613488114910591232620772⟩ ⟨false,
  233239805073600763485690536880458062939919637646980858958161373465612309884⟩ = true := by
  decide +kernel

theorem o_row_152 : oGrid.row evalE 152 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_152_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_152_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_152_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_152_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_152_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_152_2000).1
    (bothLoop_sound b_152_2400).1))))))

theorem n_row_152 : nGrid.row evalE 152 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_152_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_152_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_152_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_152_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_152_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_152_2000).2 (bothLoop_sound b_152_2400).2))))))

theorem b_153_0 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 153) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2970560202920564198075041972785336500745361168965006770254097417685888586946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_153_400 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 153) oGrid.kl oGrid.kr 400 400 ⟨false,
  2970560202920564198075041972785336500745361168965006770254097417685888586946⟩ ⟨false, 0⟩ ⟨false,
  4801642371194749041046713977402521190220214188921895641711931909174827306466⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_153_800 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 153) oGrid.kl oGrid.kr 400 800 ⟨false,
  4801642371194749041046713977402521190220214188921895641711931909174827306466⟩ ⟨false, 0⟩ ⟨false,
  5479526220969863397091927472315590734120103913320481119628881726197227095986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_153_1200 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 153) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5479526220969863397091927472315590734120103913320481119628881726197227095986⟩ ⟨false, 0⟩ ⟨false,
  5573142651465347304602839363537589645289589892467475870732239617324128284974⟩ ⟨false,
  8845557225335515174811616379092459149408708919557394986680029839420151070⟩ = true := by
  decide +kernel

theorem b_153_1600 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 153) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5573142651465347304602839363537589645289589892467475870732239617324128284974⟩ ⟨false,
  8845557225335515174811616379092459149408708919557394986680029839420151070⟩ ⟨false,
  5393975153671829325585189912763966296734873077440168705887425363790149054782⟩ ⟨false,
  188307272870677880434026236286643445698782579117255735321334126306921583512⟩ = true := by
  decide +kernel

theorem b_153_2000 : bothSeg evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 153) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5393975153671829325585189912763966296734873077440168705887425363790149054782⟩ ⟨false,
  188307272870677880434026236286643445698782579117255735321334126306921583512⟩ ⟨false,
  5349994108085613330811831662815636981057194132750936757062064782950660984864⟩ ⟨false,
  233073279717874738850630060304303643130392620518465897096078916616653452352⟩ = true := by
  decide +kernel

theorem b_153_2400 : bothLoop evalE (oGrid.idx 153) (oGrid.dm 153) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 153) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5349994108085613330811831662815636981057194132750936757062064782950660984864⟩ ⟨false,
  233073279717874738850630060304303643130392620518465897096078916616653452352⟩ = true := by
  decide +kernel

theorem o_row_153 : oGrid.row evalE 153 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_153_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_153_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_153_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_153_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_153_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_153_2000).1
    (bothLoop_sound b_153_2400).1))))))

theorem n_row_153 : nGrid.row evalE 153 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_153_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_153_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_153_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_153_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_153_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_153_2000).2 (bothLoop_sound b_153_2400).2))))))

theorem b_154_0 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 154) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2959245364069902344012320401520499296850988129395010628602561994522260923982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_154_400 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 154) oGrid.kl oGrid.kr 400 400 ⟨false,
  2959245364069902344012320401520499296850988129395010628602561994522260923982⟩ ⟨false, 0⟩ ⟨false,
  4783420038219734146266957253032845367391224463143760672163078721833714218832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_154_800 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 154) oGrid.kl oGrid.kr 400 800 ⟨false,
  4783420038219734146266957253032845367391224463143760672163078721833714218832⟩ ⟨false, 0⟩ ⟨false,
  5458522789844705521803178802908348257228496049044215157596486219936705917364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_154_1200 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 154) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5458522789844705521803178802908348257228496049044215157596486219936705917364⟩ ⟨false, 0⟩ ⟨false,
  5551122131952555658257918530767736754740681319323953375156323455767123778640⟩ ⟨false,
  9153663842320647129196885273729053580984333925641746305336352772154676470⟩ = true := by
  decide +kernel

theorem b_154_1600 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 154) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5551122131952555658257918530767736754740681319323953375156323455767123778640⟩ ⟨false,
  9153663842320647129196885273729053580984333925641746305336352772154676470⟩ ⟨false,
  5372170992433294612794515529839569378064193938403987543667075616626011074164⟩ ⟨false,
  188399774661284640953867629351461737605963245783434897807296558375361173964⟩ = true := by
  decide +kernel

theorem b_154_2000 : bothSeg evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 154) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5372170992433294612794515529839569378064193938403987543667075616626011074164⟩ ⟨false,
  188399774661284640953867629351461737605963245783434897807296558375361173964⟩ ⟨false,
  5328450506694391417818468439705090029039913906047044035701392333063586040200⟩ ⟨false,
  232906865102203982055192041529649950747431952568087930832227486408386445650⟩ = true := by
  decide +kernel

theorem b_154_2400 : bothLoop evalE (oGrid.idx 154) (oGrid.dm 154) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 154) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5328450506694391417818468439705090029039913906047044035701392333063586040200⟩ ⟨false,
  232906865102203982055192041529649950747431952568087930832227486408386445650⟩ = true := by
  decide +kernel

theorem o_row_154 : oGrid.row evalE 154 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_154_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_154_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_154_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_154_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_154_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_154_2000).1
    (bothLoop_sound b_154_2400).1))))))

theorem n_row_154 : nGrid.row evalE 154 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_154_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_154_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_154_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_154_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_154_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_154_2000).2 (bothLoop_sound b_154_2400).2))))))

theorem b_155_0 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 155) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2947964667240849972182434457256714985245794075334615073165360514818037754680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_155_400 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 155) oGrid.kl oGrid.kr 400 400 ⟨false,
  2947964667240849972182434457256714985245794075334615073165360514818037754680⟩ ⟨false, 0⟩ ⟨false,
  4765250157752354711328368883498379459352836169270788477947521343781666646744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_155_800 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 155) oGrid.kl oGrid.kr 400 800 ⟨false,
  4765250157752354711328368883498379459352836169270788477947521343781666646744⟩ ⟨false, 0⟩ ⟨false,
  5437578180361052034525983860288307135750103856947378224019280550216495525930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_155_1200 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 155) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5437578180361052034525983860288307135750103856947378224019280550216495525930⟩ ⟨false, 0⟩ ⟨false,
  5529158551502147425652769178341368920459172711643821773964408688566689171244⟩ ⟨false,
  9466172360281610605478424808940074338481437469765365806896903666866478666⟩ = true := by
  decide +kernel

theorem b_155_1600 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 155) oGrid.kl oGrid.kr 400 1600 ⟨false,
  5529158551502147425652769178341368920459172711643821773964408688566689171244⟩ ⟨false,
  9466172360281610605478424808940074338481437469765365806896903666866478666⟩ ⟨false,
  5350429185703921254937964831735547736733465637021348054456224928984120626132⟩ ⟨false,
  188491277363734343638685199384703701697326518041331337122657030499878220822⟩ = true := by
  decide +kernel

theorem b_155_2000 : bothSeg evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 155) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5350429185703921254937964831735547736733465637021348054456224928984120626132⟩ ⟨false,
  188491277363734343638685199384703701697326518041331337122657030499878220822⟩ ⟨false,
  5306968007790591704258906793549779648997732816667547187708033036401706610176⟩ ⟨false,
  232740774814062366808018489147771476148246414756086995458256315219879412944⟩ = true := by
  decide +kernel

theorem b_155_2400 : bothLoop evalE (oGrid.idx 155) (oGrid.dm 155) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 155) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5306968007790591704258906793549779648997732816667547187708033036401706610176⟩ ⟨false,
  232740774814062366808018489147771476148246414756086995458256315219879412944⟩ = true := by
  decide +kernel

theorem o_row_155 : oGrid.row evalE 155 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_155_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_155_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_155_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_155_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_155_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_155_2000).1
    (bothLoop_sound b_155_2400).1))))))

theorem n_row_155 : nGrid.row evalE 155 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_155_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_155_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_155_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_155_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_155_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_155_2000).2 (bothLoop_sound b_155_2400).2))))))

end SandierSerfaty.CertData.Box
