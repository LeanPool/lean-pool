/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 228–239

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_228_0 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 228) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2210945578865157558031701922480632731863413030516028373378385529363885174960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_228_400 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 228) oGrid.kl oGrid.kr 400 400 ⟨false,
  2210945578865157558031701922480632731863413030516028373378385529363885174960⟩ ⟨false, 0⟩ ⟨false,
  3572689529811781478672460196860910584979476421340949600615990946121549088134⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_228_800 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 228) oGrid.kl oGrid.kr 400 800 ⟨false,
  3572689529811781478672460196860910584979476421340949600615990946121549088134⟩ ⟨false, 0⟩ ⟨false,
  4059515348135939778884547429672644888887768039073095192710419959584209537224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_228_1200 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 228) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4059515348135939778884547429672644888887768039073095192710419959584209537224⟩ ⟨false, 0⟩ ⟨false,
  4083327104853311228189430252913170395658801221394004132565763609354365725144⟩ ⟨false,
  32576670661228448875850945222964639212060914476287527335202361316829006338⟩ = true := by
  decide +kernel

theorem b_228_1600 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 228) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4083327104853311228189430252913170395658801221394004132565763609354365725144⟩ ⟨false,
  32576670661228448875850945222964639212060914476287527335202361316829006338⟩ ⟨false,
  3923858321175184836518373663471862120919111430153205451428751765196697968220⟩ ⟨false,
  192406327879221561580264798381574209051405358015951969325986333230186712500⟩ = true := by
  decide +kernel

theorem b_228_2000 : bothSeg evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 228) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3923858321175184836518373663471862120919111430153205451428751765196697968220⟩ ⟨false,
  192406327879221561580264798381574209051405358015951969325986333230186712500⟩ ⟨false,
  3897879650884920761229187324841423707246889047488582822084508742193585267826⟩ ⟨false,
  219491181096097473721221927240506845620307603181871459099553650556777326280⟩ = true := by
  decide +kernel

theorem b_228_2400 : bothLoop evalE (oGrid.idx 228) (oGrid.dm 228) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 228) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3897879650884920761229187324841423707246889047488582822084508742193585267826⟩ ⟨false,
  219491181096097473721221927240506845620307603181871459099553650556777326280⟩ = true := by
  decide +kernel

theorem o_row_228 : oGrid.row evalE 228 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_228_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_228_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_228_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_228_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_228_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_228_2000).1
    (bothLoop_sound b_228_2400).1))))))

theorem n_row_228 : nGrid.row evalE 228 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_228_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_228_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_228_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_228_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_228_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_228_2000).2 (bothLoop_sound b_228_2400).2))))))

theorem b_229_0 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 229) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2201958331009522618858767039549481621878367157039916423033315461808903874202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_229_400 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 229) oGrid.kl oGrid.kr 400 400 ⟨false,
  2201958331009522618858767039549481621878367157039916423033315461808903874202⟩ ⟨false, 0⟩ ⟨false,
  3558082383284180180128643338988511642511788745840732965880378886848741291918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_229_800 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 229) oGrid.kl oGrid.kr 400 800 ⟨false,
  3558082383284180180128643338988511642511788745840732965880378886848741291918⟩ ⟨false, 0⟩ ⟨false,
  4042597505077701392621124394860962786615387967484441162421488629752000994618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_229_1200 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 229) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4042597505077701392621124394860962786615387967484441162421488629752000994618⟩ ⟨false, 0⟩ ⟨false,
  4065726063580510171313602120676932000178017812339984445786627386752922300884⟩ ⟨false,
  32742614749005583947894954512348634565118058446725055222728540736692757810⟩ = true := by
  decide +kernel

theorem b_229_1600 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 229) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4065726063580510171313602120676932000178017812339984445786627386752922300884⟩ ⟨false,
  32742614749005583947894954512348634565118058446725055222728540736692757810⟩ ⟨false,
  3906405002320067935545371541819800092410592444821254011159666614113491314392⟩ ⟨false,
  192425439140049341917994806997202734912971477800167373839210501775491528296⟩ = true := by
  decide +kernel

theorem b_229_2000 : bothSeg evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 229) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3906405002320067935545371541819800092410592444821254011159666614113491314392⟩ ⟨false,
  192425439140049341917994806997202734912971477800167373839210501775491528296⟩ ⟨false,
  3880666895093857679309762284694321258684972375150147979136906587238702348206⟩ ⟨false,
  219295446841932014205488957598976624092991555400350935831356430332885040018⟩ = true := by
  decide +kernel

theorem b_229_2400 : bothLoop evalE (oGrid.idx 229) (oGrid.dm 229) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 229) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3880666895093857679309762284694321258684972375150147979136906587238702348206⟩ ⟨false,
  219295446841932014205488957598976624092991555400350935831356430332885040018⟩ = true := by
  decide +kernel

theorem o_row_229 : oGrid.row evalE 229 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_229_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_229_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_229_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_229_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_229_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_229_2000).1
    (bothLoop_sound b_229_2400).1))))))

theorem n_row_229 : nGrid.row evalE 229 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_229_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_229_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_229_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_229_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_229_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_229_2000).2 (bothLoop_sound b_229_2400).2))))))

theorem b_230_0 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 230) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2192999137571393113249890942261390726919842213380391829248829423070903762442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_230_400 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 230) oGrid.kl oGrid.kr 400 400 ⟨false,
  2192999137571393113249890942261390726919842213380391829248829423070903762442⟩ ⟨false, 0⟩ ⟨false,
  3543519320654459946612185433022421699454726799690934189098797692371021940860⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_230_800 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 230) oGrid.kl oGrid.kr 400 800 ⟨false,
  3543519320654459946612185433022421699454726799690934189098797692371021940860⟩ ⟨false, 0⟩ ⟨false,
  4025729863633302159462802091628529097058619280440251451812196784313060892824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_230_1200 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 230) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4025729863633302159462802091628529097058619280440251451812196784313060892824⟩ ⟨false, 0⟩ ⟨false,
  4048184613653353866157587020377483290663139867783162070276854925413061549496⟩ ⟨false,
  32901720763172730884150596674495856835696720432692564745792932842775279204⟩ = true := by
  decide +kernel

theorem b_230_1600 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 230) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4048184613653353866157587020377483290663139867783162070276854925413061549496⟩ ⟨false,
  32901720763172730884150596674495856835696720432692564745792932842775279204⟩ ⟨false,
  3889005264784341528534279106868749902586966179754330112403928794383372318310⟩ ⟨false,
  192443688367755428887178035693136289923527039763838845005827107366740194874⟩ = true := by
  decide +kernel

theorem b_230_2000 : bothSeg evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 230) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3889005264784341528534279106868749902586966179754330112403928794383372318310⟩ ⟨false,
  192443688367755428887178035693136289923527039763838845005827107366740194874⟩ ⟨false,
  3863508053608057991615675575464730771835258994464402394369821369892986165444⟩ ⟨false,
  219100370723612846903728446124256605383310775062105143287405085654557763854⟩ = true := by
  decide +kernel

theorem b_230_2400 : bothLoop evalE (oGrid.idx 230) (oGrid.dm 230) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 230) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3863508053608057991615675575464730771835258994464402394369821369892986165444⟩ ⟨false,
  219100370723612846903728446124256605383310775062105143287405085654557763854⟩ = true := by
  decide +kernel

theorem o_row_230 : oGrid.row evalE 230 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_230_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_230_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_230_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_230_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_230_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_230_2000).1
    (bothLoop_sound b_230_2400).1))))))

theorem n_row_230 : nGrid.row evalE 230 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_230_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_230_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_230_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_230_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_230_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_230_2000).2 (bothLoop_sound b_230_2400).2))))))

theorem b_231_0 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 231) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2184067890384937119700520334950184991851495844948448225852712787548626074654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_231_400 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 231) oGrid.kl oGrid.kr 400 400 ⟨false,
  2184067890384937119700520334950184991851495844948448225852712787548626074654⟩ ⟨false, 0⟩ ⟨false,
  3529000184749362584984337885521974887970248955015404242607826864030329038382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_231_800 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 231) oGrid.kl oGrid.kr 400 800 ⟨false,
  3529000184749362584984337885521974887970248955015404242607826864030329038382⟩ ⟨false, 0⟩ ⟨false,
  4008912276718102385286139569026856376062709807970802767189733774099653792016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_231_1200 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 231) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4008912276718102385286139569026856376062709807970802767189733774099653792016⟩ ⟨false, 0⟩ ⟨false,
  4030702643107057857561338625889698234410486350397546995368468758989065013896⟩ ⟨false,
  33053935190256115395813585958042494102308036867286687984714269275544840384⟩ = true := by
  decide +kernel

theorem b_231_1600 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 231) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4030702643107057857561338625889698234410486350397546995368468758989065013896⟩ ⟨false,
  33053935190256115395813585958042494102308036867286687984714269275544840384⟩ ⟨false,
  3871659093904194791410565361508719416630407111183880578564474205710207743990⟩ ⟨false,
  192460989466998401053953615728313956644840311085323781579056359860862923952⟩ = true := by
  decide +kernel

theorem b_231_2000 : bothSeg evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 231) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3871659093904194791410565361508719416630407111183880578564474205710207743990⟩ ⟨false,
  192460989466998401053953615728313956644840311085323781579056359860862923952⟩ ⟨false,
  3846403102138742175302289957262528365429306713110843196855024961791550219584⟩ ⟨false,
  218905246526161311663554609254346232461249911025969166707185070471122121476⟩ = true := by
  decide +kernel

theorem b_231_2400 : bothLoop evalE (oGrid.idx 231) (oGrid.dm 231) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 231) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3846403102138742175302289957262528365429306713110843196855024961791550219584⟩ ⟨false,
  218905246526161311663554609254346232461249911025969166707185070471122121476⟩ = true := by
  decide +kernel

theorem o_row_231 : oGrid.row evalE 231 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_231_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_231_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_231_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_231_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_231_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_231_2000).1
    (bothLoop_sound b_231_2400).1))))))

theorem n_row_231 : nGrid.row evalE 231 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_231_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_231_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_231_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_231_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_231_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_231_2000).2 (bothLoop_sound b_231_2400).2))))))

theorem b_232_0 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 232) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2175164541230044662522261200021566821962146394298907189870100292270890074996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_232_400 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 232) oGrid.kl oGrid.kr 400 400 ⟨false,
  2175164541230044662522261200021566821962146394298907189870100292270890074996⟩ ⟨false, 0⟩ ⟨false,
  3514524891795774087577572420701307784611467249219052589486217922910550339044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_232_800 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 232) oGrid.kl oGrid.kr 400 800 ⟨false,
  3514524891795774087577572420701307784611467249219052589486217922910550339044⟩ ⟨false, 0⟩ ⟨false,
  3992144642546272725328570937970975060703331851352887869034011452561807559576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_232_1200 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 232) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3992144642546272725328570937970975060703331851352887869034011452561807559576⟩ ⟨false, 0⟩ ⟨false,
  4013279991970236137095793471042715226564322298976015458380845072560059734372⟩ ⟨false,
  33199320560685219793635018035643570525589381841906866043937527911458449180⟩ = true := by
  decide +kernel

theorem b_232_1600 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 232) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4013279991970236137095793471042715226564322298976015458380845072560059734372⟩ ⟨false,
  33199320560685219793635018035643570525589381841906866043937527911458449180⟩ ⟨false,
  3854366185548128416056633075478577624890510614229193100697229979384684891006⟩ ⟨false,
  192477519300669256946489563483284254422757522303691099224595307303700006600⟩ = true := by
  decide +kernel

theorem b_232_2000 : bothSeg evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 232) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3854366185548128416056633075478577624890510614229193100697229979384684891006⟩ ⟨false,
  192477519300669256946489563483284254422757522303691099224595307303700006600⟩ ⟨false,
  3829351728607747302816559380027749545439619006893794706424015592360273067372⟩ ⟨false,
  218710379208522164041248939925247913889762880857746927178559095355250125394⟩ = true := by
  decide +kernel

theorem b_232_2400 : bothLoop evalE (oGrid.idx 232) (oGrid.dm 232) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 232) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3829351728607747302816559380027749545439619006893794706424015592360273067372⟩ ⟨false,
  218710379208522164041248939925247913889762880857746927178559095355250125394⟩ = true := by
  decide +kernel

theorem o_row_232 : oGrid.row evalE 232 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_232_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_232_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_232_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_232_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_232_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_232_2000).1
    (bothLoop_sound b_232_2400).1))))))

theorem n_row_232 : nGrid.row evalE 232 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_232_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_232_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_232_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_232_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_232_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_232_2000).2 (bothLoop_sound b_232_2400).2))))))

theorem b_233_0 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 233) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2166289028964755939697143011848704968264975651545761928168703393118694009172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_233_400 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 233) oGrid.kl oGrid.kr 400 400 ⟨false,
  2166289028964755939697143011848704968264975651545761928168703393118694009172⟩ ⟨false, 0⟩ ⟨false,
  3500093364925234492661790322529064651067630510470729804953915307504787945868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_233_800 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 233) oGrid.kl oGrid.kr 400 800 ⟨false,
  3500093364925234492661790322529064651067630510470729804953915307504787945868⟩ ⟨false, 0⟩ ⟨false,
  3975426901834549963620609327388401646517753716254481478451864172160742211176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_233_1200 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 233) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3975426901834549963620609327388401646517753716254481478451864172160742211176⟩ ⟨false, 0⟩ ⟨false,
  3995916674419676212634385718899612064981028594843856425326688013327495821314⟩ ⟨false,
  33337804100594373918497890294828975456324232867823419254497316795070794772⟩ = true := by
  decide +kernel

theorem b_233_1600 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 233) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3995916674419676212634385718899612064981028594843856425326688013327495821314⟩ ⟨false,
  33337804100594373918497890294828975456324232867823419254497316795070794772⟩ ⟨false,
  3837126487348023631390529479970470023562312043421285423403827968407108934342⟩ ⟨false,
  192493486790310782524637115997080186822997772393208276296370937285355656120⟩ = true := by
  decide +kernel

theorem b_233_2000 : bothSeg evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 233) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3837126487348023631390529479970470023562312043421285423403827968407108934342⟩ ⟨false,
  192493486790310782524637115997080186822997772393208276296370937285355656120⟩ ⟨false,
  3812353881109084040953909735384480883053081199328300987124729360078451449682⟩ ⟨false,
  218516137082049159075801779712693663659744173781780549879165448153492109234⟩ = true := by
  decide +kernel

theorem b_233_2400 : bothLoop evalE (oGrid.idx 233) (oGrid.dm 233) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 233) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3812353881109084040953909735384480883053081199328300987124729360078451449682⟩ ⟨false,
  218516137082049159075801779712693663659744173781780549879165448153492109234⟩ = true := by
  decide +kernel

theorem o_row_233 : oGrid.row evalE 233 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_233_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_233_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_233_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_233_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_233_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_233_2000).1
    (bothLoop_sound b_233_2400).1))))))

theorem n_row_233 : nGrid.row evalE 233 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_233_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_233_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_233_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_233_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_233_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_233_2000).2 (bothLoop_sound b_233_2400).2))))))

theorem b_234_0 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 234) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2157441234955677863075122983481639607520526903020903959747013238288495013942⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_234_400 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 234) oGrid.kl oGrid.kr 400 400 ⟨false,
  2157441234955677863075122983481639607520526903020903959747013238288495013942⟩ ⟨false, 0⟩ ⟨false,
  3485705427603543558158352010764493401421153329986640257044474255666023047546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_234_800 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 234) oGrid.kl oGrid.kr 400 800 ⟨false,
  3485705427603543558158352010764493401421153329986640257044474255666023047546⟩ ⟨false, 0⟩ ⟨false,
  3958758831807064375262793804152812152066895186956861918998795083375869956916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_234_1200 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 234) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3958758831807064375262793804152812152066895186956861918998795083375869956916⟩ ⟨false, 0⟩ ⟨false,
  3978612479650757510536867969753439756199104765598582458656882276985505036168⟩ ⟨false,
  33469445646236898359248908301395424368215267979498505558999211718882157148⟩ = true := by
  decide +kernel

theorem b_234_1600 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 234) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3978612479650757510536867969753439756199104765598582458656882276985505036168⟩ ⟨false,
  33469445646236898359248908301395424368215267979498505558999211718882157148⟩ ⟨false,
  3819939979136346105830085604304156594507807368175448769017798554000621172484⟩ ⟨false,
  192508521318819922646137247663489997577777752234855691347979221214881299398⟩ = true := by
  decide +kernel

theorem b_234_2000 : bothSeg evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 234) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3819939979136346105830085604304156594507807368175448769017798554000621172484⟩ ⟨false,
  192508521318819922646137247663489997577777752234855691347979221214881299398⟩ ⟨false,
  3795409538728279604936676230134888335912542201091401931545845817487390803112⟩ ⟨false,
  218322294481661276349465227882748280283127519815782474133960054845972672870⟩ = true := by
  decide +kernel

theorem b_234_2400 : bothLoop evalE (oGrid.idx 234) (oGrid.dm 234) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 234) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3795409538728279604936676230134888335912542201091401931545845817487390803112⟩ ⟨false,
  218322294481661276349465227882748280283127519815782474133960054845972672870⟩ = true := by
  decide +kernel

theorem o_row_234 : oGrid.row evalE 234 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_234_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_234_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_234_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_234_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_234_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_234_2000).1
    (bothLoop_sound b_234_2400).1))))))

theorem n_row_234 : nGrid.row evalE 234 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_234_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_234_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_234_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_234_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_234_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_234_2000).2 (bothLoop_sound b_234_2400).2))))))

theorem b_235_0 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 235) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2148621114786428497606528788954336947679491319229642345563038661979565361038⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_235_400 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 235) oGrid.kl oGrid.kr 400 400 ⟨false,
  2148621114786428497606528788954336947679491319229642345563038661979565361038⟩ ⟨false, 0⟩ ⟨false,
  3471361049156128657259431673307736303397414990731827177340652770800188096444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_235_800 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 235) oGrid.kl oGrid.kr 400 800 ⟨false,
  3471361049156128657259431673307736303397414990731827177340652770800188096444⟩ ⟨false, 0⟩ ⟨false,
  3942140439599710473883868173535387379886093758606936529996916944183322947564⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_235_1200 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 235) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3942140439599710473883868173535387379886093758606936529996916944183322947564⟩ ⟨false, 0⟩ ⟨false,
  3961367254033394836310849621356051561497045219689317550924594530399913393320⟩ ⟨false,
  33594297938217134329683963496900266426360090668896038546115248102787511618⟩ = true := by
  decide +kernel

theorem b_235_1600 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 235) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3961367254033394836310849621356051561497045219689317550924594530399913393320⟩ ⟨false,
  33594297938217134329683963496900266426360090668896038546115248102787511618⟩ ⟨false,
  3802806350361960356443637356644631143419645856725799888229889234850272442972⟩ ⟨false,
  192522797270477831707419007359135195593114510534361784908314207611955266016⟩ = true := by
  decide +kernel

theorem b_235_2000 : bothSeg evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 235) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3802806350361960356443637356644631143419645856725799888229889234850272442972⟩ ⟨false,
  192522797270477831707419007359135195593114510534361784908314207611955266016⟩ ⟨false,
  3778518376509849396876498663148423565111532446769251871909477377097666237558⟩ ⟨false,
  218128457336169342121467110634261921742302344442340807655203396000878286928⟩ = true := by
  decide +kernel

theorem b_235_2400 : bothLoop evalE (oGrid.idx 235) (oGrid.dm 235) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 235) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3778518376509849396876498663148423565111532446769251871909477377097666237558⟩ ⟨false,
  218128457336169342121467110634261921742302344442340807655203396000878286928⟩ = true := by
  decide +kernel

theorem o_row_235 : oGrid.row evalE 235 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_235_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_235_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_235_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_235_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_235_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_235_2000).1
    (bothLoop_sound b_235_2400).1))))))

theorem n_row_235 : nGrid.row evalE 235 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_235_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_235_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_235_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_235_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_235_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_235_2000).2 (bothLoop_sound b_235_2400).2))))))

theorem b_236_0 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 236) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2139828586319789804533174716994796082501140038942942475756191429437858763136⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_236_400 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 236) oGrid.kl oGrid.kr 400 400 ⟨false,
  2139828586319789804533174716994796082501140038942942475756191429437858763136⟩ ⟨false, 0⟩ ⟨false,
  3457060088914254440992738272478368679328618755958055523457921502341277775178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_236_800 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 236) oGrid.kl oGrid.kr 400 800 ⟨false,
  3457060088914254440992738272478368679328618755958055523457921502341277775178⟩ ⟨false, 0⟩ ⟨false,
  3925571562224556331268560319029181936176603523990359619642623205819640155802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_236_1200 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 236) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3925571562224556331268560319029181936176603523990359619642623205819640155802⟩ ⟨false, 0⟩ ⟨false,
  3944180882100257796616066889183462938824816270115391975562378226182805883762⟩ ⟨false,
  33712248009732507746899651698440379742881298131610261387862074732689306130⟩ = true := by
  decide +kernel

theorem b_236_1600 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 236) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3944180882100257796616066889183462938824816270115391975562378226182805883762⟩ ⟨false,
  33712248009732507746899651698440379742881298131610261387862074732689306130⟩ ⟨false,
  3785725680048859844662019418849022566473549288500181002476554954774640936306⟩ ⟨false,
  192536063079220842208932431511190620120457927767661626128178080566933363450⟩ = true := by
  decide +kernel

theorem b_236_2000 : bothSeg evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 236) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3785725680048859844662019418849022566473549288500181002476554954774640936306⟩ ⟨false,
  192536063079220842208932431511190620120457927767661626128178080566933363450⟩ ⟨false,
  3761680464541913933875918821347314009445741369059187123747391246583122787414⟩ ⟨false,
  217934623311018839341585503702557326022795054408214528787954619535897652122⟩ = true := by
  decide +kernel

theorem b_236_2400 : bothLoop evalE (oGrid.idx 236) (oGrid.dm 236) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 236) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3761680464541913933875918821347314009445741369059187123747391246583122787414⟩ ⟨false,
  217934623311018839341585503702557326022795054408214528787954619535897652122⟩ = true := by
  decide +kernel

theorem o_row_236 : oGrid.row evalE 236 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_236_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_236_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_236_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_236_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_236_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_236_2000).1
    (bothLoop_sound b_236_2400).1))))))

theorem n_row_236 : nGrid.row evalE 236 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_236_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_236_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_236_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_236_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_236_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_236_2000).2 (bothLoop_sound b_236_2400).2))))))

theorem b_237_0 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 237) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2131063582987818952496869372625324844729437171644680764560170558187481514922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_237_400 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 237) oGrid.kl oGrid.kr 400 400 ⟨false,
  2131063582987818952496869372625324844729437171644680764560170558187481514922⟩ ⟨false, 0⟩ ⟨false,
  3442802441050891350968875150816387924194476462914730727439171258389876670734⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_237_800 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 237) oGrid.kl oGrid.kr 400 800 ⟨false,
  3442802441050891350968875150816387924194476462914730727439171258389876670734⟩ ⟨false, 0⟩ ⟨false,
  3909052074006603727294672893777286617199840129067571468499720911991166868502⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_237_1200 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 237) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3909052074006603727294672893777286617199840129067571468499720911991166868502⟩ ⟨false, 0⟩ ⟨false,
  3927053252392727599354577799314850960305099234461595880793583050544171315698⟩ ⟨false,
  33823370346824245135032486202231186751079153313155973532004589006365263614⟩ = true := by
  decide +kernel

theorem b_237_1600 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 237) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3927053252392727599354577799314850960305099234461595880793583050544171315698⟩ ⟨false,
  33823370346824245135032486202231186751079153313155973532004589006365263614⟩ ⟨false,
  3768697682415408040556634678585403109083886106589352130697329156758461457274⟩ ⟨false,
  192548621780833230401470251700510330755876515538300418012796515590227107210⟩ = true := by
  decide +kernel

theorem b_237_2000 : bothSeg evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 237) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3768697682415408040556634678585403109083886106589352130697329156758461457274⟩ ⟨false,
  192548621780833230401470251700510330755876515538300418012796515590227107210⟩ ⟨false,
  3744895503725867938212453390201771883805849278433228042983586995432744298124⟩ ⟨false,
  217741787003523259022517751518644739061363844980966569132833819812727665390⟩ = true := by
  decide +kernel

theorem b_237_2400 : bothLoop evalE (oGrid.idx 237) (oGrid.dm 237) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 237) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3744895503725867938212453390201771883805849278433228042983586995432744298124⟩ ⟨false,
  217741787003523259022517751518644739061363844980966569132833819812727665390⟩ = true := by
  decide +kernel

theorem o_row_237 : oGrid.row evalE 237 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_237_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_237_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_237_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_237_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_237_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_237_2000).1
    (bothLoop_sound b_237_2400).1))))))

theorem n_row_237 : nGrid.row evalE 237 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_237_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_237_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_237_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_237_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_237_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_237_2000).2 (bothLoop_sound b_237_2400).2))))))

theorem b_238_0 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 238) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2122326027085764960815770783204696798647091268090926003383015443614125923580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_238_400 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 238) oGrid.kl oGrid.kr 400 400 ⟨false,
  2122326027085764960815770783204696798647091268090926003383015443614125923580⟩ ⟨false, 0⟩ ⟨false,
  3428588012711298593242598698410832951723508367062106393402908470521808244464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_238_800 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 238) oGrid.kl oGrid.kr 400 800 ⟨false,
  3428588012711298593242598698410832951723508367062106393402908470521808244464⟩ ⟨false, 0⟩ ⟨false,
  3892581898108452764612036369040753683175344807728872257991706030808543334526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_238_1200 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 238) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3892581898108452764612036369040753683175344807728872257991706030808543334526⟩ ⟨false, 0⟩ ⟨false,
  3909984267173099598832299645644853787816606711264466324368310356770568150542⟩ ⟨false,
  33927691261662422046520710574303635274404276714817798218864725429096319892⟩ = true := by
  decide +kernel

theorem b_238_1600 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 238) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3909984267173099598832299645644853787816606711264466324368310356770568150542⟩ ⟨false,
  33927691261662422046520710574303635274404276714817798218864725429096319892⟩ ⟨false,
  3751722320322937905015056291390932162350399227476573633604693027464790713700⟩ ⟨false,
  192560411911651630425688200130084833873014179754999160827497508603440473534⟩ = true := by
  decide +kernel

theorem b_238_2000 : bothSeg evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 238) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3751722320322937905015056291390932162350399227476573633604693027464790713700⟩ ⟨false,
  192560411911651630425688200130084833873014179754999160827497508603440473534⟩ ⟨false,
  3728163445760073667656390023865687601831856315989255061904168888207074602072⟩ ⟨false,
  217548778268057126313495702553744860092988489190067614021872353336685105894⟩ = true := by
  decide +kernel

theorem b_238_2400 : bothLoop evalE (oGrid.idx 238) (oGrid.dm 238) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 238) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3728163445760073667656390023865687601831856315989255061904168888207074602072⟩ ⟨false,
  217548778268057126313495702553744860092988489190067614021872353336685105894⟩ = true := by
  decide +kernel

theorem o_row_238 : oGrid.row evalE 238 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_238_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_238_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_238_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_238_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_238_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_238_2000).1
    (bothLoop_sound b_238_2400).1))))))

theorem n_row_238 : nGrid.row evalE 238 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_238_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_238_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_238_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_238_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_238_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_238_2000).2 (bothLoop_sound b_238_2400).2))))))

theorem b_239_0 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 239) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2113615870603038076618529569864504994690248912266512683983626670722870993058⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_239_400 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 239) oGrid.kl oGrid.kr 400 400 ⟨false,
  2113615870603038076618529569864504994690248912266512683983626670722870993058⟩ ⟨false, 0⟩ ⟨false,
  3414416739810423397608724470192997503000936975738669478932707241519638531630⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_239_800 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 239) oGrid.kl oGrid.kr 400 800 ⟨false,
  3414416739810423397608724470192997503000936975738669478932707241519638531630⟩ ⟨false, 0⟩ ⟨false,
  3876160971448302327751442639216381303537329904327185502735219926726360339432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_239_1200 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 239) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3876160971448302327751442639216381303537329904327185502735219926726360339432⟩ ⟨false, 0⟩ ⟨false,
  3892973786699954633977602382667328377126074254866638885733977602796731824096⟩ ⟨false,
  34025279506611556318554798916522572768310445569123207883431016791654682006⟩ = true := by
  decide +kernel

theorem b_239_1600 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 239) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3892973786699954633977602382667328377126074254866638885733977602796731824096⟩ ⟨false,
  34025279506611556318554798916522572768310445569123207883431016791654682006⟩ ⟨false,
  3734799563950053520567827845692445101677409470133383806891306537692602231972⟩ ⟨false,
  192571288960679269190676774396450619369820119751635827496692108168800127608⟩ = true := by
  decide +kernel

theorem b_239_2000 : bothSeg evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 239) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3734799563950053520567827845692445101677409470133383806891306537692602231972⟩ ⟨false,
  192571288960679269190676774396450619369820119751635827496692108168800127608⟩ ⟨false,
  3711484272996528304942555638244123564243151818540868369882933656818873725080⟩ ⟨false,
  217355784498718335708647588674057356799852442636013565164809299453665253458⟩ = true := by
  decide +kernel

theorem b_239_2400 : bothLoop evalE (oGrid.idx 239) (oGrid.dm 239) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 239) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3711484272996528304942555638244123564243151818540868369882933656818873725080⟩ ⟨false,
  217355784498718335708647588674057356799852442636013565164809299453665253458⟩ = true := by
  decide +kernel

theorem o_row_239 : oGrid.row evalE 239 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_239_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_239_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_239_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_239_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_239_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_239_2000).1
    (bothLoop_sound b_239_2400).1))))))

theorem n_row_239 : nGrid.row evalE 239 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_239_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_239_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_239_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_239_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_239_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_239_2000).2 (bothLoop_sound b_239_2400).2))))))

end SandierSerfaty.CertData.Box
