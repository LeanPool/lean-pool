/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 240–251

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_240_0 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 240) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2104933052890813865102310548742757078831017536310128277856180777685798875154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_240_400 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 240) oGrid.kl oGrid.kr 400 400 ⟨false,
  2104933052890813865102310548742757078831017536310128277856180777685798875154⟩ ⟨false, 0⟩ ⟨false,
  3400288527136513032047612861490295186817122350414420709111599413564685950354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_240_800 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 240) oGrid.kl oGrid.kr 400 800 ⟨false,
  3400288527136513032047612861490295186817122350414420709111599413564685950354⟩ ⟨false, 0⟩ ⟨false,
  3859789153986408793337972703310516480051160197914834382938927080168892556266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_240_1200 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 240) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3859789153986408793337972703310516480051160197914834382938927080168892556266⟩ ⟨false, 0⟩ ⟨false,
  3876021704124079308462274684816906137223035418086831178249650491167397888690⟩ ⟨false,
  34116109318430988978994202548989312178286520323335341942151900200241320676⟩ = true := by
  decide +kernel

theorem b_240_1600 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 240) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3876021704124079308462274684816906137223035418086831178249650491167397888690⟩ ⟨false,
  34116109318430988978994202548989312178286520323335341942151900200241320676⟩ ⟨false,
  3717929365054748609907792651379716737921120912281466516787179907447207581254⟩ ⟨false,
  192581281563110198482897910715001016616192491587374679346996025910239945916⟩ = true := by
  decide +kernel

theorem b_240_2000 : bothSeg evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 240) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3717929365054748609907792651379716737921120912281466516787179907447207581254⟩ ⟨false,
  192581281563110198482897910715001016616192491587374679346996025910239945916⟩ ⟨false,
  3694857921305173594564910699077126321630102897228043957731952413791867233038⟩ ⟨false,
  217163618621344171268521778390717074581451579286747468951982489630922292096⟩ = true := by
  decide +kernel

theorem b_240_2400 : bothLoop evalE (oGrid.idx 240) (oGrid.dm 240) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 240) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3694857921305173594564910699077126321630102897228043957731952413791867233038⟩ ⟨false,
  217163618621344171268521778390717074581451579286747468951982489630922292096⟩ = true := by
  decide +kernel

theorem o_row_240 : oGrid.row evalE 240 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_240_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_240_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_240_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_240_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_240_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_240_2000).1
    (bothLoop_sound b_240_2400).1))))))

theorem n_row_240 : nGrid.row evalE 240 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_240_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_240_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_240_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_240_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_240_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_240_2000).2 (bothLoop_sound b_240_2400).2))))))

theorem b_241_0 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 241) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2096277429635742846816503357231259971152933544489002967289331134900259403712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_241_400 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 241) oGrid.kl oGrid.kr 400 400 ⟨false,
  2096277429635742846816503357231259971152933544489002967289331134900259403712⟩ ⟨false, 0⟩ ⟨false,
  3386203188576965313129838489151075407284900654746450126547032167023393473962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_241_800 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 241) oGrid.kl oGrid.kr 400 800 ⟨false,
  3386203188576965313129838489151075407284900654746450126547032167023393473962⟩ ⟨false, 0⟩ ⟨false,
  3843466303195372538819820472066464278232460239959238708083295497234538863828⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_241_1200 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 241) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3843466303195372538819820472066464278232460239959238708083295497234538863828⟩ ⟨false, 0⟩ ⟨false,
  3859127809216314228687161855801961409003071558224765554588701262533865036600⟩ ⟨false,
  34200232408177555102366354464108172706008715175451476627174812742127012086⟩ = true := by
  decide +kernel

theorem b_241_1600 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 241) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3859127809216314228687161855801961409003071558224765554588701262533865036600⟩ ⟨false,
  34200232408177555102366354464108172706008715175451476627174812742127012086⟩ ⟨false,
  3701111471976576057335965235501672880597343334229510785897158382273660858590⟩ ⟨false,
  192590428301238015331463285466195858637055132477098870956740634280281145004⟩ = true := by
  decide +kernel

theorem b_241_2000 : bothSeg evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 241) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3701111471976576057335965235501672880597343334229510785897158382273660858590⟩ ⟨false,
  192590428301238015331463285466195858637055132477098870956740634280281145004⟩ ⟨false,
  3678284088986655099238765240595613848099386552175114799218544135405604197702⟩ ⟨false,
  216971242507688472181601911794554576805068950974872232026257269057336060492⟩ = true := by
  decide +kernel

theorem b_241_2400 : bothLoop evalE (oGrid.idx 241) (oGrid.dm 241) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 241) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3678284088986655099238765240595613848099386552175114799218544135405604197702⟩ ⟨false,
  216971242507688472181601911794554576805068950974872232026257269057336060492⟩ = true := by
  decide +kernel

theorem o_row_241 : oGrid.row evalE 241 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_241_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_241_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_241_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_241_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_241_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_241_2000).1
    (bothLoop_sound b_241_2400).1))))))

theorem n_row_241 : nGrid.row evalE 241 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_241_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_241_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_241_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_241_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_241_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_241_2000).2 (bothLoop_sound b_241_2400).2))))))

theorem b_242_0 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 242) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2087648984942159255442159592819113833989345646861290440357804461107137674606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_242_400 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 242) oGrid.kl oGrid.kr 400 400 ⟨false,
  2087648984942159255442159592819113833989345646861290440357804461107137674606⟩ ⟨false, 0⟩ ⟨false,
  3372160664887353518642914123463693280608332503647146863665184812937839648218⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_242_800 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 242) oGrid.kl oGrid.kr 400 800 ⟨false,
  3372160664887353518642914123463693280608332503647146863665184812937839648218⟩ ⟨false, 0⟩ ⟨false,
  3827192339678384320522363929082166080361097622098197009753679618639445086206⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_242_1200 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 242) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3827192339678384320522363929082166080361097622098197009753679618639445086206⟩ ⟨false, 0⟩ ⟨false,
  3842291968783334501234031076816814413162970796029830953018764992095611560868⟩ ⟨false,
  34277740938643412489282151244151465962653416220693138529045604819102174714⟩ = true := by
  decide +kernel

theorem b_242_1600 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 242) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3842291968783334501234031076816814413162970796029830953018764992095611560868⟩ ⟨false,
  34277740938643412489282151244151465962653416220693138529045604819102174714⟩ ⟨false,
  3684345847780417340993705202212102135980276407946812561566368854364255899456⟩ ⟨false,
  192598725832660672944068795148681099067092878963672464360327233207497550308⟩ = true := by
  decide +kernel

theorem b_242_2000 : bothSeg evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 242) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3684345847780417340993705202212102135980276407946812561566368854364255899456⟩ ⟨false,
  192598725832660672944068795148681099067092878963672464360327233207497550308⟩ ⟨false,
  3661762760786789126533749778205635684820623968219990846392123209683202426144⟩ ⟨false,
  216779113783742279439798716622694964683367218398005800111819676938587879238⟩ = true := by
  decide +kernel

theorem b_242_2400 : bothLoop evalE (oGrid.idx 242) (oGrid.dm 242) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 242) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3661762760786789126533749778205635684820623968219990846392123209683202426144⟩ ⟨false,
  216779113783742279439798716622694964683367218398005800111819676938587879238⟩ = true := by
  decide +kernel

theorem o_row_242 : oGrid.row evalE 242 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_242_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_242_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_242_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_242_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_242_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_242_2000).1
    (bothLoop_sound b_242_2400).1))))))

theorem n_row_242 : nGrid.row evalE 242 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_242_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_242_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_242_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_242_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_242_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_242_2000).2 (bothLoop_sound b_242_2400).2))))))

theorem b_243_0 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 243) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2079047646902999679682926365350813528911098286474547447684757446073971026070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_243_400 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 243) oGrid.kl oGrid.kr 400 400 ⟨false,
  2079047646902999679682926365350813528911098286474547447684757446073971026070⟩ ⟨false, 0⟩ ⟨false,
  3358160869859107825700454259986053427536028359808233252223879405676141928026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_243_800 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 243) oGrid.kl oGrid.kr 400 800 ⟨false,
  3358160869859107825700454259986053427536028359808233252223879405676141928026⟩ ⟨false, 0⟩ ⟨false,
  3810967144224900458207736950726276693842571725130294951779860078754007054120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_243_1200 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 243) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3810967144224900458207736950726276693842571725130294951779860078754007054120⟩ ⟨false, 0⟩ ⟨false,
  3825514089435064235426657331594797732426170022607190957440040654276269940558⟩ ⟨false,
  34348691331499675334759614487296041945431622045430525004525114353494487612⟩ = true := by
  decide +kernel

theorem b_243_1600 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 243) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3825514089435064235426657331594797732426170022607190957440040654276269940558⟩ ⟨false,
  34348691331499675334759614487296041945431622045430525004525114353494487612⟩ ⟨false,
  3667632405132314218780260082932437663368406805807586737009191281954222278856⟩ ⟨false,
  192606200126051436960853436962160486486079584778194799529052538556341263024⟩ = true := by
  decide +kernel

theorem b_243_2000 : bothSeg evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 243) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3667632405132314218780260082932437663368406805807586737009191281954222278856⟩ ⟨false,
  192606200126051436960853436962160486486079584778194799529052538556341263024⟩ ⟨false,
  3645293827060153842982660897988945018114363481671976166550402028309009138256⟩ ⟨false,
  216587411214910094520740086010277527411922796434798034060509873862930818416⟩ = true := by
  decide +kernel

theorem b_243_2400 : bothLoop evalE (oGrid.idx 243) (oGrid.dm 243) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 243) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3645293827060153842982660897988945018114363481671976166550402028309009138256⟩ ⟨false,
  216587411214910094520740086010277527411922796434798034060509873862930818416⟩ = true := by
  decide +kernel

theorem o_row_243 : oGrid.row evalE 243 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_243_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_243_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_243_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_243_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_243_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_243_2000).1
    (bothLoop_sound b_243_2400).1))))))

theorem n_row_243 : nGrid.row evalE 243 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_243_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_243_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_243_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_243_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_243_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_243_2000).2 (bothLoop_sound b_243_2400).2))))))

theorem b_244_0 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 244) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2070473308631001926433737983417221758984413597263765042868002003719828708986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_244_400 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 244) oGrid.kl oGrid.kr 400 400 ⟨false,
  2070473308631001926433737983417221758984413597263765042868002003719828708986⟩ ⟨false, 0⟩ ⟨false,
  3344203699857515019976722950919971099766750114606223111993306926060850793082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_244_800 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 244) oGrid.kl oGrid.kr 400 800 ⟨false,
  3344203699857515019976722950919971099766750114606223111993306926060850793082⟩ ⟨false, 0⟩ ⟨false,
  3794790639487230161254311743023285864210151077163409452503432970442237447514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_244_1200 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 244) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3794790639487230161254311743023285864210151077163409452503432970442237447514⟩ ⟨false, 0⟩ ⟨false,
  3808793569950422238975765649694176803754607496012063856330290113935688077074⟩ ⟨false,
  34413390725590012345583420833718510129359518886864398526392446534784562642⟩ = true := by
  decide +kernel

theorem b_244_1600 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 244) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3808793569950422238975765649694176803754607496012063856330290113935688077074⟩ ⟨false,
  34413390725590012345583420833718510129359518886864398526392446534784562642⟩ ⟨false,
  3650970700218610806842203178986561110616488094650601051353464624861018911230⟩ ⟨false,
  192613052935430571743631595249415323895611571554097061223956713817505708476⟩ = true := by
  decide +kernel

theorem b_244_2000 : bothSeg evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 244) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3650970700218610806842203178986561110616488094650601051353464624861018911230⟩ ⟨false,
  192613052935430571743631595249415323895611571554097061223956713817505708476⟩ ⟨false,
  3628876832736634530127856956857253315860968759348926254716663411746760273472⟩ ⟨false,
  216396149465802336382420671731283812213562105708878130726597075197051814620⟩ = true := by
  decide +kernel

theorem b_244_2400 : bothLoop evalE (oGrid.idx 244) (oGrid.dm 244) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 244) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3628876832736634530127856956857253315860968759348926254716663411746760273472⟩ ⟨false,
  216396149465802336382420671731283812213562105708878130726597075197051814620⟩ = true := by
  decide +kernel

theorem o_row_244 : oGrid.row evalE 244 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_244_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_244_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_244_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_244_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_244_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_244_2000).1
    (bothLoop_sound b_244_2400).1))))))

theorem n_row_244 : nGrid.row evalE 244 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_244_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_244_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_244_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_244_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_244_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_244_2000).2 (bothLoop_sound b_244_2400).2))))))

theorem b_245_0 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 245) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2061925934736734335835335222027147456223742518623433270992251037156913056426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_245_400 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 245) oGrid.kl oGrid.kr 400 400 ⟨false,
  2061925934736734335835335222027147456223742518623433270992251037156913056426⟩ ⟨false, 0⟩ ⟨false,
  3330289045474705782436120561811726907332932086257789827240059876292979249626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_245_800 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 245) oGrid.kl oGrid.kr 400 800 ⟨false,
  3330289045474705782436120561811726907332932086257789827240059876292979249626⟩ ⟨false, 0⟩ ⟨false,
  3778662716310330432441013544944385282732475652173723081149169638952446726554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_245_1200 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 245) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3778662716310330432441013544944385282732475652173723081149169638952446726554⟩ ⟨false, 0⟩ ⟨false,
  3792130589423962270353249890923872219350081200219600718323993138989170197610⟩ ⟨false,
  34471665462525294003651008190333333539734889361099708461182276877787029068⟩ = true := by
  decide +kernel

theorem b_245_1600 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 245) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3792130589423962270353249890923872219350081200219600718323993138989170197610⟩ ⟨false,
  34471665462525294003651008190333333539734889361099708461182276877787029068⟩ ⟨false,
  3634360866499157901565801236241796998198023589256972979633640567930216403612⟩ ⟨false,
  192619321760097872560468598504031688596601303127371105121147759490063567176⟩ = true := by
  decide +kernel

theorem b_245_2000 : bothSeg evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 245) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3634360866499157901565801236241796998198023589256972979633640567930216403612⟩ ⟨false,
  192619321760097872560468598504031688596601303127371105121147759490063567176⟩ ⟨false,
  3612511892942623126550627221015616265696619149503120904516409098053260707224⟩ ⟨false,
  216205211387236461724286768080341920757097513918849810120477068568719616984⟩ = true := by
  decide +kernel

theorem b_245_2400 : bothLoop evalE (oGrid.idx 245) (oGrid.dm 245) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 245) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3612511892942623126550627221015616265696619149503120904516409098053260707224⟩ ⟨false,
  216205211387236461724286768080341920757097513918849810120477068568719616984⟩ = true := by
  decide +kernel

theorem o_row_245 : oGrid.row evalE 245 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_245_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_245_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_245_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_245_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_245_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_245_2000).1
    (bothLoop_sound b_245_2400).1))))))

theorem n_row_245 : nGrid.row evalE 245 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_245_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_245_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_245_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_245_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_245_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_245_2000).2 (bothLoop_sound b_245_2400).2))))))

theorem b_246_0 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 246) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2053405452774292422398417836628437950865017724846303195372253021495748053918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_246_400 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 246) oGrid.kl oGrid.kr 400 400 ⟨false,
  2053405452774292422398417836628437950865017724846303195372253021495748053918⟩ ⟨false, 0⟩ ⟨false,
  3316416819938351720907765889291744018319560908852186477463318302731666268060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_246_800 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 246) oGrid.kl oGrid.kr 400 800 ⟨false,
  3316416819938351720907765889291744018319560908852186477463318302731666268060⟩ ⟨false, 0⟩ ⟨false,
  3762583245806183175066846569685410273863765762227996292659930796305926242532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_246_1200 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 246) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3762583245806183175066846569685410273863765762227996292659930796305926242532⟩ ⟨false, 0⟩ ⟨false,
  3775524941176351322700763320223821791154183709992016806371792757215758801418⟩ ⟨false,
  34523578542610255460710974947097107474863270297397568602399563097318193286⟩ = true := by
  decide +kernel

theorem b_246_1600 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 246) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3775524941176351322700763320223821791154183709992016806371792757215758801418⟩ ⟨false,
  34523578542610255460710974947097107474863270297397568602399563097318193286⟩ ⟨false,
  3617802905783560232577148564960301848026709782444310975946627571693887242008⟩ ⟨false,
  192624743733027869582753387803148033917579308593906549923947244752006514478⟩ = true := by
  decide +kernel

theorem b_246_2000 : bothSeg evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 246) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3617802905783560232577148564960301848026709782444310975946627571693887242008⟩ ⟨false,
  192624743733027869582753387803148033917579308593906549923947244752006514478⟩ ⟨false,
  3596198980057953470346951409122607444915789179072086185995752786076655338862⟩ ⟨false,
  216014391002031957482905581893446600213642995080978263953965638860725501688⟩ = true := by
  decide +kernel

theorem b_246_2400 : bothLoop evalE (oGrid.idx 246) (oGrid.dm 246) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 246) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3596198980057953470346951409122607444915789179072086185995752786076655338862⟩ ⟨false,
  216014391002031957482905581893446600213642995080978263953965638860725501688⟩ = true := by
  decide +kernel

theorem o_row_246 : oGrid.row evalE 246 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_246_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_246_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_246_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_246_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_246_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_246_2000).1
    (bothLoop_sound b_246_2400).1))))))

theorem n_row_246 : nGrid.row evalE 246 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_246_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_246_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_246_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_246_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_246_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_246_2000).2 (bothLoop_sound b_246_2400).2))))))

theorem b_247_0 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 247) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2044911796054123387779407764677782566489136734318466970566200519970919675368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_247_400 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 247) oGrid.kl oGrid.kr 400 400 ⟨false,
  2044911796054123387779407764677782566489136734318466970566200519970919675368⟩ ⟨false, 0⟩ ⟨false,
  3302586919851156651183834256977513148321524442145749770409743688700709635458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_247_800 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 247) oGrid.kl oGrid.kr 400 800 ⟨false,
  3302586919851156651183834256977513148321524442145749770409743688700709635458⟩ ⟨false, 0⟩ ⟨false,
  3746552146836004919249047471676512685729637660069243681589352771007958265760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_247_1200 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 247) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3746552146836004919249047471676512685729637660069243681589352771007958265760⟩ ⟨false, 0⟩ ⟨false,
  3758976450575915770412426164733909785476709185523297203177589265517451624122⟩ ⟨false,
  34569236457466055137563020431686920202012843755869353706504381516678065638⟩ = true := by
  decide +kernel

theorem b_247_1600 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 247) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3758976450575915770412426164733909785476709185523297203177589265517451624122⟩ ⟨false,
  34569236457466055137563020431686920202012843755869353706504381516678065638⟩ ⟨false,
  3601296577813640011293936815966039398105905583357908605450332915854972914608⟩ ⟨false,
  192629391350375412430410349307819883983782174857732267900091472827303595546⟩ = true := by
  decide +kernel

theorem b_247_2000 : bothSeg evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 247) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3601296577813640011293936815966039398105905583357908605450332915854972914608⟩ ⟨false,
  192629391350375412430410349307819883983782174857732267900091472827303595546⟩ ⟨false,
  3579937836768935255641203569129106685913920560801918839051746386855283196976⟩ ⟨false,
  215824359843265949684118453686629809829425682910196864401749480684317141518⟩ = true := by
  decide +kernel

theorem b_247_2400 : bothLoop evalE (oGrid.idx 247) (oGrid.dm 247) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 247) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3579937836768935255641203569129106685913920560801918839051746386855283196976⟩ ⟨false,
  215824359843265949684118453686629809829425682910196864401749480684317141518⟩ = true := by
  decide +kernel

theorem o_row_247 : oGrid.row evalE 247 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_247_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_247_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_247_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_247_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_247_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_247_2000).1
    (bothLoop_sound b_247_2400).1))))))

theorem n_row_247 : nGrid.row evalE 247 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_247_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_247_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_247_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_247_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_247_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_247_2000).2 (bothLoop_sound b_247_2400).2))))))

theorem b_248_0 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 248) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2036444854526479115764473064386395347215984021285117595521660389841495177430⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_248_400 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 248) oGrid.kl oGrid.kr 400 400 ⟨false,
  2036444854526479115764473064386395347215984021285117595521660389841495177430⟩ ⟨false, 0⟩ ⟨false,
  3288799203757276493572747543291528462269614345277193502127582453382590196506⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_248_800 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 248) oGrid.kl oGrid.kr 400 800 ⟨false,
  3288799203757276493572747543291528462269614345277193502127582453382590196506⟩ ⟨false, 0⟩ ⟨false,
  3730569272550499328275411752231719078371746001621857479912038257851368222998⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_248_1200 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 248) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3730569272550499328275411752231719078371746001621857479912038257851368222998⟩ ⟨false, 0⟩ ⟨false,
  3742484878939266058837264062474873842188277792567147701204730595136243634472⟩ ⟨false,
  34608723098632844090706641277981013690054828670262362720426631303205472462⟩ = true := by
  decide +kernel

theorem b_248_1600 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 248) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3742484878939266058837264062474873842188277792567147701204730595136243634472⟩ ⟨false,
  34608723098632844090706641277981013690054828670262362720426631303205472462⟩ ⟨false,
  3584841745646780576774666979805408304347864536466106290949034280937617426160⟩ ⟨false,
  192633272868698464021037490048605792596712078142598530734794347963227061518⟩ = true := by
  decide +kernel

theorem b_248_2000 : bothSeg evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 248) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3584841745646780576774666979805408304347864536466106290949034280937617426160⟩ ⟨false,
  192633272868698464021037490048605792596712078142598530734794347963227061518⟩ ⟨false,
  3563728315699526757391136953865033989354535285760935443913184313978641332546⟩ ⟨false,
  215634248184967116397042956324056019725437929566120375050603218753291769970⟩ = true := by
  decide +kernel

theorem b_248_2400 : bothLoop evalE (oGrid.idx 248) (oGrid.dm 248) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 248) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3563728315699526757391136953865033989354535285760935443913184313978641332546⟩ ⟨false,
  215634248184967116397042956324056019725437929566120375050603218753291769970⟩ = true := by
  decide +kernel

theorem o_row_248 : oGrid.row evalE 248 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_248_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_248_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_248_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_248_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_248_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_248_2000).1
    (bothLoop_sound b_248_2400).1))))))

theorem n_row_248 : nGrid.row evalE 248 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_248_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_248_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_248_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_248_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_248_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_248_2000).2 (bothLoop_sound b_248_2400).2))))))

theorem b_249_0 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 249) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2028004612353265609408716654309884894004520924446001222473272496275912062654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_249_400 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 249) oGrid.kl oGrid.kr 400 400 ⟨false,
  2028004612353265609408716654309884894004520924446001222473272496275912062654⟩ ⟨false, 0⟩ ⟨false,
  3275053660296641551974108097806195798095684347325978113210829037994577309144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_249_800 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 249) oGrid.kl oGrid.kr 400 800 ⟨false,
  3275053660296641551974108097806195798095684347325978113210829037994577309144⟩ ⟨false, 0⟩ ⟨false,
  3714634593813637062386067380724851882669315643051108780466291814101553962794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_249_1200 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 249) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3714634593813637062386067380724851882669315643051108780466291814101553962794⟩ ⟨false, 0⟩ ⟨false,
  3726050162934858012127601386212274971860231312873657364212506879161556041906⟩ ⟨false,
  34642085488973812087592900730058897146385151523754550575428625159122264428⟩ = true := by
  decide +kernel

theorem b_249_1600 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 249) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3726050162934858012127601386212274971860231312873657364212506879161556041906⟩ ⟨false,
  34642085488973812087592900730058897146385151523754550575428625159122264428⟩ ⟨false,
  3568438630227311085369170925950224973176847368639470707323868399914551298562⟩ ⟨false,
  192636151738784198110260022562091099000884809172855816145268112072667165616⟩ = true := by
  decide +kernel

theorem b_249_2000 : bothSeg evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 249) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3568438630227311085369170925950224973176847368639470707323868399914551298562⟩ ⟨false,
  192636151738784198110260022562091099000884809172855816145268112072667165616⟩ ⟨false,
  3547570626943202690672176229936310559195329310266512570295743474287014946472⟩ ⟨false,
  215443893587148740855938220469511561035131352316267650842346073359852194618⟩ = true := by
  decide +kernel

theorem b_249_2400 : bothLoop evalE (oGrid.idx 249) (oGrid.dm 249) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 249) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3547570626943202690672176229936310559195329310266512570295743474287014946472⟩ ⟨false,
  215443893587148740855938220469511561035131352316267650842346073359852194618⟩ = true := by
  decide +kernel

theorem o_row_249 : oGrid.row evalE 249 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_249_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_249_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_249_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_249_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_249_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_249_2000).1
    (bothLoop_sound b_249_2400).1))))))

theorem n_row_249 : nGrid.row evalE 249 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_249_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_249_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_249_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_249_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_249_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_249_2000).2 (bothLoop_sound b_249_2400).2))))))

theorem b_250_0 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 250) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2019590954687659335330380028989534263069958678583627872273143715106795048610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_250_400 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 250) oGrid.kl oGrid.kr 400 400 ⟨false,
  2019590954687659335330380028989534263069958678583627872273143715106795048610⟩ ⟨false, 0⟩ ⟨false,
  3261350112780584974250972852425838257635562767331571971106163410081566309210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_250_800 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 250) oGrid.kl oGrid.kr 400 800 ⟨false,
  3261350112780584974250972852425838257635562767331571971106163410081566309210⟩ ⟨false, 0⟩ ⟨false,
  3698747939924588766378711192052335040652764132593621680616785149948509904810⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_250_1200 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 250) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3698747939924588766378711192052335040652764132593621680616785149948509904810⟩ ⟨false, 0⟩ ⟨false,
  3709672033870097086618773895567240520723512372479762828643681658935700991120⟩ ⟨false,
  34669437632387484882480656963426017330308226591154290271548508506242293208⟩ = true := by
  decide +kernel

theorem b_250_1600 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 250) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3709672033870097086618773895567240520723512372479762828643681658935700991120⟩ ⟨false,
  34669437632387484882480656963426017330308226591154290271548508506242293208⟩ ⟨false,
  3552086877821299392008195800495786593374009631127304960247482036289695556286⟩ ⟨false,
  192638227722370113809141771934806939543974487620049750822836352132496119678⟩ = true := by
  decide +kernel

theorem b_250_2000 : bothSeg evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 250) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3552086877821299392008195800495786593374009631127304960247482036289695556286⟩ ⟨false,
  192638227722370113809141771934806939543974487620049750822836352132496119678⟩ ⟨false,
  3531464375422290947602474760452282503422172962697181953810254213456049684696⟩ ⟨false,
  215254531862955067656736362619172091580590892044680404524490363276237968734⟩ = true := by
  decide +kernel

theorem b_250_2400 : bothLoop evalE (oGrid.idx 250) (oGrid.dm 250) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 250) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3531464375422290947602474760452282503422172962697181953810254213456049684696⟩ ⟨false,
  215254531862955067656736362619172091580590892044680404524490363276237968734⟩ = true := by
  decide +kernel

theorem o_row_250 : oGrid.row evalE 250 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_250_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_250_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_250_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_250_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_250_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_250_2000).1
    (bothLoop_sound b_250_2400).1))))))

theorem n_row_250 : nGrid.row evalE 250 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_250_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_250_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_250_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_250_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_250_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_250_2000).2 (bothLoop_sound b_250_2400).2))))))

theorem b_251_0 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 251) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2011203824490783423809169064449970103231430945764423687111846827444966876434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_251_400 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 251) oGrid.kl oGrid.kr 400 400 ⟨false,
  2011203824490783423809169064449970103231430945764423687111846827444966876434⟩ ⟨false, 0⟩ ⟨false,
  3247688481199548762081272451748625414802659509663480030965676687340282962324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_251_800 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 251) oGrid.kl oGrid.kr 400 800 ⟨false,
  3247688481199548762081272451748625414802659509663480030965676687340282962324⟩ ⟨false, 0⟩ ⟨false,
  3682909233547087896924008852538178513362404113474023601114462653336215320234⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_251_1200 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 251) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3682909233547087896924008852538178513362404113474023601114462653336215320234⟩ ⟨false, 0⟩ ⟨false,
  3693350249141882262025222044269799818103044843155498958204702622846729918822⟩ ⟨false,
  34690765788582268278003335651318106361469372249323655928383736652665099880⟩ = true := by
  decide +kernel

theorem b_251_1600 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 251) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3693350249141882262025222044269799818103044843155498958204702622846729918822⟩ ⟨false,
  34690765788582268278003335651318106361469372249323655928383736652665099880⟩ ⟨false,
  3535786345587660463246380930197859868900270074997062713244432024569580043568⟩ ⟨false,
  192639388044655144805634054999151397239338555165207574419855975195035143456⟩ = true := by
  decide +kernel

theorem b_251_2000 : bothSeg evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 251) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3535786345587660463246380930197859868900270074997062713244432024569580043568⟩ ⟨false,
  192639388044655144805634054999151397239338555165207574419855975195035143456⟩ ⟨false,
  3515409418217857465761738666398898010154705716007705509581532442966737577924⟩ ⟨false,
  215064882379862360615352453519149864833870654167744244178990997941057240458⟩ = true := by
  decide +kernel

theorem b_251_2400 : bothLoop evalE (oGrid.idx 251) (oGrid.dm 251) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 251) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3515409418217857465761738666398898010154705716007705509581532442966737577924⟩ ⟨false,
  215064882379862360615352453519149864833870654167744244178990997941057240458⟩ = true := by
  decide +kernel

theorem o_row_251 : oGrid.row evalE 251 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_251_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_251_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_251_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_251_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_251_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_251_2000).1
    (bothLoop_sound b_251_2400).1))))))

theorem n_row_251 : nGrid.row evalE 251 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_251_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_251_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_251_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_251_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_251_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_251_2000).2 (bothLoop_sound b_251_2400).2))))))

end SandierSerfaty.CertData.Box
