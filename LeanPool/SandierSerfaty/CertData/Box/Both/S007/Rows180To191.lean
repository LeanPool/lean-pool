/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 180–191

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_180_0 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 180) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2676792177578746505022865315680572461603399228438732584579123438481970439044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_180_400 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 180) oGrid.kl oGrid.kr 400 400 ⟨false,
  2676792177578746505022865315680572461603399228438732584579123438481970439044⟩ ⟨false, 0⟩ ⟨false,
  4327709489760052883356998328019696550539387210757393540319270997965090302892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_180_800 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 180) oGrid.kl oGrid.kr 400 800 ⟨false,
  4327709489760052883356998328019696550539387210757393540319270997965090302892⟩ ⟨false, 0⟩ ⟨false,
  4932736786635324815603537808935949922777037710546167502931081266513538099160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_180_1200 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 180) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4932736786635324815603537808935949922777037710546167502931081266513538099160⟩ ⟨false, 0⟩ ⟨false,
  4998685680854364650773614054189548216680429127693756511473221798835684405638⟩ ⟨false,
  18266557904704713582400317309426117120503373782843773827079138684245081480⟩ = true := by
  decide +kernel

theorem b_180_1600 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 180) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4998685680854364650773614054189548216680429127693756511473221798835684405638⟩ ⟨false,
  18266557904704713582400317309426117120503373782843773827079138684245081480⟩ ⟨false,
  4826843427343494389441997149633984444870533678133680329367459989540734008104⟩ ⟨false,
  190425038307156035224763726984678391166176421058689387311276930847728707850⟩ = true := by
  decide +kernel

theorem b_180_2000 : bothSeg evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 180) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4826843427343494389441997149633984444870533678133680329367459989540734008104⟩ ⟨false,
  190425038307156035224763726984678391166176421058689387311276930847728707850⟩ ⟨false,
  4789548299060121421758969602723485387438208849765693390378298387972590401392⟩ ⟨false,
  228551785970853345547922889251335022413063868615088889788005662573842445770⟩ = true := by
  decide +kernel

theorem b_180_2400 : bothLoop evalE (oGrid.idx 180) (oGrid.dm 180) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 180) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4789548299060121421758969602723485387438208849765693390378298387972590401392⟩ ⟨false,
  228551785970853345547922889251335022413063868615088889788005662573842445770⟩ = true := by
  decide +kernel

theorem o_row_180 : oGrid.row evalE 180 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_180_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_180_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_180_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_180_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_180_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_180_2000).1
    (bothLoop_sound b_180_2400).1))))))

theorem n_row_180 : nGrid.row evalE 180 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_180_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_180_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_180_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_180_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_180_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_180_2000).2 (bothLoop_sound b_180_2400).2))))))

theorem b_181_0 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 181) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2666368813528135697370571568200701471789155038030037249920409410864080526156⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_181_400 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 181) oGrid.kl oGrid.kr 400 400 ⟨false,
  2666368813528135697370571568200701471789155038030037249920409410864080526156⟩ ⟨false, 0⟩ ⟨false,
  4310862184438058687083803486183524836520240541648297179171943702499821985368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_181_800 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 181) oGrid.kl oGrid.kr 400 800 ⟨false,
  4310862184438058687083803486183524836520240541648297179171943702499821985368⟩ ⟨false, 0⟩ ⟨false,
  4913279851036199859373213244861882552342024812641452943664127256207031967232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_181_1200 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 181) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4913279851036199859373213244861882552342024812641452943664127256207031967232⟩ ⟨false, 0⟩ ⟨false,
  4978217994597356983913221021036160308249135424226051712245206906676730081410⟩ ⟨false,
  18637348692735695517554902741645212016744619002363382057492598885759546474⟩ = true := by
  decide +kernel

theorem b_181_1600 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 181) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4978217994597356983913221021036160308249135424226051712245206906676730081410⟩ ⟨false,
  18637348692735695517554902741645212016744619002363382057492598885759546474⟩ ⟨false,
  4806683624508989774678528430120748620917684202962498690098272859652167778436⟩ ⟨false,
  190488741772512041555378552862228217916990302811259407868697267006275315422⟩ = true := by
  decide +kernel

theorem b_181_2000 : bothSeg evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 181) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4806683624508989774678528430120748620917684202962498690098272859652167778436⟩ ⟨false,
  190488741772512041555378552862228217916990302811259407868697267006275315422⟩ ⟨false,
  4769625993396635562779061297862060775247412968190947615091995653559075990612⟩ ⟨false,
  228379810286200010034864615100589508497745393486257332412131355237747480154⟩ = true := by
  decide +kernel

theorem b_181_2400 : bothLoop evalE (oGrid.idx 181) (oGrid.dm 181) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 181) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4769625993396635562779061297862060775247412968190947615091995653559075990612⟩ ⟨false,
  228379810286200010034864615100589508497745393486257332412131355237747480154⟩ = true := by
  decide +kernel

theorem o_row_181 : oGrid.row evalE 181 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_181_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_181_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_181_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_181_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_181_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_181_2000).1
    (bothLoop_sound b_181_2400).1))))))

theorem n_row_181 : nGrid.row evalE 181 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_181_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_181_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_181_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_181_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_181_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_181_2000).2 (bothLoop_sound b_181_2400).2))))))

theorem b_182_0 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 182) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2655977295308594887440175769716626851857931773446199407792375124110782896212⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_182_400 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 182) oGrid.kl oGrid.kr 400 400 ⟨false,
  2655977295308594887440175769716626851857931773446199407792375124110782896212⟩ ⟨false, 0⟩ ⟨false,
  4294064188795862333688070776999011577404291569280453450731288604481228554418⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_182_800 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 182) oGrid.kl oGrid.kr 400 800 ⟨false,
  4294064188795862333688070776999011577404291569280453450731288604481228554418⟩ ⟨false, 0⟩ ⟨false,
  4893878534715378131104244209785763963869893526704220964063504433643015559262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_182_1200 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 182) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4893878534715378131104244209785763963869893526704220964063504433643015559262⟩ ⟨false, 0⟩ ⟨false,
  4957808816871269816070532336801576857954178052831228418415320445124812802126⟩ ⟨false,
  19007827113171648505975193243396576659810325916317787724261979126983003642⟩ = true := by
  decide +kernel

theorem b_182_1600 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 182) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4957808816871269816070532336801576857954178052831228418415320445124812802126⟩ ⟨false,
  19007827113171648505975193243396576659810325916317787724261979126983003642⟩ ⟨false,
  4786583087879144940990588845189868121214359162631034875581079267942778403858⟩ ⟨false,
  190551741034453451146813853728800069570333902169336811793870228378070466050⟩ = true := by
  decide +kernel

theorem b_182_2000 : bothSeg evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 182) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4786583087879144940990588845189868121214359162631034875581079267942778403858⟩ ⟨false,
  190551741034453451146813853728800069570333902169336811793870228378070466050⟩ ⟨false,
  4749762493943352510227058274894718406807863690100709462854138888035142283428⟩ ⟨false,
  228207518249391399858365516729797881476487838893185845892378812788167183114⟩ = true := by
  decide +kernel

theorem b_182_2400 : bothLoop evalE (oGrid.idx 182) (oGrid.dm 182) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 182) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4749762493943352510227058274894718406807863690100709462854138888035142283428⟩ ⟨false,
  228207518249391399858365516729797881476487838893185845892378812788167183114⟩ = true := by
  decide +kernel

theorem o_row_182 : oGrid.row evalE 182 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_182_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_182_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_182_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_182_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_182_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_182_2000).1
    (bothLoop_sound b_182_2400).1))))))

theorem n_row_182 : nGrid.row evalE 182 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_182_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_182_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_182_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_182_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_182_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_182_2000).2 (bothLoop_sound b_182_2400).2))))))

theorem b_183_0 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 183) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2645617504481887759719395311000713140258722014562062159382150578182015747988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_183_400 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 183) oGrid.kl oGrid.kr 400 400 ⟨false,
  2645617504481887759719395311000713140258722014562062159382150578182015747988⟩ ⟨false, 0⟩ ⟨false,
  4277315353711491374247381134898222577926145458875841919199001220121768778492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_183_800 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 183) oGrid.kl oGrid.kr 400 800 ⟨false,
  4277315353711491374247381134898222577926145458875841919199001220121768778492⟩ ⟨false, 0⟩ ⟨false,
  4874532686333428691976200221106696198755018940122068138316831253061617799338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_183_1200 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 183) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4874532686333428691976200221106696198755018940122068138316831253061617799338⟩ ⟨false, 0⟩ ⟨false,
  4937458180131195158777614798477726828703587320598203109574727784182052430946⟩ ⟨false,
  19377797508010428007996700215629256625539363544093668609519863147304992938⟩ = true := by
  decide +kernel

theorem b_183_1600 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 183) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4937458180131195158777614798477726828703587320598203109574727784182052430946⟩ ⟨false,
  19377797508010428007996700215629256625539363544093668609519863147304992938⟩ ⟨false,
  4766541612761641272072139922764454362370365715956681679255083414331987313512⟩ ⟨false,
  190613508115807691842102350334721136048906908640310237564447513646741791484⟩ = true := by
  decide +kernel

theorem b_183_2000 : bothSeg evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 183) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4766541612761641272072139922764454362370365715956681679255083414331987313512⟩ ⟨false,
  190613508115807691842102350334721136048906908640310237564447513646741791484⟩ ⟨false,
  4729957644660315521198929394409530233674556736098545333605128927332097787820⟩ ⟨false,
  228034481100414087617665748355508126135733565750547619308178528885297276386⟩ = true := by
  decide +kernel

theorem b_183_2400 : bothLoop evalE (oGrid.idx 183) (oGrid.dm 183) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 183) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4729957644660315521198929394409530233674556736098545333605128927332097787820⟩ ⟨false,
  228034481100414087617665748355508126135733565750547619308178528885297276386⟩ = true := by
  decide +kernel

theorem o_row_183 : oGrid.row evalE 183 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_183_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_183_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_183_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_183_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_183_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_183_2000).1
    (bothLoop_sound b_183_2400).1))))))

theorem n_row_183 : nGrid.row evalE 183 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_183_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_183_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_183_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_183_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_183_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_183_2000).2 (bothLoop_sound b_183_2400).2))))))

theorem b_184_0 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 184) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2635289315063939279086043513038490755679176662321603100301440070959390379772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_184_400 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 184) oGrid.kl oGrid.kr 400 400 ⟨false,
  2635289315063939279086043513038490755679176662321603100301440070959390379772⟩ ⟨false, 0⟩ ⟨false,
  4260615512553461399279330785508820051735972214936749568882912787584569219344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_184_800 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 184) oGrid.kl oGrid.kr 400 800 ⟨false,
  4260615512553461399279330785508820051735972214936749568882912787584569219344⟩ ⟨false, 0⟩ ⟨false,
  4855242152475374185133244100919598710279389815447992108507415860477606307952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_184_1200 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 184) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4855242152475374185133244100919598710279389815447992108507415860477606307952⟩ ⟨false, 0⟩ ⟨false,
  4917166117614454670697136760765691698651506154624385950274216395862480039534⟩ ⟨false,
  19747077446681642006670553034986867347939090989519225302274191198673263626⟩ = true := by
  decide +kernel

theorem b_184_1600 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 184) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4917166117614454670697136760765691698651506154624385950274216395862480039534⟩ ⟨false,
  19747077446681642006670553034986867347939090989519225302274191198673263626⟩ ⟨false,
  4746559099097690800416306432850833401953749511414140379828483104725720110834⟩ ⟨false,
  190674203525033935155705214945363504460973157915140542320931438254612566776⟩ = true := by
  decide +kernel

theorem b_184_2000 : bothSeg evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 184) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4746559099097690800416306432850833401953749511414140379828483104725720110834⟩ ⟨false,
  190674203525033935155705214945363504460973157915140542320931438254612566776⟩ ⟨false,
  4710211387923942416872832545145478977437824927651615016615398621054849938588⟩ ⟨false,
  227860612681610313344975343996887913623630920147521740117913862731761872416⟩ = true := by
  decide +kernel

theorem b_184_2400 : bothLoop evalE (oGrid.idx 184) (oGrid.dm 184) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 184) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4710211387923942416872832545145478977437824927651615016615398621054849938588⟩ ⟨false,
  227860612681610313344975343996887913623630920147521740117913862731761872416⟩ = true := by
  decide +kernel

theorem o_row_184 : oGrid.row evalE 184 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_184_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_184_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_184_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_184_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_184_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_184_2000).1
    (bothLoop_sound b_184_2400).1))))))

theorem n_row_184 : nGrid.row evalE 184 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_184_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_184_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_184_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_184_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_184_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_184_2000).2 (bothLoop_sound b_184_2400).2))))))

theorem b_185_0 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 185) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2624992723789210241988724573829659095406548520209225379157114521366242752796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_185_400 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 185) oGrid.kl oGrid.kr 400 400 ⟨false,
  2624992723789210241988724573829659095406548520209225379157114521366242752796⟩ ⟨false, 0⟩ ⟨false,
  4243964724499853585924588825755759424529918716291383753483282263717656327214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_185_800 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 185) oGrid.kl oGrid.kr 400 800 ⟨false,
  4243964724499853585924588825755759424529918716291383753483282263717656327214⟩ ⟨false, 0⟩ ⟨false,
  4836006958220040822150278119408167345096406195312151177860115432525933030460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_185_1200 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 185) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4836006958220040822150278119408167345096406195312151177860115432525933030460⟩ ⟨false, 0⟩ ⟨false,
  4896932868460614694469708688490853156581165660595522922633593817433026120156⟩ ⟨false,
  20115432611151971117571466311507607789331010250708250792255216811824761832⟩ = true := by
  decide +kernel

theorem b_185_1600 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 185) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4896932868460614694469708688490853156581165660595522922633593817433026120156⟩ ⟨false,
  20115432611151971117571466311507607789331010250708250792255216811824761832⟩ ⟨false,
  4726635308502165388780511942323759470555399869955030551902378060617090661300⟩ ⟨false,
  190733948897158610456567762734866514501054402466052529671126074980202854112⟩ = true := by
  decide +kernel

theorem b_185_2000 : bothSeg evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 185) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4726635308502165388780511942323759470555399869955030551902378060617090661300⟩ ⟨false,
  190733948897158610456567762734866514501054402466052529671126074980202854112⟩ ⟨false,
  4690523496165149012715964019676053544412811722136927695377283028941104845700⟩ ⟨false,
  227686408238075694287983585994856206309023821664009387286099028308804634142⟩ = true := by
  decide +kernel

theorem b_185_2400 : bothLoop evalE (oGrid.idx 185) (oGrid.dm 185) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 185) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4690523496165149012715964019676053544412811722136927695377283028941104845700⟩ ⟨false,
  227686408238075694287983585994856206309023821664009387286099028308804634142⟩ = true := by
  decide +kernel

theorem o_row_185 : oGrid.row evalE 185 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_185_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_185_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_185_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_185_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_185_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_185_2000).1
    (bothLoop_sound b_185_2400).1))))))

theorem n_row_185 : nGrid.row evalE 185 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_185_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_185_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_185_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_185_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_185_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_185_2000).2 (bothLoop_sound b_185_2400).2))))))

theorem b_186_0 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 186) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2614727583694461927550678055016700292275158340150556560650345911517218624604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_186_400 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 186) oGrid.kl oGrid.kr 400 400 ⟨false,
  2614727583694461927550678055016700292275158340150556560650345911517218624604⟩ ⟨false, 0⟩ ⟨false,
  4227362667827595212688786179166864626113240184143689011257171385468691305286⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_186_800 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 186) oGrid.kl oGrid.kr 400 800 ⟨false,
  4227362667827595212688786179166864626113240184143689011257171385468691305286⟩ ⟨false, 0⟩ ⟨false,
  4816826800325244027056450534914892675007586326368434531278045026444830636970⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_186_1200 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 186) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4816826800325244027056450534914892675007586326368434531278045026444830636970⟩ ⟨false, 0⟩ ⟨false,
  4876758338939497933519376899941815814449527436395261162069324916166125419628⟩ ⟨false,
  20482794026888236098699424017507260257455728089444998812913822496608466816⟩ = true := by
  decide +kernel

theorem b_186_1600 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 186) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4876758338939497933519376899941815814449527436395261162069324916166125419628⟩ ⟨false,
  20482794026888236098699424017507260257455728089444998812913822496608466816⟩ ⟨false,
  4706770362113536416871884270667082072131575808576252309030092378890823212214⟩ ⟨false,
  190792449936472111822236659935276752663698491946028422868961070793609416888⟩ = true := by
  decide +kernel

theorem b_186_2000 : bothSeg evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 186) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4706770362113536416871884270667082072131575808576252309030092378890823212214⟩ ⟨false,
  190792449936472111822236659935276752663698491946028422868961070793609416888⟩ ⟨false,
  4670894128476825136727825941276254399115158454557673490589391895735196924110⟩ ⟨false,
  227511035548375036193670422639477904954236650294634515063775196184716763500⟩ = true := by
  decide +kernel

theorem b_186_2400 : bothLoop evalE (oGrid.idx 186) (oGrid.dm 186) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 186) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4670894128476825136727825941276254399115158454557673490589391895735196924110⟩ ⟨false,
  227511035548375036193670422639477904954236650294634515063775196184716763500⟩ = true := by
  decide +kernel

theorem o_row_186 : oGrid.row evalE 186 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_186_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_186_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_186_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_186_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_186_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_186_2000).1
    (bothLoop_sound b_186_2400).1))))))

theorem n_row_186 : nGrid.row evalE 186 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_186_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_186_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_186_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_186_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_186_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_186_2000).2 (bothLoop_sound b_186_2400).2))))))

theorem b_187_0 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 187) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2604493825263266916823343041841118399282701202594700061001377857052842439068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_187_400 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 187) oGrid.kl oGrid.kr 400 400 ⟨false,
  2604493825263266916823343041841118399282701202594700061001377857052842439068⟩ ⟨false, 0⟩ ⟨false,
  4210809332844997084862691749564807405422235873654044361823776731390790263372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_187_800 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 187) oGrid.kl oGrid.kr 400 800 ⟨false,
  4210809332844997084862691749564807405422235873654044361823776731390790263372⟩ ⟨false, 0⟩ ⟨false,
  4797701668189963628024563597421810419957938414787853835528793555596615156900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_187_1200 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 187) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4797701668189963628024563597421810419957938414787853835528793555596615156900⟩ ⟨false, 0⟩ ⟨false,
  4856642672636466657480014908387278981753890226209198629511307725957448469380⟩ ⟨false,
  20848845203848005796436383782634313090486558986118183619519572508511673370⟩ = true := by
  decide +kernel

theorem b_187_1600 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 187) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4856642672636466657480014908387278981753890226209198629511307725957448469380⟩ ⟨false,
  20848845203848005796436383782634313090486558986118183619519572508511673370⟩ ⟨false,
  4686963755493186958873969290612345555350004410591589415497026423857863876448⟩ ⟨false,
  190850060811441481314599560172694928129516658635193331879700256062395849298⟩ = true := by
  decide +kernel

theorem b_187_2000 : bothSeg evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 187) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4686963755493186958873969290612345555350004410591589415497026423857863876448⟩ ⟨false,
  190850060811441481314599560172694928129516658635193331879700256062395849298⟩ ⟨false,
  4651322800441101924483119442915945268802706505504353906601129465270708178038⟩ ⟨false,
  227335248048375025472207632980914496719543147907963331521046167772567837640⟩ = true := by
  decide +kernel

theorem b_187_2400 : bothLoop evalE (oGrid.idx 187) (oGrid.dm 187) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 187) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4651322800441101924483119442915945268802706505504353906601129465270708178038⟩ ⟨false,
  227335248048375025472207632980914496719543147907963331521046167772567837640⟩ = true := by
  decide +kernel

theorem o_row_187 : oGrid.row evalE 187 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_187_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_187_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_187_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_187_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_187_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_187_2000).1
    (bothLoop_sound b_187_2400).1))))))

theorem n_row_187 : nGrid.row evalE 187 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_187_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_187_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_187_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_187_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_187_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_187_2000).2 (bothLoop_sound b_187_2400).2))))))

theorem b_188_0 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 188) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2594291397568333858085676891013130794527494183949404948951444750211128608528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_188_400 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 188) oGrid.kl oGrid.kr 400 400 ⟨false,
  2594291397568333858085676891013130794527494183949404948951444750211128608528⟩ ⟨false, 0⟩ ⟨false,
  4194304581618282942353736187019310446571397530091056927648568096805177364948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_188_800 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 188) oGrid.kl oGrid.kr 400 800 ⟨false,
  4194304581618282942353736187019310446571397530091056927648568096805177364948⟩ ⟨false, 0⟩ ⟨false,
  4778631408587426508773298824951276999623010665291363812021424769980569730614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_188_1200 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 188) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4778631408587426508773298824951276999623010665291363812021424769980569730614⟩ ⟨false, 0⟩ ⟨false,
  4836585955623881212925070213461476093410494700804303903637235540830448138388⟩ ⟨false,
  21213379808858199601205523250295703495386217710602140791867883563448825458⟩ = true := by
  decide +kernel

theorem b_188_1600 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 188) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4836585955623881212925070213461476093410494700804303903637235540830448138388⟩ ⟨false,
  21213379808858199601205523250295703495386217710602140791867883563448825458⟩ ⟨false,
  4667215677554798749329357941710043422429701195130644647855707794915827791776⟩ ⟨false,
  190906555486101886495741288771941267650832824848908605728126345106155753618⟩ = true := by
  decide +kernel

theorem b_188_2000 : bothSeg evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 188) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4667215677554798749329357941710043422429701195130644647855707794915827791776⟩ ⟨false,
  190906555486101886495741288771941267650832824848908605728126345106155753618⟩ ⟨false,
  4631809735602180283000259410166505567066214163259661687941920884414997957138⟩ ⟨false,
  227158560469255374951851395573223085673943277630729317155669689622967941862⟩ = true := by
  decide +kernel

theorem b_188_2400 : bothLoop evalE (oGrid.idx 188) (oGrid.dm 188) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 188) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4631809735602180283000259410166505567066214163259661687941920884414997957138⟩ ⟨false,
  227158560469255374951851395573223085673943277630729317155669689622967941862⟩ = true := by
  decide +kernel

theorem o_row_188 : oGrid.row evalE 188 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_188_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_188_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_188_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_188_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_188_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_188_2000).1
    (bothLoop_sound b_188_2400).1))))))

theorem n_row_188 : nGrid.row evalE 188 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_188_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_188_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_188_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_188_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_188_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_188_2000).2 (bothLoop_sound b_188_2400).2))))))

theorem b_189_0 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 189) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2584120207259002704237190827317050671548381645124570562793701768397070060452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_189_400 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 189) oGrid.kl oGrid.kr 400 400 ⟨false,
  2584120207259002704237190827317050671548381645124570562793701768397070060452⟩ ⟨false, 0⟩ ⟨false,
  4177848364941892965006998167672748295000093437503573430147576833463613523066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_189_800 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 189) oGrid.kl oGrid.kr 400 800 ⟨false,
  4177848364941892965006998167672748295000093437503573430147576833463613523066⟩ ⟨false, 0⟩ ⟨false,
  4759615975146630529036783503076355296356046263575338469956257316589925653834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_189_1200 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 189) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4759615975146630529036783503076355296356046263575338469956257316589925653834⟩ ⟨false, 0⟩ ⟨false,
  4816588297854889785376176522795725621857830554122062641456025851071665506520⟩ ⟨false,
  21576250921738275069885942242076818226002951513866663039475665778335912574⟩ = true := by
  decide +kernel

theorem b_189_1600 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 189) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4816588297854889785376176522795725621857830554122062641456025851071665506520⟩ ⟨false,
  21576250921738275069885942242076818226002951513866663039475665778335912574⟩ ⟨false,
  4647525987122199121389487857954619859217511321158381374691998839402921322538⟩ ⟨false,
  190962456088086478238854261172077495918824004577364431788877426598236899184⟩ = true := by
  decide +kernel

theorem b_189_2000 : bothSeg evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 189) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4647525987122199121389487857954619859217511321158381374691998839402921322538⟩ ⟨false,
  190962456088086478238854261172077495918824004577364431788877426598236899184⟩ ⟨false,
  4612354807456055287847067619723913020320856094465921294240894228426597066730⟩ ⟨false,
  226981390302458918137491901594821932408099368531663339126977461752977988776⟩ = true := by
  decide +kernel

theorem b_189_2400 : bothLoop evalE (oGrid.idx 189) (oGrid.dm 189) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 189) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4612354807456055287847067619723913020320856094465921294240894228426597066730⟩ ⟨false,
  226981390302458918137491901594821932408099368531663339126977461752977988776⟩ = true := by
  decide +kernel

theorem o_row_189 : oGrid.row evalE 189 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_189_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_189_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_189_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_189_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_189_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_189_2000).1
    (bothLoop_sound b_189_2400).1))))))

theorem n_row_189 : nGrid.row evalE 189 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_189_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_189_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_189_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_189_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_189_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_189_2000).2 (bothLoop_sound b_189_2400).2))))))

theorem b_190_0 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 190) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2573980141209471181709968709250840878033433449190106612841137134218217167246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_190_400 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 190) oGrid.kl oGrid.kr 400 400 ⟨false,
  2573980141209471181709968709250840878033433449190106612841137134218217167246⟩ ⟨false, 0⟩ ⟨false,
  4161440493270670069807988208314336776667670372878801331180785385339202955328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_190_800 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 190) oGrid.kl oGrid.kr 400 800 ⟨false,
  4161440493270670069807988208314336776667670372878801331180785385339202955328⟩ ⟨false, 0⟩ ⟨false,
  4740655179906377847058335159725385542194848978302672947740872383448629525068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_190_1200 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 190) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4740655179906377847058335159725385542194848978302672947740872383448629525068⟩ ⟨false, 0⟩ ⟨false,
  4796649769837025672344819171544716141076388853493857549343471310759178675418⟩ ⟨false,
  21937176975843613260018753862061740450379625227707754510091337960026229548⟩ = true := by
  decide +kernel

theorem b_190_1600 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 190) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4796649769837025672344819171544716141076388853493857549343471310759178675418⟩ ⟨false,
  21937176975843613260018753862061740450379625227707754510091337960026229548⟩ ⟨false,
  4627894454457963284818466707065702399942368354684252907382213351808338253516⟩ ⟨false,
  191017540845509261026329453822773029165936232327401725293242806443677371470⟩ = true := by
  decide +kernel

theorem b_190_2000 : bothSeg evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 190) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4627894454457963284818466707065702399942368354684252907382213351808338253516⟩ ⟨false,
  191017540845509261026329453822773029165936232327401725293242806443677371470⟩ ⟨false,
  4592957836551279373848941099156126132811906483381953013131944634831549773124⟩ ⟨false,
  226803890095022602252474901565055293949511872557949393433971170250713740062⟩ = true := by
  decide +kernel

theorem b_190_2400 : bothLoop evalE (oGrid.idx 190) (oGrid.dm 190) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 190) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4592957836551279373848941099156126132811906483381953013131944634831549773124⟩ ⟨false,
  226803890095022602252474901565055293949511872557949393433971170250713740062⟩ = true := by
  decide +kernel

theorem o_row_190 : oGrid.row evalE 190 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_190_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_190_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_190_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_190_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_190_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_190_2000).1
    (bothLoop_sound b_190_2400).1))))))

theorem n_row_190 : nGrid.row evalE 190 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_190_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_190_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_190_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_190_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_190_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_190_2000).2 (bothLoop_sound b_190_2400).2))))))

theorem b_191_0 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 191) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2563871134761799231268884131741410354716556156384726395019942946378128512464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_191_400 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 191) oGrid.kl oGrid.kr 400 400 ⟨false,
  2563871134761799231268884131741410354716556156384726395019942946378128512464⟩ ⟨false, 0⟩ ⟨false,
  4145080856920327427891193091885639706186248699435394125987418749823110582298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_191_800 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 191) oGrid.kl oGrid.kr 400 800 ⟨false,
  4145080856920327427891193091885639706186248699435394125987418749823110582298⟩ ⟨false, 0⟩ ⟨false,
  4721748891289223642541065654738850539978128877552077172699745744028578303268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_191_1200 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 191) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4721748891289223642541065654738850539978128877552077172699745744028578303268⟩ ⟨false, 0⟩ ⟨false,
  4776770375420578187756372293959342001630708031758409594529243209706761741812⟩ ⟨false,
  22296049123013096392959546105967663855735083055559724205600610479206190798⟩ = true := by
  decide +kernel

theorem b_191_1600 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 191) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4776770375420578187756372293959342001630708031758409594529243209706761741812⟩ ⟨false,
  22296049123013096392959546105967663855735083055559724205600610479206190798⟩ ⟨false,
  4608320982535980570388932920131238865128959091041902165660224061382351991796⟩ ⟨false,
  191071486140257234167378455115471713764244501398507247599602808074235753148⟩ = true := by
  decide +kernel

theorem b_191_2000 : bothSeg evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 191) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4608320982535980570388932920131238865128959091041902165660224061382351991796⟩ ⟨false,
  191071486140257234167378455115471713764244501398507247599602808074235753148⟩ ⟨false,
  4573618712497106959571381697328633021510756388577662497949994014858907973692⟩ ⟨false,
  226625193994131959778786613391618315014917121572948843028568485662744497496⟩ = true := by
  decide +kernel

theorem b_191_2400 : bothLoop evalE (oGrid.idx 191) (oGrid.dm 191) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 191) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4573618712497106959571381697328633021510756388577662497949994014858907973692⟩ ⟨false,
  226625193994131959778786613391618315014917121572948843028568485662744497496⟩ = true := by
  decide +kernel

theorem o_row_191 : oGrid.row evalE 191 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_191_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_191_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_191_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_191_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_191_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_191_2000).1
    (bothLoop_sound b_191_2400).1))))))

theorem n_row_191 : nGrid.row evalE 191 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_191_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_191_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_191_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_191_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_191_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_191_2000).2 (bothLoop_sound b_191_2400).2))))))

end SandierSerfaty.CertData.Box
