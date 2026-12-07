/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 384–395

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_384_0 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 384) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1106653518655820955335470961150435576070760442957817408752977699822077584954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_384_400 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 384) oGrid.kl oGrid.kr 400 400 ⟨false,
  1106653518655820955335470961150435576070760442957817408752977699822077584954⟩ ⟨false, 0⟩ ⟨false,
  1767435636508300544507123243471729717406378745275466398426327249395949745606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_384_800 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 384) oGrid.kl oGrid.kr 400 800 ⟨false,
  1767435636508300544507123243471729717406378745275466398426327249395949745606⟩ ⟨false, 0⟩ ⟨false,
  1964265460837267401757801110472881588420646801529949315697484167489196920784⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_384_1200 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 384) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1964265460837267401757801110472881588420646801529949315697484167489196920784⟩ ⟨false, 0⟩ ⟨false,
  1919721471701526434441189970257225478293551733717197189841534618996762480188⟩ ⟨false,
  50305352628348251477955877219217906372038989120786753159367384849750099624⟩ = true := by
  decide +kernel

theorem b_384_1600 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 384) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1919721471701526434441189970257225478293551733717197189841534618996762480188⟩ ⟨false,
  50305352628348251477955877219217906372038989120786753159367384849750099624⟩ ⟨false,
  1783131434045195646627842412360112728433001078374851702636660188388901973994⟩ ⟨false,
  186895390284679039291303435116330656232589644463132240364241815457610605818⟩ = true := by
  decide +kernel

theorem b_384_2000 : bothSeg evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 384) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1783131434045195646627842412360112728433001078374851702636660188388901973994⟩ ⟨false,
  186895390284679039291303435116330656232589644463132240364241815457610605818⟩ ⟨false,
  1783712609626008856382584030588703940088563139625192847299536997604728718580⟩ ⟨false,
  193929318302727078992807312994263207539270705519214181520319962922370543102⟩ = true := by
  decide +kernel

theorem b_384_2400 : bothLoop evalE (oGrid.idx 384) (oGrid.dm 384) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 384) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1783712609626008856382584030588703940088563139625192847299536997604728718580⟩ ⟨false,
  193929318302727078992807312994263207539270705519214181520319962922370543102⟩ = true := by
  decide +kernel

theorem o_row_384 : oGrid.row evalE 384 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_384_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_384_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_384_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_384_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_384_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_384_2000).1
    (bothLoop_sound b_384_2400).1))))))

theorem n_row_384 : nGrid.row evalE 384 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_384_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_384_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_384_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_384_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_384_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_384_2000).2 (bothLoop_sound b_384_2400).2))))))

theorem b_385_0 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 385) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1101262677769142085817975532326023866119359578806094108273852790524767941916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_385_400 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 385) oGrid.kl oGrid.kr 400 400 ⟨false,
  1101262677769142085817975532326023866119359578806094108273852790524767941916⟩ ⟨false, 0⟩ ⟨false,
  1758579956348482128479978733688826972674994880799819406119186141236385641974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_385_800 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 385) oGrid.kl oGrid.kr 400 800 ⟨false,
  1758579956348482128479978733688826972674994880799819406119186141236385641974⟩ ⟨false, 0⟩ ⟨false,
  1953981244856575796129908626924395483034048986196425547262803567789005142550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_385_1200 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 385) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1953981244856575796129908626924395483034048986196425547262803567789005142550⟩ ⟨false, 0⟩ ⟨false,
  1908814131462336907982079884286746971266073008258897894980449201438980523864⟩ ⟨false,
  50783470084983306883649753838824278723486200537659802804795562142744409286⟩ = true := by
  decide +kernel

theorem b_385_1600 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 385) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1908814131462336907982079884286746971266073008258897894980449201438980523864⟩ ⟨false,
  50783470084983306883649753838824278723486200537659802804795562142744409286⟩ ⟨false,
  1772782512546721821904075334544240955858364342696373896309992829951454842224⟩ ⟨false,
  186815089000598392961654303581330294131194866100183801475251933630270090926⟩ = true := by
  decide +kernel

theorem b_385_2000 : bothSeg evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 385) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1772782512546721821904075334544240955858364342696373896309992829951454842224⟩ ⟨false,
  186815089000598392961654303581330294131194866100183801475251933630270090926⟩ ⟨false,
  1773390654112703172009325029111766841566856349058103869384018779887306729456⟩ ⟨false,
  193838551601027125412920684992569229608205733930234669060850137328846863342⟩ = true := by
  decide +kernel

theorem b_385_2400 : bothLoop evalE (oGrid.idx 385) (oGrid.dm 385) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 385) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1773390654112703172009325029111766841566856349058103869384018779887306729456⟩ ⟨false,
  193838551601027125412920684992569229608205733930234669060850137328846863342⟩ = true := by
  decide +kernel

theorem o_row_385 : oGrid.row evalE 385 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_385_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_385_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_385_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_385_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_385_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_385_2000).1
    (bothLoop_sound b_385_2400).1))))))

theorem n_row_385 : nGrid.row evalE 385 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_385_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_385_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_385_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_385_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_385_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_385_2000).2 (bothLoop_sound b_385_2400).2))))))

theorem b_386_0 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 386) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1095890483122244569056404498535853175470524794849731604876190823821858623742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_386_400 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 386) oGrid.kl oGrid.kr 400 400 ⟨false,
  1095890483122244569056404498535853175470524794849731604876190823821858623742⟩ ⟨false, 0⟩ ⟨false,
  1749754621703668735615884305273661259541451108858977429875922527422715520672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_386_800 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 386) oGrid.kl oGrid.kr 400 800 ⟨false,
  1749754621703668735615884305273661259541451108858977429875922527422715520672⟩ ⟨false, 0⟩ ⟨false,
  1943732415041621530685528625500286584461418204449288383746551869769354195230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_386_1200 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 386) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1943732415041621530685528625500286584461418204449288383746551869769354195230⟩ ⟨false, 0⟩ ⟨false,
  1897941171897554677870756861816284426460664667132584037550239358682049395348⟩ ⟨false,
  51264419662756514677743304879472045120196920514587580547799327669513095100⟩ = true := by
  decide +kernel

theorem b_386_1600 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 386) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1897941171897554677870756861816284426460664667132584037550239358682049395348⟩ ⟨false,
  51264419662756514677743304879472045120196920514587580547799327669513095100⟩ ⟨false,
  1762471577960451271264501525456786523309651534582278617695699793027035353306⟩ ⟨false,
  186734013599859921283998641238969948271210053064893000402338893324527137142⟩ = true := by
  decide +kernel

theorem b_386_2000 : bothSeg evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 386) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1762471577960451271264501525456786523309651534582278617695699793027035353306⟩ ⟨false,
  186734013599859921283998641238969948271210053064893000402338893324527137142⟩ ⟨false,
  1763105663479779747563029702633112354066393349790669747715305270195301099010⟩ ⟨false,
  193747523147740605929617039455747303531173884353703898615510578277127082740⟩ = true := by
  decide +kernel

theorem b_386_2400 : bothLoop evalE (oGrid.idx 386) (oGrid.dm 386) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 386) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1763105663479779747563029702633112354066393349790669747715305270195301099010⟩ ⟨false,
  193747523147740605929617039455747303531173884353703898615510578277127082740⟩ = true := by
  decide +kernel

theorem o_row_386 : oGrid.row evalE 386 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_386_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_386_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_386_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_386_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_386_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_386_2000).1
    (bothLoop_sound b_386_2400).1))))))

theorem n_row_386 : nGrid.row evalE 386 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_386_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_386_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_386_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_386_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_386_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_386_2000).2 (bothLoop_sound b_386_2400).2))))))

theorem b_387_0 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 387) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1090536884138111730024310900643678173090508668833950029917544240982576812272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_387_400 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 387) oGrid.kl oGrid.kr 400 400 ⟨false,
  1090536884138111730024310900643678173090508668833950029917544240982576812272⟩ ⟨false, 0⟩ ⟨false,
  1740959574815738341870626308514953020041610301279326457525553243187365013310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_387_800 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 387) oGrid.kl oGrid.kr 400 800 ⟨false,
  1740959574815738341870626308514953020041610301279326457525553243187365013310⟩ ⟨false, 0⟩ ⟨false,
  1933518963074231177123228009319402811449356662587998978042662107960481031622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_387_1200 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 387) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1933518963074231177123228009319402811449356662587998978042662107960481031622⟩ ⟨false, 0⟩ ⟨false,
  1887102901424147951465576505907772139402917005164182204360246767517815216636⟩ ⟨false,
  51748412183190612894652375026412357306780996070821037875325846394951396416⟩ = true := by
  decide +kernel

theorem b_387_1600 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 387) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1887102901424147951465576505907772139402917005164182204360246767517815216636⟩ ⟨false,
  51748412183190612894652375026412357306780996070821037875325846394951396416⟩ ⟨false,
  1752199018023280069797100518706130054727166090218100826273321538725571053800⟩ ⟨false,
  186652295584058494563128362228054441982531911016902415962251075187195559252⟩ = true := by
  decide +kernel

theorem b_387_2000 : bothSeg evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 387) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1752199018023280069797100518706130054727166090218100826273321538725571053800⟩ ⟨false,
  186652295584058494563128362228054441982531911016902415962251075187195559252⟩ ⟨false,
  1752858127453625555711136930097583096084206075925992574914334696965055503274⟩ ⟨false,
  193656275544509982607974518198023219336864357884303025497261284358987069982⟩ = true := by
  decide +kernel

theorem b_387_2400 : bothLoop evalE (oGrid.idx 387) (oGrid.dm 387) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 387) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1752858127453625555711136930097583096084206075925992574914334696965055503274⟩ ⟨false,
  193656275544509982607974518198023219336864357884303025497261284358987069982⟩ = true := by
  decide +kernel

theorem o_row_387 : oGrid.row evalE 387 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_387_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_387_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_387_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_387_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_387_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_387_2000).1
    (bothLoop_sound b_387_2400).1))))))

theorem n_row_387 : nGrid.row evalE 387 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_387_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_387_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_387_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_387_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_387_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_387_2000).2 (bothLoop_sound b_387_2400).2))))))

theorem b_388_0 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 388) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1085201836927144736408385625374478338746717113629782352805696157305848194986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_388_400 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 388) oGrid.kl oGrid.kr 400 400 ⟨false,
  1085201836927144736408385625374478338746717113629782352805696157305848194986⟩ ⟨false, 0⟩ ⟨false,
  1732194743852935214245391416139730562761577444719286170114869975788540822948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_388_800 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 388) oGrid.kl oGrid.kr 400 800 ⟨false,
  1732194743852935214245391416139730562761577444719286170114869975788540822948⟩ ⟨false, 0⟩ ⟨false,
  1923340839822315738328757936462887352086178521718749497851237785477316871540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_388_1200 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 388) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1923340839822315738328757936462887352086178521718749497851237785477316871540⟩ ⟨false, 0⟩ ⟨false,
  1876299333240474705800521356640749424101293932178444550658695390302418789540⟩ ⟨false,
  52234955831285494394902366386769086906184983829007393827453640989312321024⟩ = true := by
  decide +kernel

theorem b_388_1600 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 388) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1876299333240474705800521356640749424101293932178444550658695390302418789540⟩ ⟨false,
  52234955831285494394902366386769086906184983829007393827453640989312321024⟩ ⟨false,
  1741964442745820675013297673370807173415202056491473389032524465811411529840⟩ ⟨false,
  186569846325939525182126049656711337592276859515978555453624565480319580724⟩ = true := by
  decide +kernel

theorem b_388_2000 : bothSeg evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 388) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1741964442745820675013297673370807173415202056491473389032524465811411529840⟩ ⟨false,
  186569846325939525182126049656711337592276859515978555453624565480319580724⟩ ⟨false,
  1742647678463469819423337065766157227489591012945565578874103318534168633612⟩ ⟨false,
  193566124128448863714988366211147871249971471892390192233445728248103783088⟩ = true := by
  decide +kernel

theorem b_388_2400 : bothLoop evalE (oGrid.idx 388) (oGrid.dm 388) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 388) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1742647678463469819423337065766157227489591012945565578874103318534168633612⟩ ⟨false,
  193566124128448863714988366211147871249971471892390192233445728248103783088⟩ = true := by
  decide +kernel

theorem o_row_388 : oGrid.row evalE 388 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_388_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_388_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_388_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_388_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_388_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_388_2000).1
    (bothLoop_sound b_388_2400).1))))))

theorem n_row_388 : nGrid.row evalE 388 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_388_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_388_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_388_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_388_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_388_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_388_2000).2 (bothLoop_sound b_388_2400).2))))))

theorem b_389_0 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 389) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1079885284880498419946724899277631293921381852650516436495666845782995489684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_389_400 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 389) oGrid.kl oGrid.kr 400 400 ⟨false,
  1079885284880498419946724899277631293921381852650516436495666845782995489684⟩ ⟨false, 0⟩ ⟨false,
  1723460041311109531952354022742447835466995888443067169456312925037709695376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_389_800 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 389) oGrid.kl oGrid.kr 400 800 ⟨false,
  1723460041311109531952354022742447835466995888443067169456312925037709695376⟩ ⟨false, 0⟩ ⟨false,
  1913197866178224045473795054322350720300180199474980766733063857400373383774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_389_1200 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 389) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1913197866178224045473795054322350720300180199474980766733063857400373383774⟩ ⟨false, 0⟩ ⟨false,
  1865530357054801227819267594660420583455618923446122022199506206420171646298⟩ ⟨false,
  52724274090447256507970762368667182703782652513321574243513176748240834412⟩ = true := by
  decide +kernel

theorem b_389_1600 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 389) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1865530357054801227819267594660420583455618923446122022199506206420171646298⟩ ⟨false,
  52724274090447256507970762368667182703782652513321574243513176748240834412⟩ ⟨false,
  1731767499257806195236733141017945281076245844387806445436523179512463475020⟩ ⟨false,
  186487131887442289090505216011142485083155731571637151006496203655949005690⟩ = true := by
  decide +kernel

theorem b_389_2000 : bothSeg evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 389) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1731767499257806195236733141017945281076245844387806445436523179512463475020⟩ ⟨false,
  186487131887442289090505216011142485083155731571637151006496203655949005690⟩ ⟨false,
  1732474018188898907314757484583503051245448899229315129208285766177997601184⟩ ⟨false,
  193476119541914874617477729720664114066284232781402444777358368528289952838⟩ = true := by
  decide +kernel

theorem b_389_2400 : bothLoop evalE (oGrid.idx 389) (oGrid.dm 389) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 389) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1732474018188898907314757484583503051245448899229315129208285766177997601184⟩ ⟨false,
  193476119541914874617477729720664114066284232781402444777358368528289952838⟩ = true := by
  decide +kernel

theorem o_row_389 : oGrid.row evalE 389 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_389_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_389_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_389_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_389_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_389_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_389_2000).1
    (bothLoop_sound b_389_2400).1))))))

theorem n_row_389 : nGrid.row evalE 389 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_389_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_389_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_389_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_389_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_389_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_389_2000).2 (bothLoop_sound b_389_2400).2))))))

theorem b_390_0 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 390) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1074587185569403285512841110743214113856302762505959561405234586177553819442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_390_400 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 390) oGrid.kl oGrid.kr 400 400 ⟨false,
  1074587185569403285512841110743214113856302762505959561405234586177553819442⟩ ⟨false, 0⟩ ⟨false,
  1714755406250811339547293688538434412334265413037132766931892089541626201432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_390_800 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 390) oGrid.kl oGrid.kr 400 800 ⟨false,
  1714755406250811339547293688538434412334265413037132766931892089541626201432⟩ ⟨false, 0⟩ ⟨false,
  1903090031105442702497310922287975928325738833013712845319978864412280977388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_390_1200 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 390) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1903090031105442702497310922287975928325738833013712845319978864412280977388⟩ ⟨false, 0⟩ ⟨false,
  1854796208857967248459424824607277758217309290542826076329924961471511155766⟩ ⟨false,
  53216190208417425900324486453560172496993042066784470586095494862844031554⟩ = true := by
  decide +kernel

theorem b_390_1600 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 390) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1854796208857967248459424824607277758217309290542826076329924961471511155766⟩ ⟨false,
  53216190208417425900324486453560172496993042066784470586095494862844031554⟩ ⟨false,
  1721608312704368438923437399805965458516882797869304728042800370225234848582⟩ ⟨false,
  186404086362016235436311911254872472197419534740305818873220086109120338738⟩ = true := by
  decide +kernel

theorem b_390_2000 : bothSeg evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 390) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1721608312704368438923437399805965458516882797869304728042800370225234848582⟩ ⟨false,
  186404086362016235436311911254872472197419534740305818873220086109120338738⟩ ⟨false,
  1722337350718384528283988835669417122873739756810384456990628479009411745208⟩ ⟨false,
  193386262510778732761440302497479792469029953384822337266200987349802928384⟩ = true := by
  decide +kernel

theorem b_390_2400 : bothLoop evalE (oGrid.idx 390) (oGrid.dm 390) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 390) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1722337350718384528283988835669417122873739756810384456990628479009411745208⟩ ⟨false,
  193386262510778732761440302497479792469029953384822337266200987349802928384⟩ = true := by
  decide +kernel

theorem o_row_390 : oGrid.row evalE 390 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_390_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_390_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_390_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_390_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_390_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_390_2000).1
    (bothLoop_sound b_390_2400).1))))))

theorem n_row_390 : nGrid.row evalE 390 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_390_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_390_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_390_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_390_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_390_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_390_2000).2 (bothLoop_sound b_390_2400).2))))))

theorem b_391_0 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 391) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1069307487523075323197794411400496075039865199338324205194833499884916379460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_391_400 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 391) oGrid.kl oGrid.kr 400 400 ⟨false,
  1069307487523075323197794411400496075039865199338324205194833499884916379460⟩ ⟨false, 0⟩ ⟨false,
  1706080744902162302657127187193285607263790713131213696521176222916523510742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_391_800 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 391) oGrid.kl oGrid.kr 400 800 ⟨false,
  1706080744902162302657127187193285607263790713131213696521176222916523510742⟩ ⟨false, 0⟩ ⟨false,
  1893017252704574699549864070820903170098393342539112314921943445727770266276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_391_1200 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 391) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1893017252704574699549864070820903170098393342539112314921943445727770266276⟩ ⟨false, 0⟩ ⟨false,
  1844096919110720334442512590037226934335473718538522337127822803429676372210⟩ ⟨false,
  53710430852933404876414104099724114916613970205512141071878499812324467674⟩ = true := by
  decide +kernel

theorem b_391_1600 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 391) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1844096919110720334442512590037226934335473718538522337127822803429676372210⟩ ⟨false,
  53710430852933404876414104099724114916613970205512141071878499812324467674⟩ ⟨false,
  1711486693960213873816956802471224012978015564377145428673004105597170221792⟩ ⟨false,
  186320656003439865501969891665727036274072124366889049526697197644830618092⟩ = true := by
  decide +kernel

theorem b_391_2000 : bothSeg evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 391) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1711486693960213873816956802471224012978015564377145428673004105597170221792⟩ ⟨false,
  186320656003439865501969891665727036274072124366889049526697197644830618092⟩ ⟨false,
  1712237533406584439957557880852777745501034295345711476538667515213313056598⟩ ⟨false,
  193297631160651936059507726039671766732230644930930130781927855721228839842⟩ = true := by
  decide +kernel

theorem b_391_2400 : bothLoop evalE (oGrid.idx 391) (oGrid.dm 391) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 391) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1712237533406584439957557880852777745501034295345711476538667515213313056598⟩ ⟨false,
  193297631160651936059507726039671766732230644930930130781927855721228839842⟩ = true := by
  decide +kernel

theorem o_row_391 : oGrid.row evalE 391 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_391_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_391_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_391_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_391_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_391_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_391_2000).1
    (bothLoop_sound b_391_2400).1))))))

theorem n_row_391 : nGrid.row evalE 391 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_391_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_391_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_391_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_391_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_391_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_391_2000).2 (bothLoop_sound b_391_2400).2))))))

theorem b_392_0 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 392) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1064046148953226519222115760583236805350067463530091669436675196293511131052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_392_400 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 392) oGrid.kl oGrid.kr 400 400 ⟨false,
  1064046148953226519222115760583236805350067463530091669436675196293511131052⟩ ⟨false, 0⟩ ⟨false,
  1697436013314751511374704698334951719712821225828494413626186385218534955316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_392_800 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 392) oGrid.kl oGrid.kr 400 800 ⟨false,
  1697436013314751511374704698334951719712821225828494413626186385218534955316⟩ ⟨false, 0⟩ ⟨false,
  1882979415057293522949670550627976509856723878048337075995039782216592852462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_392_1200 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 392) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1882979415057293522949670550627976509856723878048337075995039782216592852462⟩ ⟨false, 0⟩ ⟨false,
  1833432546189646311041472124589363043565008825234456645420649350002908174520⟩ ⟨false,
  54206705394495554448294432710000381204979152967479656880554471712581570776⟩ = true := by
  decide +kernel

theorem b_392_1600 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 392) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1833432546189646311041472124589363043565008825234456645420649350002908174520⟩ ⟨false,
  54206705394495554448294432710000381204979152967479656880554471712581570776⟩ ⟨false,
  1701402539433484407788925484631365005681307307592250345452977606928907947852⟩ ⟨false,
  186236712150657457700841072667998419088680670609685956848226214786581797444⟩ = true := by
  decide +kernel

theorem b_392_2000 : bothSeg evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 392) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1701402539433484407788925484631365005681307307592250345452977606928907947852⟩ ⟨false,
  186236712150657457700841072667998419088680670609685956848226214786581797444⟩ ⟨false,
  1702174543282946689402428996988229330021223538433111712768817409018052165562⟩ ⟨false,
  193208830227928801660329433110337520658675832633377627493491513608131988802⟩ = true := by
  decide +kernel

theorem b_392_2400 : bothLoop evalE (oGrid.idx 392) (oGrid.dm 392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 392) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1702174543282946689402428996988229330021223538433111712768817409018052165562⟩ ⟨false,
  193208830227928801660329433110337520658675832633377627493491513608131988802⟩ = true := by
  decide +kernel

theorem o_row_392 : oGrid.row evalE 392 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_392_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_392_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_392_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_392_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_392_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_392_2000).1
    (bothLoop_sound b_392_2400).1))))))

theorem n_row_392 : nGrid.row evalE 392 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_392_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_392_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_392_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_392_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_392_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_392_2000).2 (bothLoop_sound b_392_2400).2))))))

theorem b_393_0 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 393) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1058803114326800201196871541160787782542178530094173782375118540870380894546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_393_400 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 393) oGrid.kl oGrid.kr 400 400 ⟨false,
  1058803114326800201196871541160787782542178530094173782375118540870380894546⟩ ⟨false, 0⟩ ⟨false,
  1688821119977463750491017910152112263045137158097343886311073393788341748008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_393_800 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 393) oGrid.kl oGrid.kr 400 800 ⟨false,
  1688821119977463750491017910152112263045137158097343886311073393788341748008⟩ ⟨false, 0⟩ ⟨false,
  1872976444088024210564759794248319019132525480510683295198939321595640837450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_393_1200 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 393) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1872976444088024210564759794248319019132525480510683295198939321595640837450⟩ ⟨false, 0⟩ ⟨false,
  1822803308887655513853422122993719446448291367719087365843292819430654492294⟩ ⟨false,
  54704832716844164339421793542020236478552445258176615604304141158292199144⟩ = true := by
  decide +kernel

theorem b_393_1600 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 393) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1822803308887655513853422122993719446448291367719087365843292819430654492294⟩ ⟨false,
  54704832716844164339421793542020236478552445258176615604304141158292199144⟩ ⟨false,
  1691355815077229202085518124278765304529668389218013422477377181903863685338⟩ ⟨false,
  186152326527270476107325792256974378397175423759250558970219778685083006100⟩ = true := by
  decide +kernel

theorem b_393_2000 : bothSeg evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 393) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1691355815077229202085518124278765304529668389218013422477377181903863685338⟩ ⟨false,
  186152326527270476107325792256974378397175423759250558970219778685083006100⟩ ⟨false,
  1692148377916539878985475360445979282306433053929582195756165009768452374712⟩ ⟨false,
  193119663452456100821237847355775970509815345839520263746653784295530535356⟩ = true := by
  decide +kernel

theorem b_393_2400 : bothLoop evalE (oGrid.idx 393) (oGrid.dm 393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 393) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1692148377916539878985475360445979282306433053929582195756165009768452374712⟩ ⟨false,
  193119663452456100821237847355775970509815345839520263746653784295530535356⟩ = true := by
  decide +kernel

theorem o_row_393 : oGrid.row evalE 393 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_393_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_393_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_393_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_393_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_393_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_393_2000).1
    (bothLoop_sound b_393_2400).1))))))

theorem n_row_393 : nGrid.row evalE 393 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_393_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_393_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_393_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_393_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_393_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_393_2000).2 (bothLoop_sound b_393_2400).2))))))

theorem b_394_0 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 394) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1053578336529416288338601733247456952059963209269602113974747710704705204286⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_394_400 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 394) oGrid.kl oGrid.kr 400 400 ⟨false,
  1053578336529416288338601733247456952059963209269602113974747710704705204286⟩ ⟨false, 0⟩ ⟨false,
  1680236001524771428809630576484203545212201313594997708761575929090328584026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_394_800 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 394) oGrid.kl oGrid.kr 400 800 ⟨false,
  1680236001524771428809630576484203545212201313594997708761575929090328584026⟩ ⟨false, 0⟩ ⟨false,
  1863008308305867469894533904092384623271155119948927850430705504874459356438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_394_1200 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 394) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1863008308305867469894533904092384623271155119948927850430705504874459356438⟩ ⟨false, 0⟩ ⟨false,
  1812209292548850246357850073648255818734111764418168377260700120478832771162⟩ ⟨false,
  55205147490993656560114351126716545832156324207226980957964920891482998054⟩ = true := by
  decide +kernel

theorem b_394_1600 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 394) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1812209292548850246357850073648255818734111764418168377260700120478832771162⟩ ⟨false,
  55205147490993656560114351126716545832156324207226980957964920891482998054⟩ ⟨false,
  1681346261842511074627653521316144528170816945409010161107998239942886385970⟩ ⟨false,
  186068178197332828290310903458827836395451143216385197110666801427429383246⟩ = true := by
  decide +kernel

theorem b_394_2000 : bothSeg evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 394) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1681346261842511074627653521316144528170816945409010161107998239942886385970⟩ ⟨false,
  186068178197332828290310903458827836395451143216385197110666801427429383246⟩ ⟨false,
  1682158864523755759214434939664660174509709848567300372517189920872462008836⟩ ⟨false,
  193031972607684343011310674935819911982585052178168829726889178154625743228⟩ = true := by
  decide +kernel

theorem b_394_2400 : bothLoop evalE (oGrid.idx 394) (oGrid.dm 394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 394) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1682158864523755759214434939664660174509709848567300372517189920872462008836⟩ ⟨false,
  193031972607684343011310674935819911982585052178168829726889178154625743228⟩ = true := by
  decide +kernel

theorem o_row_394 : oGrid.row evalE 394 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_394_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_394_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_394_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_394_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_394_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_394_2000).1
    (bothLoop_sound b_394_2400).1))))))

theorem n_row_394 : nGrid.row evalE 394 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_394_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_394_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_394_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_394_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_394_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_394_2000).2 (bothLoop_sound b_394_2400).2))))))

theorem b_395_0 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 395) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1048371769691218052582440356447391566384169021025078558368395737077761284384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_395_400 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 395) oGrid.kl oGrid.kr 400 400 ⟨false,
  1048371769691218052582440356447391566384169021025078558368395737077761284384⟩ ⟨false, 0⟩ ⟨false,
  1671680562078651347784125990180159503187662529214579450267444263438375358030⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_395_800 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 395) oGrid.kl oGrid.kr 400 800 ⟨false,
  1671680562078651347784125990180159503187662529214579450267444263438375358030⟩ ⟨false, 0⟩ ⟨false,
  1853074857546608766712617031923624111832582252357475396779303629333878898384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_395_1200 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 395) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1853074857546608766712617031923624111832582252357475396779303629333878898384⟩ ⟨false, 0⟩ ⟨false,
  1801650635398450160922563896690846598722920988666631382638531880925401084354⟩ ⟨false,
  55706576499670424461585300198501503529027692045763877311302573316670576086⟩ = true := by
  decide +kernel

theorem b_395_1600 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 395) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1801650635398450160922563896690846598722920988666631382638531880925401084354⟩ ⟨false,
  55706576499670424461585300198501503529027692045763877311302573316670576086⟩ ⟨false,
  1671374488807119851107861059518074276486183074914201204048278039568834720794⟩ ⟨false,
  185982723091000734276288137371273825765765605798194055901556414673236939646⟩ = true := by
  decide +kernel

theorem b_395_2000 : bothSeg evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 395) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1671374488807119851107861059518074276486183074914201204048278039568834720794⟩ ⟨false,
  185982723091000734276288137371273825765765605798194055901556414673236939646⟩ ⟨false,
  1672206653494873572395224485804117265349193397797979913175102622518449969772⟩ ⟨false,
  192943254826712233712160319523790070482668124921642483392407013591536884604⟩ = true := by
  decide +kernel

theorem b_395_2400 : bothLoop evalE (oGrid.idx 395) (oGrid.dm 395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 395) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1672206653494873572395224485804117265349193397797979913175102622518449969772⟩ ⟨false,
  192943254826712233712160319523790070482668124921642483392407013591536884604⟩ = true := by
  decide +kernel

theorem o_row_395 : oGrid.row evalE 395 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_395_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_395_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_395_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_395_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_395_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_395_2000).1
    (bothLoop_sound b_395_2400).1))))))

theorem n_row_395 : nGrid.row evalE 395 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_395_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_395_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_395_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_395_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_395_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_395_2000).2 (bothLoop_sound b_395_2400).2))))))

end SandierSerfaty.CertData.Box
