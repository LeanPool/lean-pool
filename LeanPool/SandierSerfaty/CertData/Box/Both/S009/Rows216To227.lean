/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 216–227

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_216_0 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 216) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2321006009404725931554766217596233187613384247036878104588070938659241033384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_216_400 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 216) oGrid.kl oGrid.kr 400 400 ⟨false,
  2321006009404725931554766217596233187613384247036878104588070938659241033384⟩ ⟨false, 0⟩ ⟨false,
  3751448236004982418980595623318217575160382799747089043399393627461084441578⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_216_800 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 216) oGrid.kl oGrid.kr 400 800 ⟨false,
  3751448236004982418980595623318217575160382799747089043399393627461084441578⟩ ⟨false, 0⟩ ⟨false,
  4266481893693453115856552174462977263175257319171966358548157766219798303106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_216_1200 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 216) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4266481893693453115856552174462977263175257319171966358548157766219798303106⟩ ⟨false, 0⟩ ⟨false,
  4299210252056711682487034573893810688700434910922035214340849003616046109702⟩ ⟨false,
  30064998439655741235610890596883163584607708951395044677828236134432669046⟩ = true := by
  decide +kernel

theorem b_216_1600 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 216) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4299210252056711682487034573893810688700434910922035214340849003616046109702⟩ ⟨false,
  30064998439655741235610890596883163584607708951395044677828236134432669046⟩ ⟨false,
  4137515483708415641939022910508686409963037954572155652246107175114820310830⟩ ⟨false,
  192108699125374053598298119939172497678581859753971146350623353045413161326⟩ = true := by
  decide +kernel

theorem b_216_2000 : bothSeg evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 216) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4137515483708415641939022910508686409963037954572155652246107175114820310830⟩ ⟨false,
  192108699125374053598298119939172497678581859753971146350623353045413161326⟩ ⟨false,
  4108675356292945213487912659093779505653284543764728700406268261038806541910⟩ ⟨false,
  221858209129220431303702867385898106039468780799989113459369586187067496472⟩ = true := by
  decide +kernel

theorem b_216_2400 : bothLoop evalE (oGrid.idx 216) (oGrid.dm 216) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 216) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4108675356292945213487912659093779505653284543764728700406268261038806541910⟩ ⟨false,
  221858209129220431303702867385898106039468780799989113459369586187067496472⟩ = true := by
  decide +kernel

theorem o_row_216 : oGrid.row evalE 216 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_216_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_216_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_216_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_216_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_216_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_216_2000).1
    (bothLoop_sound b_216_2400).1))))))

theorem n_row_216 : nGrid.row evalE 216 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_216_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_216_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_216_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_216_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_216_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_216_2000).2 (bothLoop_sound b_216_2400).2))))))

theorem b_217_0 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 217) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2311676567042447497094895511769647723161889981189897323470165811383960368424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_217_400 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 217) oGrid.kl oGrid.kr 400 400 ⟨false,
  2311676567042447497094895511769647723161889981189897323470165811383960368424⟩ ⟨false, 0⟩ ⟨false,
  3736304468692886001415261865039063769144680243317412028083654725690520179590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_217_800 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 217) oGrid.kl oGrid.kr 400 800 ⟨false,
  3736304468692886001415261865039063769144680243317412028083654725690520179590⟩ ⟨false, 0⟩ ⟨false,
  4248953571277111226877010053860415941650999282568448364251786719064400028474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_217_1200 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 217) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4248953571277111226877010053860415941650999282568448364251786719064400028474⟩ ⟨false, 0⟩ ⟨false,
  4280889489345917477996101319537063416256313146897165072101449265504953732838⟩ ⟨false,
  30309704823019800152736401335539185535557517502014954060934221662044958520⟩ = true := by
  decide +kernel

theorem b_217_1600 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 217) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4280889489345917477996101319537063416256313146897165072101449265504953732838⟩ ⟨false,
  30309704823019800152736401335539185535557517502014954060934221662044958520⟩ ⟨false,
  4119410890573255953373555709310838950472556675359355096264556068480544430588⟩ ⟨false,
  192138238541650152355366606458931661038024581276577904748883590691965557152⟩ = true := by
  decide +kernel

theorem b_217_2000 : bothSeg evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 217) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4119410890573255953373555709310838950472556675359355096264556068480544430588⟩ ⟨false,
  192138238541650152355366606458931661038024581276577904748883590691965557152⟩ ⟨false,
  4090807514925512813147433164614159004630655655293733610989606454864042776798⟩ ⟨false,
  221659445277843870699629970992974409640240007809724281775739190273268283870⟩ = true := by
  decide +kernel

theorem b_217_2400 : bothLoop evalE (oGrid.idx 217) (oGrid.dm 217) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 217) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4090807514925512813147433164614159004630655655293733610989606454864042776798⟩ ⟨false,
  221659445277843870699629970992974409640240007809724281775739190273268283870⟩ = true := by
  decide +kernel

theorem o_row_217 : oGrid.row evalE 217 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_217_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_217_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_217_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_217_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_217_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_217_2000).1
    (bothLoop_sound b_217_2400).1))))))

theorem n_row_217 : nGrid.row evalE 217 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_217_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_217_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_217_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_217_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_217_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_217_2000).2 (bothLoop_sound b_217_2400).2))))))

theorem b_218_0 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 218) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2302376073966201200498107478187811458663559389407011581893853055141960539224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_218_400 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 218) oGrid.kl oGrid.kr 400 400 ⟨false,
  2302376073966201200498107478187811458663559389407011581893853055141960539224⟩ ⟨false, 0⟩ ⟨false,
  3721206011914371777278437848945181355325100867970999336457590283883563111028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_218_800 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 218) oGrid.kl oGrid.kr 400 800 ⟨false,
  3721206011914371777278437848945181355325100867970999336457590283883563111028⟩ ⟨false, 0⟩ ⟨false,
  4231476720555251504511114416721704854974337922417688977733857789098974063358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_218_1200 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 218) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4231476720555251504511114416721704854974337922417688977733857789098974063358⟩ ⟨false, 0⟩ ⟨false,
  4262628892337516279073716405438417233978047793886038958957699020326264727498⟩ ⟨false,
  30548232898455186765889188554653104707912641102016024857789404632723864044⟩ = true := by
  decide +kernel

theorem b_218_1600 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 218) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4262628892337516279073716405438417233978047793886038958957699020326264727498⟩ ⟨false,
  30548232898455186765889188554653104707912641102016024857789404632723864044⟩ ⟨false,
  4101361013146666117345579830901679173908459214007258878355305970462042834238⟩ ⟨false,
  192167022208042375194092197446464647949351679698288862136007451659249627638⟩ = true := by
  decide +kernel

theorem b_218_2000 : bothSeg evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 218) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4101361013146666117345579830901679173908459214007258878355305970462042834238⟩ ⟨false,
  192167022208042375194092197446464647949351679698288862136007451659249627638⟩ ⟨false,
  4072994670998502116004990948980800017541578999328831478763312377306506376154⟩ ⟨false,
  221461043325491272108384632616918033788299170194658607617830653691218059136⟩ = true := by
  decide +kernel

theorem b_218_2400 : bothLoop evalE (oGrid.idx 218) (oGrid.dm 218) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 218) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4072994670998502116004990948980800017541578999328831478763312377306506376154⟩ ⟨false,
  221461043325491272108384632616918033788299170194658607617830653691218059136⟩ = true := by
  decide +kernel

theorem o_row_218 : oGrid.row evalE 218 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_218_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_218_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_218_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_218_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_218_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_218_2000).1
    (bothLoop_sound b_218_2400).1))))))

theorem n_row_218 : nGrid.row evalE 218 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_218_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_218_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_218_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_218_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_218_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_218_2000).2 (bothLoop_sound b_218_2400).2))))))

theorem b_219_0 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 219) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2293104416345911198965240747709636459117830761086336673013211098333286920208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_219_400 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 219) oGrid.kl oGrid.kr 400 400 ⟨false,
  2293104416345911198965240747709636459117830761086336673013211098333286920208⟩ ⟨false, 0⟩ ⟨false,
  3706152710310607801129611943912529285877633156340828050948105897881553444416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_219_800 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 219) oGrid.kl oGrid.kr 400 800 ⟨false,
  3706152710310607801129611943912529285877633156340828050948105897881553444416⟩ ⟨false, 0⟩ ⟨false,
  4214051220046419595666734989384204737370537204196112521467390810948321954534⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_219_1200 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 219) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4214051220046419595666734989384204737370537204196112521467390810948321954534⟩ ⟨false, 0⟩ ⟨false,
  4244428501409258492612997287212518061131491772032002956444085317783621848016⟩ ⟨false,
  30780455716371885648259053945768149955847603780434928152000915437984819292⟩ = true := by
  decide +kernel

theorem b_219_1600 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 219) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4244428501409258492612997287212518061131491772032002956444085317783621848016⟩ ⟨false,
  30780455716371885648259053945768149955847603780434928152000915437984819292⟩ ⟨false,
  4083366019148370615083457145823049191349502861465936058414499167614932809440⟩ ⟨false,
  192194807427930480013020485381037174382615067676804944599934818259295778868⟩ = true := by
  decide +kernel

theorem b_219_2000 : bothSeg evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 219) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4083366019148370615083457145823049191349502861465936058414499167614932809440⟩ ⟨false,
  192194807427930480013020485381037174382615067676804944599934818259295778868⟩ ⟨false,
  4055236988536739902483522200903194006401398049004222682367778441804894331994⟩ ⟨false,
  221262671227627267968697432945569984227407022173280800647673930029691090250⟩ = true := by
  decide +kernel

theorem b_219_2400 : bothLoop evalE (oGrid.idx 219) (oGrid.dm 219) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 219) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4055236988536739902483522200903194006401398049004222682367778441804894331994⟩ ⟨false,
  221262671227627267968697432945569984227407022173280800647673930029691090250⟩ = true := by
  decide +kernel

theorem o_row_219 : oGrid.row evalE 219 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_219_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_219_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_219_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_219_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_219_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_219_2000).1
    (bothLoop_sound b_219_2400).1))))))

theorem n_row_219 : nGrid.row evalE 219 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_219_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_219_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_219_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_219_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_219_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_219_2000).2 (bothLoop_sound b_219_2400).2))))))

theorem b_220_0 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 220) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2283861531297398830523475251311161120497653756944695076436839653886336819324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_220_400 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 220) oGrid.kl oGrid.kr 400 400 ⟨false,
  2283861531297398830523475251311161120497653756944695076436839653886336819324⟩ ⟨false, 0⟩ ⟨false,
  3691144496192669869016797005228896414001506655046516989178706717647150416190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_220_800 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 220) oGrid.kl oGrid.kr 400 800 ⟨false,
  3691144496192669869016797005228896414001506655046516989178706717647150416190⟩ ⟨false, 0⟩ ⟨false,
  4196676975961326578562247357569852144001398183634415210129505878662029599580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_220_1200 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 220) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4196676975961326578562247357569852144001398183634415210129505878662029599580⟩ ⟨false, 0⟩ ⟨false,
  4226288295099246648912247902338589548238578725431449631955749371559216166240⟩ ⟨false,
  31006315946492998456138413157914241641417409142344569433942182219319604516⟩ = true := by
  decide +kernel

theorem b_220_1600 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 220) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4226288295099246648912247902338589548238578725431449631955749371559216166240⟩ ⟨false,
  31006315946492998456138413157914241641417409142344569433942182219319604516⟩ ⟨false,
  4065425773322085315571916265659766273625236651817303431010972359525452011704⟩ ⟨false,
  192221661847588107089274530360594410510519395607263131471967437428158747984⟩ = true := by
  decide +kernel

theorem b_220_2000 : bothSeg evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 220) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4065425773322085315571916265659766273625236651817303431010972359525452011704⟩ ⟨false,
  192221661847588107089274530360594410510519395607263131471967437428158747984⟩ ⟨false,
  4037534385893077181394637334778058761700178654693387509555273920126168715564⟩ ⟨false,
  221064519948045044932261487792455406933882918081824940119856336976270368850⟩ = true := by
  decide +kernel

theorem b_220_2400 : bothLoop evalE (oGrid.idx 220) (oGrid.dm 220) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 220) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4037534385893077181394637334778058761700178654693387509555273920126168715564⟩ ⟨false,
  221064519948045044932261487792455406933882918081824940119856336976270368850⟩ = true := by
  decide +kernel

theorem o_row_220 : oGrid.row evalE 220 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_220_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_220_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_220_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_220_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_220_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_220_2000).1
    (bothLoop_sound b_220_2400).1))))))

theorem n_row_220 : nGrid.row evalE 220 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_220_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_220_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_220_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_220_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_220_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_220_2000).2 (bothLoop_sound b_220_2400).2))))))

theorem b_221_0 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 221) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2274647357459518827547104795275727719321233231523715361854930943133435218930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_221_400 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 221) oGrid.kl oGrid.kr 400 400 ⟨false,
  2274647357459518827547104795275727719321233231523715361854930943133435218930⟩ ⟨false, 0⟩ ⟨false,
  3676181283487921541033026013032616871057820795238483981888488081640423958224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_221_800 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 221) oGrid.kl oGrid.kr 400 800 ⟨false,
  3676181283487921541033026013032616871057820795238483981888488081640423958224⟩ ⟨false, 0⟩ ⟨false,
  4179353901493286702444290900013158669377438126702972363573963460435456214396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_221_1200 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 221) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4179353901493286702444290900013158669377438126702972363573963460435456214396⟩ ⟨false, 0⟩ ⟨false,
  4208208212231071495902345375257800207276225972240801436506872573075246097240⟩ ⟨false,
  31225788142335164044911704441006274898485323787433772507432029931568741574⟩ = true := by
  decide +kernel

theorem b_221_1600 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 221) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4208208212231071495902345375257800207276225972240801436506872573075246097240⟩ ⟨false,
  31225788142335164044911704441006274898485323787433772507432029931568741574⟩ ⟨false,
  4047540005737647602845326979614182434635146750225440812602958819218380930524⟩ ⟨false,
  192247681176898924546046500519295446063795526976453809930073180069853023424⟩ = true := by
  decide +kernel

theorem b_221_2000 : bothSeg evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 221) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4047540005737647602845326979614182434635146750225440812602958819218380930524⟩ ⟨false,
  192247681176898924546046500519295446063795526976453809930073180069853023424⟩ ⟨false,
  4019886569638925593618077161408584576534519078074441841776198981662908213334⟩ ⟨false,
  220866934525965009267194598882326922132159861180196872628960692184298879986⟩ = true := by
  decide +kernel

theorem b_221_2400 : bothLoop evalE (oGrid.idx 221) (oGrid.dm 221) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 221) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4019886569638925593618077161408584576534519078074441841776198981662908213334⟩ ⟨false,
  220866934525965009267194598882326922132159861180196872628960692184298879986⟩ = true := by
  decide +kernel

theorem o_row_221 : oGrid.row evalE 221 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_221_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_221_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_221_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_221_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_221_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_221_2000).1
    (bothLoop_sound b_221_2400).1))))))

theorem n_row_221 : nGrid.row evalE 221 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_221_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_221_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_221_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_221_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_221_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_221_2000).2 (bothLoop_sound b_221_2400).2))))))

theorem b_222_0 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 222) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2265461802576853173074064479873245121622580893648747534843071305963398710836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_222_400 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 222) oGrid.kl oGrid.kr 400 400 ⟨false,
  2265461802576853173074064479873245121622580893648747534843071305963398710836⟩ ⟨false, 0⟩ ⟨false,
  3661262941157058025928275692591232412548289988322786741270847428591609853632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_222_800 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 222) oGrid.kl oGrid.kr 400 800 ⟨false,
  3661262941157058025928275692591232412548289988322786741270847428591609853632⟩ ⟨false, 0⟩ ⟨false,
  4162081848057104681355028994661376610032716599595820221581391549889733259618⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_222_1200 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 222) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4162081848057104681355028994661376610032716599595820221581391549889733259618⟩ ⟨false, 0⟩ ⟨false,
  4190188221628051168310456907537607963487943169748254342434198659296978405786⟩ ⟨false,
  31438733200042777349688702311208537970974347615635870344086511374286912984⟩ = true := by
  decide +kernel

theorem b_222_1600 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 222) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4190188221628051168310456907537607963487943169748254342434198659296978405786⟩ ⟨false,
  31438733200042777349688702311208537970974347615635870344086511374286912984⟩ ⟨false,
  4029708670220506286344526939281521122753006780219866922639104575632093829884⟩ ⟨false,
  192272948646151028635770665869031077092379284926385935236212829973217072996⟩ = true := by
  decide +kernel

theorem b_222_2000 : bothSeg evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 222) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4029708670220506286344526939281521122753006780219866922639104575632093829884⟩ ⟨false,
  192272948646151028635770665869031077092379284926385935236212829973217072996⟩ ⟨false,
  4002293505890018136605703305403623317042224566134423590333115755905045452010⟩ ⟨false,
  220669554538192320503960507126064401926152283227349345212505967738155383064⟩ = true := by
  decide +kernel

theorem b_222_2400 : bothLoop evalE (oGrid.idx 222) (oGrid.dm 222) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 222) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4002293505890018136605703305403623317042224566134423590333115755905045452010⟩ ⟨false,
  220669554538192320503960507126064401926152283227349345212505967738155383064⟩ = true := by
  decide +kernel

theorem o_row_222 : oGrid.row evalE 222 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_222_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_222_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_222_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_222_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_222_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_222_2000).1
    (bothLoop_sound b_222_2400).1))))))

theorem n_row_222 : nGrid.row evalE 222 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_222_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_222_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_222_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_222_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_222_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_222_2000).2 (bothLoop_sound b_222_2400).2))))))

theorem b_223_0 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 223) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2256304819070089395501871221319347057003104726209627590860418290653675409954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_223_400 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 223) oGrid.kl oGrid.kr 400 400 ⟨false,
  2256304819070089395501871221319347057003104726209627590860418290653675409954⟩ ⟨false, 0⟩ ⟨false,
  3646389390044265201069756193796008380542574962338325901045606030114984051264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_223_800 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 223) oGrid.kl oGrid.kr 400 800 ⟨false,
  3646389390044265201069756193796008380542574962338325901045606030114984051264⟩ ⟨false, 0⟩ ⟨false,
  4144860746156079222056797245988678593304766753881788109805721404007558143864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_223_1200 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 223) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4144860746156079222056797245988678593304766753881788109805721404007558143864⟩ ⟨false, 0⟩ ⟨false,
  4172228300930367516941857989307341624091250091183268971354766446009136402880⟩ ⟨false,
  31645104810842762681308011406172385467932729063681936135209673744843528744⟩ = true := by
  decide +kernel

theorem b_223_1600 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 223) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4172228300930367516941857989307341624091250091183268971354766446009136402880⟩ ⟨false,
  31645104810842762681308011406172385467932729063681936135209673744843528744⟩ ⟨false,
  4011931760873271867981306349306542984677924311271373476435702782738298183014⟩ ⟨false,
  192297441770586210023065708659969771389316369237829058841926364524086948102⟩ = true := by
  decide +kernel

theorem b_223_2000 : bothSeg evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 223) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4011931760873271867981306349306542984677924311271373476435702782738298183014⟩ ⟨false,
  192297441770586210023065708659969771389316369237829058841926364524086948102⟩ ⟨false,
  3984755191553218915329311957227703668221780380964407509437081421774858852120⟩ ⟨false,
  220472280741664261000083836756264412645531778406560765356989561914164524552⟩ = true := by
  decide +kernel

theorem b_223_2400 : bothLoop evalE (oGrid.idx 223) (oGrid.dm 223) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 223) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3984755191553218915329311957227703668221780380964407509437081421774858852120⟩ ⟨false,
  220472280741664261000083836756264412645531778406560765356989561914164524552⟩ = true := by
  decide +kernel

theorem o_row_223 : oGrid.row evalE 223 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_223_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_223_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_223_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_223_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_223_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_223_2000).1
    (bothLoop_sound b_223_2400).1))))))

theorem n_row_223 : nGrid.row evalE 223 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_223_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_223_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_223_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_223_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_223_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_223_2000).2 (bothLoop_sound b_223_2400).2))))))

theorem b_224_0 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 224) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2247176299171737325418485774841370702921662901003464658296928677527111722796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_224_400 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 224) oGrid.kl oGrid.kr 400 400 ⟨false,
  2247176299171737325418485774841370702921662901003464658296928677527111722796⟩ ⟨false, 0⟩ ⟨false,
  3631560482972955092319248696326143671451232607989728421256838224674319340326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_224_800 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 224) oGrid.kl oGrid.kr 400 800 ⟨false,
  3631560482972955092319248696326143671451232607989728421256838224674319340326⟩ ⟨false, 0⟩ ⟨false,
  4127690444760369983143047783263406987710214352044495478305046949752227431014⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_224_1200 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 224) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4127690444760369983143047783263406987710214352044495478305046949752227431014⟩ ⟨false, 0⟩ ⟨false,
  4154328282647347605889880286199605280561281411113628104303458299622751458394⟩ ⟨false,
  31844907500722062862472012866872534614491561831489614123479515589075866646⟩ = true := by
  decide +kernel

theorem b_224_1600 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 224) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4154328282647347605889880286199605280561281411113628104303458299622751458394⟩ ⟨false,
  31844907500722062862472012866872534614491561831489614123479515589075866646⟩ ⟨false,
  3994209031569810583892987022988046875404020497386876181728323462386602523954⟩ ⟨false,
  192321044504618648082110693485350580786065248047305307857537196906811077782⟩ = true := by
  decide +kernel

theorem b_224_2000 : bothSeg evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 224) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3994209031569810583892987022988046875404020497386876181728323462386602523954⟩ ⟨false,
  192321044504618648082110693485350580786065248047305307857537196906811077782⟩ ⟨false,
  3967271385016153940625058090902385118993267273374314247928072567822180837326⟩ ⟨false,
  220275927330964275497267818127504106640752610429693620178324987210682666292⟩ = true := by
  decide +kernel

theorem b_224_2400 : bothLoop evalE (oGrid.idx 224) (oGrid.dm 224) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 224) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3967271385016153940625058090902385118993267273374314247928072567822180837326⟩ ⟨false,
  220275927330964275497267818127504106640752610429693620178324987210682666292⟩ = true := by
  decide +kernel

theorem o_row_224 : oGrid.row evalE 224 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_224_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_224_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_224_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_224_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_224_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_224_2000).1
    (bothLoop_sound b_224_2400).1))))))

theorem n_row_224 : nGrid.row evalE 224 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_224_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_224_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_224_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_224_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_224_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_224_2000).2 (bothLoop_sound b_224_2400).2))))))

theorem b_225_0 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 225) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2238076202040550736338263112089686723856888250397808001715409290168132567482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_225_400 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 225) oGrid.kl oGrid.kr 400 400 ⟨false,
  2238076202040550736338263112089686723856888250397808001715409290168132567482⟩ ⟨false, 0⟩ ⟨false,
  3616776147004851783863181249350334932224947434606368608209343008061355840916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_225_800 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 225) oGrid.kl oGrid.kr 400 800 ⟨false,
  3616776147004851783863181249350334932224947434606368608209343008061355840916⟩ ⟨false, 0⟩ ⟨false,
  4110570859415019456981941136024145149234297731981527124154612714101392354392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_225_1200 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 225) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4110570859415019456981941136024145149234297731981527124154612714101392354392⟩ ⟨false, 0⟩ ⟨false,
  4136488267966457913839118594660020367207469532572929892645405821500191073380⟩ ⟨false,
  32037972042554291105362659353523557649119203383454270877946444809112055244⟩ = true := by
  decide +kernel

theorem b_225_1600 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 225) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4136488267966457913839118594660020367207469532572929892645405821500191073380⟩ ⟨false,
  32037972042554291105362659353523557649119203383454270877946444809112055244⟩ ⟨false,
  3976540443780935555509122644829979218011638179967475530899808831340645237360⟩ ⟨false,
  192343734603764437767700302196725111997389923044825023268289641368387446666⟩ = true := by
  decide +kernel

theorem b_225_2000 : bothSeg evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 225) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3976540443780935555509122644829979218011638179967475530899808831340645237360⟩ ⟨false,
  192343734603764437767700302196725111997389923044825023268289641368387446666⟩ ⟨false,
  3949842040888160523255356779560474812753940874997375797153214483300730231500⟩ ⟨false,
  220079372195933620168564384318488617245649158766018653779179677700708872834⟩ = true := by
  decide +kernel

theorem b_225_2400 : bothLoop evalE (oGrid.idx 225) (oGrid.dm 225) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 225) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3949842040888160523255356779560474812753940874997375797153214483300730231500⟩ ⟨false,
  220079372195933620168564384318488617245649158766018653779179677700708872834⟩ = true := by
  decide +kernel

theorem o_row_225 : oGrid.row evalE 225 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_225_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_225_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_225_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_225_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_225_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_225_2000).1
    (bothLoop_sound b_225_2400).1))))))

theorem n_row_225 : nGrid.row evalE 225 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_225_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_225_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_225_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_225_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_225_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_225_2000).2 (bothLoop_sound b_225_2400).2))))))

theorem b_226_0 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 226) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2229004422403013452235952114492946986169116091347677116521496300449029943396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_226_400 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 226) oGrid.kl oGrid.kr 400 400 ⟨false,
  2229004422403013452235952114492946986169116091347677116521496300449029943396⟩ ⟨false, 0⟩ ⟨false,
  3602036289035284854936848744112848835749369355204479496161742642335669308612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_226_800 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 226) oGrid.kl oGrid.kr 400 800 ⟨false,
  3602036289035284854936848744112848835749369355204479496161742642335669308612⟩ ⟨false, 0⟩ ⟨false,
  4093501902384192246348352885913033439131216199296138063431566152036752083518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_226_1200 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 226) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4093501902384192246348352885913033439131216199296138063431566152036752083518⟩ ⟨false, 0⟩ ⟨false,
  4118708135387541330886147874430731914970536580842240810112767617603973928858⟩ ⟨false,
  32224318402093654358252447040079237961860807732846155639063826397607550420⟩ = true := by
  decide +kernel

theorem b_226_1600 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 226) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4118708135387541330886147874430731914970536580842240810112767617603973928858⟩ ⟨false,
  32224318402093654358252447040079237961860807732846155639063826397607550420⟩ ⟨false,
  3958925923326005543166212040443105437527066954932998234066960682479451263050⟩ ⟨false,
  192365488643464894510282481653954882017872333606357788261683154766153380548⟩ = true := by
  decide +kernel

theorem b_226_2000 : bothSeg evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 226) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3958925923326005543166212040443105437527066954932998234066960682479451263050⟩ ⟨false,
  192365488643464894510282481653954882017872333606357788261683154766153380548⟩ ⟨false,
  3932467114883000846425883481662639159209458029234093613915989554571414312150⟩ ⟨false,
  219882680253092589620565421683934587465367538308897566679929717648868902892⟩ = true := by
  decide +kernel

theorem b_226_2400 : bothLoop evalE (oGrid.idx 226) (oGrid.dm 226) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 226) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3932467114883000846425883481662639159209458029234093613915989554571414312150⟩ ⟨false,
  219882680253092589620565421683934587465367538308897566679929717648868902892⟩ = true := by
  decide +kernel

theorem o_row_226 : oGrid.row evalE 226 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_226_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_226_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_226_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_226_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_226_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_226_2000).1
    (bothLoop_sound b_226_2400).1))))))

theorem n_row_226 : nGrid.row evalE 226 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_226_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_226_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_226_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_226_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_226_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_226_2000).2 (bothLoop_sound b_226_2400).2))))))

theorem b_227_0 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 227) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2219960912791752031254378185273066146276312792257753008257045380767107604580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_227_400 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 227) oGrid.kl oGrid.kr 400 400 ⟨false,
  2219960912791752031254378185273066146276312792257753008257045380767107604580⟩ ⟨false, 0⟩ ⟨false,
  3587340777863443080410381530383613871120936974734101383553621872872893742568⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_227_800 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 227) oGrid.kl oGrid.kr 400 800 ⟨false,
  3587340777863443080410381530383613871120936974734101383553621872872893742568⟩ ⟨false, 0⟩ ⟨false,
  4076483432875810494553761608449861173041486376314273096532913607508205759210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_227_1200 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 227) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4076483432875810494553761608449861173041486376314273096532913607508205759210⟩ ⟨false, 0⟩ ⟨false,
  4100987792776547046651602130291653779914449651387151351378672783948679135294⟩ ⟨false,
  32403867286857629325629232765398734644749044645691993287925127784214768402⟩ = true := by
  decide +kernel

theorem b_227_1600 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 227) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4100987792776547046651602130291653779914449651387151351378672783948679135294⟩ ⟨false,
  32403867286857629325629232765398734644749044645691993287925127784214768402⟩ ⟨false,
  3941365199707709249219849886747526870960967188396306287901390771435168663968⟩ ⟨false,
  192386380937425762794855715595108680684576919038563787926871888248605027976⟩ = true := by
  decide +kernel

theorem b_227_2000 : bothSeg evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 227) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3941365199707709249219849886747526870960967188396306287901390771435168663968⟩ ⟨false,
  192386380937425762794855715595108680684576919038563787926871888248605027976⟩ ⟨false,
  3915146311908385215715785681504470422324501812068668387028506896998291568054⟩ ⟨false,
  219687082931979918874768465536580468989782608888107035776239465583972848830⟩ = true := by
  decide +kernel

theorem b_227_2400 : bothLoop evalE (oGrid.idx 227) (oGrid.dm 227) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 227) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3915146311908385215715785681504470422324501812068668387028506896998291568054⟩ ⟨false,
  219687082931979918874768465536580468989782608888107035776239465583972848830⟩ = true := by
  decide +kernel

theorem o_row_227 : oGrid.row evalE 227 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_227_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_227_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_227_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_227_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_227_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_227_2000).1
    (bothLoop_sound b_227_2400).1))))))

theorem n_row_227 : nGrid.row evalE 227 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_227_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_227_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_227_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_227_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_227_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_227_2000).2 (bothLoop_sound b_227_2400).2))))))

end SandierSerfaty.CertData.Box
