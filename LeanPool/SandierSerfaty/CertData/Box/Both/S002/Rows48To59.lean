/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 48–59

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_48_0 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4368347896985498196723503063098250882736239593711284282638213144522307621936⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_48_400 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 400 ⟨false,
  4368347896985498196723503063098250882736239593711284282638213144522307621936⟩ ⟨false, 0⟩ ⟨false,
  7033012643908298141134886223025498549172741290155643819908276941889889087422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_48_800 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 800 ⟨false,
  7033012643908298141134886223025498549172741290155643819908276941889889087422⟩ ⟨false, 0⟩ ⟨false,
  8038548293314624480482703197961293731049447854401077645468726290263878723486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_48_1200 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8038548293314624480482703197961293731049447854401077645468726290263878723486⟩ ⟨false, 0⟩ ⟨false,
  8228493476398091294216689706385433016695740942872966803122298426524397997270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_48_1600 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8228493476398091294216689706385433016695740942872966803122298426524397997270⟩ ⟨false, 0⟩ ⟨false,
  8058166051573991520322725589741652719037354235458374413371749471260524005006⟩ ⟨false,
  171450390254068401426424269840779599049722938469498359267739174938068361446⟩ = true := by
  decide +kernel

theorem b_48_2000 : bothSeg evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8058166051573991520322725589741652719037354235458374413371749471260524005006⟩ ⟨false,
  171450390254068401426424269840779599049722938469498359267739174938068361446⟩ ⟨false,
  7976071036407285953226746326357541125302360564286653996382375782722221237102⟩ ⟨false,
  254160194802315020985588751254815240586491594639943029897575233236183667704⟩ = true := by
  decide +kernel

theorem b_48_2400 : bothLoop evalE (oGrid.idx 48) (oGrid.dm 48) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 48) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7976071036407285953226746326357541125302360564286653996382375782722221237102⟩ ⟨false,
  254160194802315020985588751254815240586491594639943029897575233236183667704⟩ = true := by
  decide +kernel

theorem o_row_48 : oGrid.row evalE 48 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_48_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_48_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_48_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_48_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_48_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_48_2000).1
    (bothLoop_sound b_48_2400).1))))))

theorem n_row_48 : nGrid.row evalE 48 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_48_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_48_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_48_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_48_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_48_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_48_2000).2 (bothLoop_sound b_48_2400).2))))))

theorem b_49_0 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4352881474550893375061199732055197458619027549081751393141277598581428577678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_49_400 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 400 ⟨false,
  4352881474550893375061199732055197458619027549081751393141277598581428577678⟩ ⟨false, 0⟩ ⟨false,
  7008536535972687523769125803725817217285240428924677977051408619359497720658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_49_800 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 800 ⟨false,
  7008536535972687523769125803725817217285240428924677977051408619359497720658⟩ ⟨false, 0⟩ ⟨false,
  8010620053268611370708203504573314019960209430993991942736079677899946779860⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_49_1200 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8010620053268611370708203504573314019960209430993991942736079677899946779860⟩ ⟨false, 0⟩ ⟨false,
  8199634893510895471578076128638650404134563279457519762519093545464025065648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_49_1600 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8199634893510895471578076128638650404134563279457519762519093545464025065648⟩ ⟨false, 0⟩ ⟨false,
  8029034254925872446662320978529387619356790865289556966317115885351791523132⟩ ⟨false,
  171686871056323516519546128937980532550628086828336804076562454357713287252⟩ = true := by
  decide +kernel

theorem b_49_2000 : bothSeg evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8029034254925872446662320978529387619356790865289556966317115885351791523132⟩ ⟨false,
  171686871056323516519546128937980532550628086828336804076562454357713287252⟩ ⟨false,
  7947419674954082030851253977896068415260629012059292926031698360408604857462⟩ ⟨false,
  253920198953938156633985294076590744062689074580140183070445513052502755412⟩ = true := by
  decide +kernel

theorem b_49_2400 : bothLoop evalE (oGrid.idx 49) (oGrid.dm 49) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 49) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7947419674954082030851253977896068415260629012059292926031698360408604857462⟩ ⟨false,
  253920198953938156633985294076590744062689074580140183070445513052502755412⟩ = true := by
  decide +kernel

theorem o_row_49 : oGrid.row evalE 49 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_49_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_49_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_49_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_49_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_49_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_49_2000).1
    (bothLoop_sound b_49_2400).1))))))

theorem n_row_49 : nGrid.row evalE 49 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_49_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_49_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_49_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_49_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_49_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_49_2000).2 (bothLoop_sound b_49_2400).2))))))

theorem b_50_0 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4337460444818041074077108890246429446296448793688832925310142264329058123792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_50_400 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 400 ⟨false,
  4337460444818041074077108890246429446296448793688832925310142264329058123792⟩ ⟨false, 0⟩ ⟨false,
  6984127553532703020936455622140628851446273285493757042921262150703845426232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_50_800 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 800 ⟨false,
  6984127553532703020936455622140628851446273285493757042921262150703845426232⟩ ⟨false, 0⟩ ⟨false,
  7982765250170712525963092333142986186560905800737275511812056205554509264746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_50_1200 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7982765250170712525963092333142986186560905800737275511812056205554509264746⟩ ⟨false, 0⟩ ⟨false,
  8170851396207179110126787498732611141604324989934060516181633078880572651684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_50_1600 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8170851396207179110126787498732611141604324989934060516181633078880572651684⟩ ⟨false, 0⟩ ⟨false,
  7999979880849562155522468818586582950369304188774804839632544826333810631868⟩ ⟨false,
  171922235345171510813211913067131984644358458604952626945648000814809856230⟩ = true := by
  decide +kernel

theorem b_50_2000 : bothSeg evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7999979880849562155522468818586582950369304188774804839632544826333810631868⟩ ⟨false,
  171922235345171510813211913067131984644358458604952626945648000814809856230⟩ ⟨false,
  7918843422212837749320117291305431319196054729825703719624295240519425418706⟩ ⟨false,
  253681172080808791627400089924664498217596235197335629130842199033997005080⟩ = true := by
  decide +kernel

theorem b_50_2400 : bothLoop evalE (oGrid.idx 50) (oGrid.dm 50) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 50) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7918843422212837749320117291305431319196054729825703719624295240519425418706⟩ ⟨false,
  253681172080808791627400089924664498217596235197335629130842199033997005080⟩ = true := by
  decide +kernel

theorem o_row_50 : oGrid.row evalE 50 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_50_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_50_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_50_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_50_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_50_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_50_2000).1
    (bothLoop_sound b_50_2400).1))))))

theorem n_row_50 : nGrid.row evalE 50 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_50_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_50_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_50_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_50_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_50_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_50_2000).2 (bothLoop_sound b_50_2400).2))))))

theorem b_51_0 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4322084680316188198477693563964854203178852982113232919740771690468152515638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_51_400 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 400 ⟨false,
  4322084680316188198477693563964854203178852982113232919740771690468152515638⟩ ⟨false, 0⟩ ⟨false,
  6959785478907156643799830274224667396632458459930066694199483765087287506186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_51_800 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 800 ⟨false,
  6959785478907156643799830274224667396632458459930066694199483765087287506186⟩ ⟨false, 0⟩ ⟨false,
  7954983657132934845218185020404056790193684169088036752302330593539507493508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_51_1200 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7954983657132934845218185020404056790193684169088036752302330593539507493508⟩ ⟨false, 0⟩ ⟨false,
  8142142767644742180522173127544670263134982001733012402802448639533331546520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_51_1600 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8142142767644742180522173127544670263134982001733012402802448639533331546520⟩ ⟨false, 0⟩ ⟨false,
  7971002717081116327858781640967402903217294367632496701575831383343793273230⟩ ⟨false,
  172155306821359959934624609551863936825928477622054791637714602711212674118⟩ = true := by
  decide +kernel

theorem b_51_2000 : bothSeg evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7971002717081116327858781640967402903217294367632496701575831383343793273230⟩ ⟨false,
  172155306821359959934624609551863936825928477622054791637714602711212674118⟩ ⟨false,
  7890342037863480985114932291120391446967243959842719346860132749806309358634⟩ ⟨false,
  253441861046927782214573450834507351620771741388799598588145814637328526404⟩ = true := by
  decide +kernel

theorem b_51_2400 : bothLoop evalE (oGrid.idx 51) (oGrid.dm 51) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 51) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7890342037863480985114932291120391446967243959842719346860132749806309358634⟩ ⟨false,
  253441861046927782214573450834507351620771741388799598588145814637328526404⟩ = true := by
  decide +kernel

theorem o_row_51 : oGrid.row evalE 51 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_51_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_51_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_51_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_51_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_51_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_51_2000).1
    (bothLoop_sound b_51_2400).1))))))

theorem n_row_51 : nGrid.row evalE 51 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_51_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_51_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_51_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_51_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_51_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_51_2000).2 (bothLoop_sound b_51_2400).2))))))

theorem b_52_0 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4306754082873378387732359524592778979396474795750565049086223143506557338324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_52_400 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 400 ⟨false,
  4306754082873378387732359524592778979396474795750565049086223143506557338324⟩ ⟨false, 0⟩ ⟨false,
  6935510210324317931210317401133703227965918337807296909906485049245116330076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_52_800 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 800 ⟨false,
  6935510210324317931210317401133703227965918337807296909906485049245116330076⟩ ⟨false, 0⟩ ⟨false,
  7927275163843633914643656927768873983829327738973937209449864512432787373814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_52_1200 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7927275163843633914643656927768873983829327738973937209449864512432787373814⟩ ⟨false, 0⟩ ⟨false,
  8113508901561678305852446083360554616074957083051009997467962929507736337588⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_52_1600 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8113508901561678305852446083360554616074957083051009997467962929507736337588⟩ ⟨false, 0⟩ ⟨false,
  7942102611720800337313716510856741360009533275801960725438054156125699495920⟩ ⟨false,
  172386159263899494958024687528639611007312448070363277179805742980275131252⟩ = true := by
  decide +kernel

theorem b_52_2000 : bothSeg evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7942102611720800337313716510856741360009533275801960725438054156125699495920⟩ ⟨false,
  172386159263899494958024687528639611007312448070363277179805742980275131252⟩ ⟨false,
  7861915428395469201172247932909027269804260690563914816876617136326272931862⟩ ⟨false,
  253202329162546004714533961536514861752409360033070703337587809045621191158⟩ = true := by
  decide +kernel

theorem b_52_2400 : bothLoop evalE (oGrid.idx 52) (oGrid.dm 52) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 52) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7861915428395469201172247932909027269804260690563914816876617136326272931862⟩ ⟨false,
  253202329162546004714533961536514861752409360033070703337587809045621191158⟩ = true := by
  decide +kernel

theorem o_row_52 : oGrid.row evalE 52 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_52_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_52_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_52_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_52_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_52_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_52_2000).1
    (bothLoop_sound b_52_2400).1))))))

theorem n_row_52 : nGrid.row evalE 52 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_52_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_52_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_52_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_52_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_52_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_52_2000).2 (bothLoop_sound b_52_2400).2))))))

theorem b_53_0 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4291468501910314371857889063313506808318857586675057925727720976512445057490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_53_400 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 400 ⟨false,
  4291468501910314371857889063313506808318857586675057925727720976512445057490⟩ ⟨false, 0⟩ ⟨false,
  6911301647649094274022053905245268293824166230619330354917482911842547052378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_53_800 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 800 ⟨false,
  6911301647649094274022053905245268293824166230619330354917482911842547052378⟩ ⟨false, 0⟩ ⟨false,
  7899639707668244126919522784634576535624089993405103193787892407011911654362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_53_1200 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7899639707668244126919522784634576535624089993405103193787892407011911654362⟩ ⟨false, 0⟩ ⟨false,
  8084949741837850844840075313949219311972706714075339222813696074586520687372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_53_1600 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8084949741837850844840075313949219311972706714075339222813696074586520687372⟩ ⟨false, 0⟩ ⟨false,
  7913279479428946798805874636439050864941030099761943719493153244848142667840⟩ ⟨false,
  172615858562603471416115432047307178661585928927070067826153826306876828982⟩ = true := by
  decide +kernel

theorem b_53_2000 : bothSeg evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7913279479428946798805874636439050864941030099761943719493153244848142667840⟩ ⟨false,
  172615858562603471416115432047307178661585928927070067826153826306876828982⟩ ⟨false,
  7833563464368320771057373142926567132855636253036413375188516943469267156532⟩ ⟨false,
  252963695364022987992353708527153755549671279747366719276220086603959529804⟩ = true := by
  decide +kernel

theorem b_53_2400 : bothLoop evalE (oGrid.idx 53) (oGrid.dm 53) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 53) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7833563464368320771057373142926567132855636253036413375188516943469267156532⟩ ⟨false,
  252963695364022987992353708527153755549671279747366719276220086603959529804⟩ = true := by
  decide +kernel

theorem o_row_53 : oGrid.row evalE 53 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_53_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_53_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_53_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_53_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_53_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_53_2000).1
    (bothLoop_sound b_53_2400).1))))))

theorem n_row_53 : nGrid.row evalE 53 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_53_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_53_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_53_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_53_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_53_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_53_2000).2 (bothLoop_sound b_53_2400).2))))))

theorem b_54_0 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4276227820942122502177112779374427738116017997320360164110968663578943052320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_54_400 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 400 ⟨false,
  4276227820942122502177112779374427738116017997320360164110968663578943052320⟩ ⟨false, 0⟩ ⟨false,
  6887159504187220772085067574759083660822817516414252612607203055788989442770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_54_800 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 800 ⟨false,
  6887159504187220772085067574759083660822817516414252612607203055788989442770⟩ ⟨false, 0⟩ ⟨false,
  7872076983772628791397735984534530681623751010247291813532230243446200348406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_54_1200 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7872076983772628791397735984534530681623751010247291813532230243446200348406⟩ ⟨false, 0⟩ ⟨false,
  8056464972906742593844710022803862866994405339014351316408426877943486702114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_54_1600 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8056464972906742593844710022803862866994405339014351316408426877943486702114⟩ ⟨false, 0⟩ ⟨false,
  7884533169278384672134090245732971279822718642774775842343436970549594903308⟩ ⟨false,
  172844628342776719350530984852971040249929716355639390060232412202585013104⟩ = true := by
  decide +kernel

theorem b_54_2000 : bothSeg evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7884533169278384672134090245732971279822718642774775842343436970549594903308⟩ ⟨false,
  172844628342776719350530984852971040249929716355639390060232412202585013104⟩ ⟨false,
  7805286007513522287420416730618862050067723909990279722295103855384024861762⟩ ⟨false,
  252726079300741251372404413160593649096361036012253110318833232565138040866⟩ = true := by
  decide +kernel

theorem b_54_2400 : bothLoop evalE (oGrid.idx 54) (oGrid.dm 54) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 54) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7805286007513522287420416730618862050067723909990279722295103855384024861762⟩ ⟨false,
  252726079300741251372404413160593649096361036012253110318833232565138040866⟩ = true := by
  decide +kernel

theorem o_row_54 : oGrid.row evalE 54 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_54_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_54_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_54_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_54_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_54_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_54_2000).1
    (bothLoop_sound b_54_2400).1))))))

theorem n_row_54 : nGrid.row evalE 54 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_54_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_54_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_54_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_54_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_54_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_54_2000).2 (bothLoop_sound b_54_2400).2))))))

theorem b_55_0 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4261031906028693348775387441015481723481314718918305360416849256702385074520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_55_400 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 400 ⟨false,
  4261031906028693348775387441015481723481314718918305360416849256702385074520⟩ ⟨false, 0⟩ ⟨false,
  6863083659703308161503205260785058595590550610991720232711398649290362257624⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_55_800 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 800 ⟨false,
  6863083659703308161503205260785058595590550610991720232711398649290362257624⟩ ⟨false, 0⟩ ⟨false,
  7844586863494861667698041997200254395196869132128621469204501271078136043824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_55_1200 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7844586863494861667698041997200254395196869132128621469204501271078136043824⟩ ⟨false, 0⟩ ⟨false,
  8028054496371561248909675072375939374788821441210969660477336481099290581556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_55_1600 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8028054496371561248909675072375939374788821441210969660477336481099290581556⟩ ⟨false, 0⟩ ⟨false,
  7855863234341103241903361293572761495960818818285810694437399808315367048146⟩ ⟨false,
  173071403592296585333546883375734476355166604291170697559082892516809665832⟩ = true := by
  decide +kernel

theorem b_55_2000 : bothSeg evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7855863234341103241903361293572761495960818818285810694437399808315367048146⟩ ⟨false,
  173071403592296585333546883375734476355166604291170697559082892516809665832⟩ ⟨false,
  7777082586610084566916866540321439545384239595233345343164567250645353492942⟩ ⟨false,
  252488543614444094798416994850034096084090152595861245563699056076412846372⟩ = true := by
  decide +kernel

theorem b_55_2400 : bothLoop evalE (oGrid.idx 55) (oGrid.dm 55) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 55) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7777082586610084566916866540321439545384239595233345343164567250645353492942⟩ ⟨false,
  252488543614444094798416994850034096084090152595861245563699056076412846372⟩ = true := by
  decide +kernel

theorem o_row_55 : oGrid.row evalE 55 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_55_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_55_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_55_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_55_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_55_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_55_2000).1
    (bothLoop_sound b_55_2400).1))))))

theorem n_row_55 : nGrid.row evalE 55 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_55_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_55_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_55_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_55_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_55_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_55_2000).2 (bothLoop_sound b_55_2400).2))))))

theorem b_56_0 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4245880659745859634658155309624179396217691945726712104268628669723237575590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_56_400 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 400 ⟨false,
  4245880659745859634658155309624179396217691945726712104268628669723237575590⟩ ⟨false, 0⟩ ⟨false,
  6839073998480030001168392093079287602488769923893962842597455636141459727344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_56_800 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 800 ⟨false,
  6839073998480030001168392093079287602488769923893962842597455636141459727344⟩ ⟨false, 0⟩ ⟨false,
  7817169263335024523037046004714866685631208704151007018078106821997379119644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_56_1200 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7817169263335024523037046004714866685631208704151007018078106821997379119644⟩ ⟨false, 0⟩ ⟨false,
  7999718200095952071858991145682228173259894194377977386913060145374125653480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_56_1600 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7999718200095952071858991145682228173259894194377977386913060145374125653480⟩ ⟨false, 0⟩ ⟨false,
  7827269979329300536859909982984510052790047725298321453381627610927958159862⟩ ⟨false,
  173295730334545409335272430789977958164106070190481807779996964220016625554⟩ = true := by
  decide +kernel

theorem b_56_2000 : bothSeg evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7827269979329300536859909982984510052790047725298321453381627610927958159862⟩ ⟨false,
  173295730334545409335272430789977958164106070190481807779996964220016625554⟩ ⟨false,
  7748953534685493993793572938517299366451472161897323639696579938033727742488⟩ ⟨false,
  252250468831771119047975732446879246187582650393383066286802584155681172384⟩ = true := by
  decide +kernel

theorem b_56_2400 : bothLoop evalE (oGrid.idx 56) (oGrid.dm 56) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 56) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7748953534685493993793572938517299366451472161897323639696579938033727742488⟩ ⟨false,
  252250468831771119047975732446879246187582650393383066286802584155681172384⟩ = true := by
  decide +kernel

theorem o_row_56 : oGrid.row evalE 56 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_56_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_56_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_56_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_56_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_56_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_56_2000).1
    (bothLoop_sound b_56_2400).1))))))

theorem n_row_56 : nGrid.row evalE 56 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_56_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_56_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_56_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_56_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_56_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_56_2000).2 (bothLoop_sound b_56_2400).2))))))

theorem b_57_0 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4230773910108201229207522126779215427176298344706495956090692952982195469472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_57_400 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 400 ⟨false,
  4230773910108201229207522126779215427176298344706495956090692952982195469472⟩ ⟨false, 0⟩ ⟨false,
  6815130371120068172702598936415072704659505000962045123366838788441035418426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_57_800 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 800 ⟨false,
  6815130371120068172702598936415072704659505000962045123366838788441035418426⟩ ⟨false, 0⟩ ⟨false,
  7789824022009376154470129616517342982378619329705483936643282085427255998852⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_57_1200 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7789824022009376154470129616517342982378619329705483936643282085427255998852⟩ ⟨false, 0⟩ ⟨false,
  7971455948076271052066653030627220466018700752330719808946149729089490280824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_57_1600 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7971455948076271052066653030627220466018700752330719808946149729089490280824⟩ ⟨false, 0⟩ ⟨false,
  7798753009231249722180142483020182321098065316397813387471805069645904552244⟩ ⟨false,
  173518937881072854423848662499983616115940679437413821941522446012136113572⟩ = true := by
  decide +kernel

theorem b_57_2000 : bothSeg evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7798753009231249722180142483020182321098065316397813387471805069645904552244⟩ ⟨false,
  173518937881072854423848662499983616115940679437413821941522446012136113572⟩ ⟨false,
  7720898446569188049139207567642543959028314117767688645237743924890171986286⟩ ⟨false,
  252013317480176050403405065495276092790974769971634216867577044392489993894⟩ = true := by
  decide +kernel

theorem b_57_2400 : bothLoop evalE (oGrid.idx 57) (oGrid.dm 57) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 57) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7720898446569188049139207567642543959028314117767688645237743924890171986286⟩ ⟨false,
  252013317480176050403405065495276092790974769971634216867577044392489993894⟩ = true := by
  decide +kernel

theorem o_row_57 : oGrid.row evalE 57 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_57_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_57_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_57_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_57_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_57_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_57_2000).1
    (bothLoop_sound b_57_2400).1))))))

theorem n_row_57 : nGrid.row evalE 57 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_57_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_57_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_57_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_57_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_57_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_57_2000).2 (bothLoop_sound b_57_2400).2))))))

theorem b_58_0 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4215711580320726637362556119485387265086839385913217215801699058462997025558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_58_400 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 400 ⟨false,
  4215711580320726637362556119485387265086839385913217215801699058462997025558⟩ ⟨false, 0⟩ ⟨false,
  6791252559320926332078291139205509957103037432020753727150972701985222532194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_58_800 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 800 ⟨false,
  6791252559320926332078291139205509957103037432020753727150972701985222532194⟩ ⟨false, 0⟩ ⟨false,
  7762550911937045610844504582414357297529351549539621517492390912345436016338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_58_1200 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7762550911937045610844504582414357297529351549539621517492390912345436016338⟩ ⟨false, 0⟩ ⟨false,
  7943267521392387146842592645888248338891135721111839708162861346016774976896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_58_1600 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7943267521392387146842592645888248338891135721111839708162861346016774976896⟩ ⟨false, 0⟩ ⟨false,
  7770311984269185689800440055725092103083672015415440396930208310508060897050⟩ ⟨false,
  173740969981658674845162666464259264378069195670363761059236996988551601646⟩ = true := by
  decide +kernel

theorem b_58_2000 : bothSeg evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7770311984269185689800440055725092103083672015415440396930208310508060897050⟩ ⟨false,
  173740969981658674845162666464259264378069195670363761059236996988551601646⟩ ⟨false,
  7692916971692387045945339691288923554671896821922018165074388663717896633962⟩ ⟨false,
  251777044003532021806523260831241945476488345654463603436104346767815545768⟩ = true := by
  decide +kernel

theorem b_58_2400 : bothLoop evalE (oGrid.idx 58) (oGrid.dm 58) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 58) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7692916971692387045945339691288923554671896821922018165074388663717896633962⟩ ⟨false,
  251777044003532021806523260831241945476488345654463603436104346767815545768⟩ = true := by
  decide +kernel

theorem o_row_58 : oGrid.row evalE 58 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_58_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_58_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_58_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_58_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_58_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_58_2000).1
    (bothLoop_sound b_58_2400).1))))))

theorem n_row_58 : nGrid.row evalE 58 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_58_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_58_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_58_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_58_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_58_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_58_2000).2 (bothLoop_sound b_58_2400).2))))))

theorem b_59_0 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4200693555208590403263774316455701640040441774692354489051281589810197437010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_59_400 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 400 ⟨false,
  4200693555208590403263774316455701640040441774692354489051281589810197437010⟩ ⟨false, 0⟩ ⟨false,
  6767440477724437037483342050949685685154908302306170825482204650202743484042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_59_800 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 800 ⟨false,
  6767440477724437037483342050949685685154908302306170825482204650202743484042⟩ ⟨false, 0⟩ ⟨false,
  7735349879809696031926514157338440767395432819913812900132621266922862652450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_59_1200 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7735349879809696031926514157338440767395432819913812900132621266922862652450⟩ ⟨false, 0⟩ ⟨false,
  7915152840790492405784486363407570037520747075449097758103459621720049195248⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_59_1600 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7915152840790492405784486363407570037520747075449097758103459621720049195248⟩ ⟨false, 0⟩ ⟨false,
  7741946917271492870708375350978461032093534562332853323931250774365931785086⟩ ⟨false,
  173961330322823482776507729157705801211278782727392283807713329232362466008⟩ = true := by
  decide +kernel

theorem b_59_2000 : bothSeg evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7741946917271492870708375350978461032093534562332853323931250774365931785086⟩ ⟨false,
  173961330322823482776507729157705801211278782727392283807713329232362466008⟩ ⟨false,
  7665009120623402414237602059934032527355431498472489198278150635235666952216⟩ ⟨false,
  251541663640445214588869605287691615115592375661206079972075412365970301262⟩ = true := by
  decide +kernel

theorem b_59_2400 : bothLoop evalE (oGrid.idx 59) (oGrid.dm 59) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 59) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7665009120623402414237602059934032527355431498472489198278150635235666952216⟩ ⟨false,
  251541663640445214588869605287691615115592375661206079972075412365970301262⟩ = true := by
  decide +kernel

theorem o_row_59 : oGrid.row evalE 59 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_59_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_59_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_59_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_59_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_59_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_59_2000).1
    (bothLoop_sound b_59_2400).1))))))

theorem n_row_59 : nGrid.row evalE 59 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_59_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_59_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_59_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_59_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_59_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_59_2000).2 (bothLoop_sound b_59_2400).2))))))

end SandierSerfaty.CertData.Box
