/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 312–323

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_312_0 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 312) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1547121925905304106173118805635875618409821359934239124752014829494304233488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_312_400 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 312) oGrid.kl oGrid.kr 400 400 ⟨false,
  1547121925905304106173118805635875618409821359934239124752014829494304233488⟩ ⟨false, 0⟩ ⟨false,
  2489820878128897208726625414895559385779379024015911041095250711669818558940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_312_800 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 312) oGrid.kl oGrid.kr 400 800 ⟨false,
  2489820878128897208726625414895559385779379024015911041095250711669818558940⟩ ⟨false, 0⟩ ⟨false,
  2803393173292710364505665536850148772256803791748386218243885004969005885692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_312_1200 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 312) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2803393173292710364505665536850148772256803791748386218243885004969005885692⟩ ⟨false, 0⟩ ⟨false,
  2793468608945812448927074826688051235158997051637515038045424660884597286604⟩ ⟨false,
  32016106243807248988058614585359438766669767316557404373756861820403944882⟩ = true := by
  decide +kernel

theorem b_312_1600 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 312) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2793468608945812448927074826688051235158997051637515038045424660884597286604⟩ ⟨false,
  32016106243807248988058614585359438766669767316557404373756861820403944882⟩ ⟨false,
  2634132429096694524070728233652670897483633431260683400926237017341922115190⟩ ⟨false,
  191352286092925173844405207620739776442033387693389041492944505363079116296⟩ = true := by
  decide +kernel

theorem b_312_2000 : bothSeg evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 312) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2634132429096694524070728233652670897483633431260683400926237017341922115190⟩ ⟨false,
  191352286092925173844405207620739776442033387693389041492944505363079116296⟩ ⟨false,
  2627571814879523420783426043541141414172075684562072004591641732672363113118⟩ ⟨false,
  203995686304627879777428554028823913530625708086560659515441829554343545274⟩ = true := by
  decide +kernel

theorem b_312_2400 : bothLoop evalE (oGrid.idx 312) (oGrid.dm 312) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 312) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2627571814879523420783426043541141414172075684562072004591641732672363113118⟩ ⟨false,
  203995686304627879777428554028823913530625708086560659515441829554343545274⟩ = true := by
  decide +kernel

theorem o_row_312 : oGrid.row evalE 312 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_312_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_312_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_312_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_312_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_312_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_312_2000).1
    (bothLoop_sound b_312_2400).1))))))

theorem n_row_312 : nGrid.row evalE 312 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_312_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_312_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_312_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_312_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_312_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_312_2000).2 (bothLoop_sound b_312_2400).2))))))

theorem b_313_0 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 313) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1540251698260111508796642472909806263554195734637012843681284096393302373216⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_313_400 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 313) oGrid.kl oGrid.kr 400 400 ⟨false,
  1540251698260111508796642472909806263554195734637012843681284096393302373216⟩ ⟨false, 0⟩ ⟨false,
  2478574399539808522794560568852270141852825453700194728031220387562893742290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_313_800 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 313) oGrid.kl oGrid.kr 400 800 ⟨false,
  2478574399539808522794560568852270141852825453700194728031220387562893742290⟩ ⟨false, 0⟩ ⟨false,
  2790331307956822888136322620168579686647153793831992735049265423885770319954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_313_1200 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 313) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2790331307956822888136322620168579686647153793831992735049265423885770319954⟩ ⟨false, 0⟩ ⟨false,
  2780093716669350530445881159551209611269024701073905580302082864170334671086⟩ ⟨false,
  32020215628607793044734577656847706910225645193904105423786193452772109306⟩ = true := by
  decide +kernel

theorem b_313_1600 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 313) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2780093716669350530445881159551209611269024701073905580302082864170334671086⟩ ⟨false,
  32020215628607793044734577656847706910225645193904105423786193452772109306⟩ ⟨false,
  2620803673845568912672898828288825404788318974543799369173397991183008358174⟩ ⟨false,
  191310258452389410817716908919231913390931371724010316552471066440098422218⟩ = true := by
  decide +kernel

theorem b_313_2000 : bothSeg evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 313) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2620803673845568912672898828288825404788318974543799369173397991183008358174⟩ ⟨false,
  191310258452389410817716908919231913390931371724010316552471066440098422218⟩ ⟨false,
  2614426053269545002849994363604371045026408953493129781882689051422009888110⟩ ⟨false,
  203821935960390677324386324333324064233036526330437756208993443313983944286⟩ = true := by
  decide +kernel

theorem b_313_2400 : bothLoop evalE (oGrid.idx 313) (oGrid.dm 313) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 313) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2614426053269545002849994363604371045026408953493129781882689051422009888110⟩ ⟨false,
  203821935960390677324386324333324064233036526330437756208993443313983944286⟩ = true := by
  decide +kernel

theorem o_row_313 : oGrid.row evalE 313 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_313_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_313_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_313_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_313_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_313_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_313_2000).1
    (bothLoop_sound b_313_2400).1))))))

theorem n_row_313 : nGrid.row evalE 313 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_313_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_313_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_313_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_313_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_313_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_313_2000).2 (bothLoop_sound b_313_2400).2))))))

theorem b_314_0 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 314) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1533403969587525058131770460297481588464139928272883399253551529977348641024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_314_400 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 314) oGrid.kl oGrid.kr 400 400 ⟨false,
  1533403969587525058131770460297481588464139928272883399253551529977348641024⟩ ⟨false, 0⟩ ⟨false,
  2467364019822097032544538186876983843979424039431137411735539100263718712044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_314_800 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 314) oGrid.kl oGrid.kr 400 800 ⟨false,
  2467364019822097032544538186876983843979424039431137411735539100263718712044⟩ ⟨false, 0⟩ ⟨false,
  2777311168440510120150876626376062520892717208435346068959934665245865067220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_314_1200 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 314) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2777311168440510120150876626376062520892717208435346068959934665245865067220⟩ ⟨false, 0⟩ ⟨false,
  2766757366248508584588992828935901517560965944163686025556200305036702931998⟩ ⟨false,
  32029877566342306905096555264724353278225814025637385137053266396841322152⟩ = true := by
  decide +kernel

theorem b_314_1600 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 314) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2766757366248508584588992828935901517560965944163686025556200305036702931998⟩ ⟨false,
  32029877566342306905096555264724353278225814025637385137053266396841322152⟩ ⟨false,
  2607519719079029018919532719157908540416807496985303633097566027719780156060⟩ ⟨false,
  191267524735821872574556665042717330422384261204019777595687543713764098090⟩ = true := by
  decide +kernel

theorem b_314_2000 : bothSeg evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 314) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2607519719079029018919532719157908540416807496985303633097566027719780156060⟩ ⟨false,
  191267524735821872574556665042717330422384261204019777595687543713764098090⟩ ⟨false,
  2601322896299982909626064840429316971510810602522572317889070395180954004948⟩ ⟨false,
  203648195677746893170811265667656051132820331363717476345291894762647314996⟩ = true := by
  decide +kernel

theorem b_314_2400 : bothLoop evalE (oGrid.idx 314) (oGrid.dm 314) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 314) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2601322896299982909626064840429316971510810602522572317889070395180954004948⟩ ⟨false,
  203648195677746893170811265667656051132820331363717476345291894762647314996⟩ = true := by
  decide +kernel

theorem o_row_314 : oGrid.row evalE 314 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_314_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_314_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_314_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_314_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_314_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_314_2000).1
    (bothLoop_sound b_314_2400).1))))))

theorem n_row_314 : nGrid.row evalE 314 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_314_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_314_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_314_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_314_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_314_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_314_2000).2 (bothLoop_sound b_314_2400).2))))))

theorem b_315_0 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 315) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1526578690923753687104294137503002998297105000390751273218103742010140711740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_315_400 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 315) oGrid.kl oGrid.kr 400 400 ⟨false,
  1526578690923753687104294137503002998297105000390751273218103742010140711740⟩ ⟨false, 0⟩ ⟨false,
  2456189666271349029560046892116698994314833414371540389315231509042874554546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_315_800 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 315) oGrid.kl oGrid.kr 400 800 ⟨false,
  2456189666271349029560046892116698994314833414371540389315231509042874554546⟩ ⟨false, 0⟩ ⟨false,
  2764332671790307253744623777484669231050905412841420852762119489700753650480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_315_1200 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 315) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2764332671790307253744623777484669231050905412841420852762119489700753650480⟩ ⟨false, 0⟩ ⟨false,
  2753458894460407522590817243596724841127953521092433569008192273578567926858⟩ ⟨false,
  32045693155564034229793281039167582602242151485911397245717232083835523170⟩ = true := by
  decide +kernel

theorem b_315_1600 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 315) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2753458894460407522590817243596724841127953521092433569008192273578567926858⟩ ⟨false,
  32045693155564034229793281039167582602242151485911397245717232083835523170⟩ ⟨false,
  2594280194245269656415871674593132031193636492397673848155791074400820784942⟩ ⟨false,
  191224393370701900404738850042760392536559180180671118098118431261582665086⟩ = true := by
  decide +kernel

theorem b_315_2000 : bothSeg evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 315) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2594280194245269656415871674593132031193636492397673848155791074400820784942⟩ ⟨false,
  191224393370701900404738850042760392536559180180671118098118431261582665086⟩ ⟨false,
  2588261976857900424020506135490369511890850164292837222982874828648095908960⟩ ⟨false,
  203474885297434040208121269672309972574678096574015981396376445569639001654⟩ = true := by
  decide +kernel

theorem b_315_2400 : bothLoop evalE (oGrid.idx 315) (oGrid.dm 315) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 315) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2588261976857900424020506135490369511890850164292837222982874828648095908960⟩ ⟨false,
  203474885297434040208121269672309972574678096574015981396376445569639001654⟩ = true := by
  decide +kernel

theorem o_row_315 : oGrid.row evalE 315 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_315_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_315_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_315_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_315_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_315_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_315_2000).1
    (bothLoop_sound b_315_2400).1))))))

theorem n_row_315 : nGrid.row evalE 315 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_315_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_315_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_315_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_315_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_315_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_315_2000).2 (bothLoop_sound b_315_2400).2))))))

theorem b_316_0 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 316) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1519775816694596714845750164317016571646948479982979285761351963028377200332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_316_400 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 316) oGrid.kl oGrid.kr 400 400 ⟨false,
  1519775816694596714845750164317016571646948479982979285761351963028377200332⟩ ⟨false, 0⟩ ⟨false,
  2445051266270073917534671002615127816293114433358079708543908628236437177474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_316_800 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 316) oGrid.kl oGrid.kr 400 800 ⟨false,
  2445051266270073917534671002615127816293114433358079708543908628236437177474⟩ ⟨false, 0⟩ ⟨false,
  2751395753876470865578219384056929177399531133411120254211889863387674853508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_316_1200 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 316) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2751395753876470865578219384056929177399531133411120254211889863387674853508⟩ ⟨false, 0⟩ ⟨false,
  2740198366564501370914412869117558182090462592965009511344832146585981219418⟩ ⟨false,
  32067691706624683230246903851846450982771491800094232513299755669885748910⟩ = true := by
  decide +kernel

theorem b_316_1600 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 316) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2740198366564501370914412869117558182090462592965009511344832146585981219418⟩ ⟨false,
  32067691706624683230246903851846450982771491800094232513299755669885748910⟩ ⟨false,
  2581085192220748012234607702161797782465325550928513388427540388261907336442⟩ ⟨false,
  191180866050378041910052070807606850607908533836590355430591513993959631886⟩ = true := by
  decide +kernel

theorem b_316_2000 : bothSeg evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 316) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2581085192220748012234607702161797782465325550928513388427540388261907336442⟩ ⟨false,
  191180866050378041910052070807606850607908533836590355430591513993959631886⟩ ⟨false,
  2575243346552065323011328350364439946370557709775636051027717141980229255286⟩ ⟨false,
  203301921111678179638581024789081493827177772407844726022104031489347772806⟩ = true := by
  decide +kernel

theorem b_316_2400 : bothLoop evalE (oGrid.idx 316) (oGrid.dm 316) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 316) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2575243346552065323011328350364439946370557709775636051027717141980229255286⟩ ⟨false,
  203301921111678179638581024789081493827177772407844726022104031489347772806⟩ = true := by
  decide +kernel

theorem o_row_316 : oGrid.row evalE 316 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_316_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_316_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_316_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_316_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_316_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_316_2000).1
    (bothLoop_sound b_316_2400).1))))))

theorem n_row_316 : nGrid.row evalE 316 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_316_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_316_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_316_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_316_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_316_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_316_2000).2 (bothLoop_sound b_316_2400).2))))))

theorem b_317_0 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 317) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1512995271305460039074386242629758464831347987989964490493701781905902682582⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_317_400 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 317) oGrid.kl oGrid.kr 400 400 ⟨false,
  1512995271305460039074386242629758464831347987989964490493701781905902682582⟩ ⟨false, 0⟩ ⟨false,
  2433948717780390126509106736690360091091268487823043138536619222054872990330⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_317_800 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 317) oGrid.kl oGrid.kr 400 800 ⟨false,
  2433948717780390126509106736690360091091268487823043138536619222054872990330⟩ ⟨false, 0⟩ ⟨false,
  2738500329771995122913157154463476114437769501744136983658703460592951780022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_317_1200 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 317) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2738500329771995122913157154463476114437769501744136983658703460592951780022⟩ ⟨false, 0⟩ ⟨false,
  2726975547101338541109631170307931826922078322409506662613559949460606571448⟩ ⟨false,
  32095775547915142780664783168120654361858811471043284549052599233095229022⟩ = true := by
  decide +kernel

theorem b_317_1600 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 317) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2726975547101338541109631170307931826922078322409506662613559949460606571448⟩ ⟨false,
  32095775547915142780664783168120654361858811471043284549052599233095229022⟩ ⟨false,
  2567934666498481778365047385237182890769877319794016513426333977509367062712⟩ ⟨false,
  191136656150771905525248568238869590514059814086533433736278571184334737758⟩ = true := by
  decide +kernel

theorem b_317_2000 : bothSeg evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 317) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2567934666498481778365047385237182890769877319794016513426333977509367062712⟩ ⟨false,
  191136656150771905525248568238869590514059814086533433736278571184334737758⟩ ⟨false,
  2562266957124568236016718866750203485070483018901322853678425594933658959196⟩ ⟨false,
  203129170044348449593910744212005733440530275034011810591722354885421736848⟩ = true := by
  decide +kernel

theorem b_317_2400 : bothLoop evalE (oGrid.idx 317) (oGrid.dm 317) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 317) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2562266957124568236016718866750203485070483018901322853678425594933658959196⟩ ⟨false,
  203129170044348449593910744212005733440530275034011810591722354885421736848⟩ = true := by
  decide +kernel

theorem o_row_317 : oGrid.row evalE 317 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_317_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_317_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_317_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_317_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_317_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_317_2000).1
    (bothLoop_sound b_317_2400).1))))))

theorem n_row_317 : nGrid.row evalE 317 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_317_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_317_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_317_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_317_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_317_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_317_2000).2 (bothLoop_sound b_317_2400).2))))))

theorem b_318_0 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 318) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1506237003850181231717529035843536684116989915659118134443613303469772598532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_318_400 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 318) oGrid.kl oGrid.kr 400 400 ⟨false,
  1506237003850181231717529035843536684116989915659118134443613303469772598532⟩ ⟨false, 0⟩ ⟨false,
  2422881953514454384810045381125417293959858398743271874384868716344343492106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_318_800 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 318) oGrid.kl oGrid.kr 400 800 ⟨false,
  2422881953514454384810045381125417293959858398743271874384868716344343492106⟩ ⟨false, 0⟩ ⟨false,
  2725646218511109865041052275862092512906320760233783779977581032774359404888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_318_1200 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 318) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2725646218511109865041052275862092512906320760233783779977581032774359404888⟩ ⟨false, 0⟩ ⟨false,
  2713790211422065360024550825387597560059226391168499908202273893038739189560⟩ ⟨false,
  32129992068655092315322987505637793138147067954310309656721204525091086842⟩ = true := by
  decide +kernel

theorem b_318_1600 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 318) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2713790211422065360024550825387597560059226391168499908202273893038739189560⟩ ⟨false,
  32129992068655092315322987505637793138147067954310309656721204525091086842⟩ ⟨false,
  2554828492758988725199065448062774691738455527790156480523539577175112265810⟩ ⟨false,
  191091710731731727140808364830460661458917931332653737335455520388718010592⟩ = true := by
  decide +kernel

theorem b_318_2000 : bothSeg evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 318) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2554828492758988725199065448062774691738455527790156480523539577175112265810⟩ ⟨false,
  191091710731731727140808364830460661458917931332653737335455520388718010592⟩ ⟨false,
  2549332608177705257154657720216402801783802918818429602759905313700333029564⟩ ⟨false,
  202956742655140171179312418272793121779952737220823186741281944439094001458⟩ = true := by
  decide +kernel

theorem b_318_2400 : bothLoop evalE (oGrid.idx 318) (oGrid.dm 318) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 318) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2549332608177705257154657720216402801783802918818429602759905313700333029564⟩ ⟨false,
  202956742655140171179312418272793121779952737220823186741281944439094001458⟩ = true := by
  decide +kernel

theorem o_row_318 : oGrid.row evalE 318 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_318_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_318_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_318_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_318_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_318_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_318_2000).1
    (bothLoop_sound b_318_2400).1))))))

theorem n_row_318 : nGrid.row evalE 318 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_318_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_318_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_318_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_318_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_318_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_318_2000).2 (bothLoop_sound b_318_2400).2))))))

theorem b_319_0 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 319) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1499500956865447936323094403299855731411617156050625434515055584480469850038⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_319_400 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 319) oGrid.kl oGrid.kr 400 400 ⟨false,
  1499500956865447936323094403299855731411617156050625434515055584480469850038⟩ ⟨false, 0⟩ ⟨false,
  2411850874129971870675685733961605731165168198945607557190887579948724806928⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_319_800 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 319) oGrid.kl oGrid.kr 400 800 ⟨false,
  2411850874129971870675685733961605731165168198945607557190887579948724806928⟩ ⟨false, 0⟩ ⟨false,
  2712833444984496122599915800708869958873350714645717006379370303974335068116⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_319_1200 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 319) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2712833444984496122599915800708869958873350714645717006379370303974335068116⟩ ⟨false, 0⟩ ⟨false,
  2700642169133995401673039491788296817343800970314851590824851276148647089202⟩ ⟨false,
  32170714025246131502854289278335021058660910326009502033980959029659033712⟩ = true := by
  decide +kernel

theorem b_319_1600 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 319) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2700642169133995401673039491788296817343800970314851590824851276148647089202⟩ ⟨false,
  32170714025246131502854289278335021058660910326009502033980959029659033712⟩ ⟨false,
  2541766567894742584994151642767127863321251264013800364695805858806000164702⟩ ⟨false,
  191046315264498948181742138299503975081210616627060728163026376372305958212⟩ = true := by
  decide +kernel

theorem b_319_2000 : bothSeg evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 319) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2541766567894742584994151642767127863321251264013800364695805858806000164702⟩ ⟨false,
  191046315264498948181742138299503975081210616627060728163026376372305958212⟩ ⟨false,
  2536440202516859548580459116994215969137217034837764128371574988244712102680⟩ ⟨false,
  202784634119770423250746689576192037181665333107418791356079107410721094414⟩ = true := by
  decide +kernel

theorem b_319_2400 : bothLoop evalE (oGrid.idx 319) (oGrid.dm 319) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 319) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2536440202516859548580459116994215969137217034837764128371574988244712102680⟩ ⟨false,
  202784634119770423250746689576192037181665333107418791356079107410721094414⟩ = true := by
  decide +kernel

theorem o_row_319 : oGrid.row evalE 319 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_319_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_319_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_319_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_319_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_319_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_319_2000).1
    (bothLoop_sound b_319_2400).1))))))

theorem n_row_319 : nGrid.row evalE 319 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_319_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_319_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_319_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_319_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_319_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_319_2000).2 (bothLoop_sound b_319_2400).2))))))

theorem b_320_0 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 320) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1492787081048939448774491960105002714802655112735347903439888444731208798516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_320_400 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 320) oGrid.kl oGrid.kr 400 400 ⟨false,
  1492787081048939448774491960105002714802655112735347903439888444731208798516⟩ ⟨false, 0⟩ ⟨false,
  2400855402170630788594603151253730984678676173582933303046509583821895225710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_320_800 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 320) oGrid.kl oGrid.kr 400 800 ⟨false,
  2400855402170630788594603151253730984678676173582933303046509583821895225710⟩ ⟨false, 0⟩ ⟨false,
  2700061874063766440089219095142276903210622860809482717807072433973138206796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_320_1200 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 320) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2700061874063766440089219095142276903210622860809482717807072433973138206796⟩ ⟨false, 0⟩ ⟨false,
  2687531191310737892011681285645373164492403663738187264415435664311824862702⟩ ⟨false,
  32217939854914505611080660894456864812344192385865752329904964675029377776⟩ = true := by
  decide +kernel

theorem b_320_1600 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 320) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2687531191310737892011681285645373164492403663738187264415435664311824862702⟩ ⟨false,
  32217939854914505611080660894456864812344192385865752329904964675029377776⟩ ⟨false,
  2528748915622158024602578863686177740482689429434822365392498333848425111924⟩ ⟨false,
  191000215543494373020183082853652288822058426689230651352842295138429128554⟩ = true := by
  decide +kernel

theorem b_320_2000 : bothSeg evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 320) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2528748915622158024602578863686177740482689429434822365392498333848425111924⟩ ⟨false,
  191000215543494373020183082853652288822058426689230651352842295138429128554⟩ ⟨false,
  2523589760754931863492406485907216624926013381804492590967000290993852913158⟩ ⟨false,
  202612346353475890801249617966438200999676217687980802448655405359437651006⟩ = true := by
  decide +kernel

theorem b_320_2400 : bothLoop evalE (oGrid.idx 320) (oGrid.dm 320) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 320) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2523589760754931863492406485907216624926013381804492590967000290993852913158⟩ ⟨false,
  202612346353475890801249617966438200999676217687980802448655405359437651006⟩ = true := by
  decide +kernel

theorem o_row_320 : oGrid.row evalE 320 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_320_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_320_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_320_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_320_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_320_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_320_2000).1
    (bothLoop_sound b_320_2400).1))))))

theorem n_row_320 : nGrid.row evalE 320 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_320_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_320_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_320_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_320_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_320_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_320_2000).2 (bothLoop_sound b_320_2400).2))))))

theorem b_321_0 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 321) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1486095289701086537073903478697579110503714015024584547399209636940584694292⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_321_400 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 321) oGrid.kl oGrid.kr 400 400 ⟨false,
  1486095289701086537073903478697579110503714015024584547399209636940584694292⟩ ⟨false, 0⟩ ⟨false,
  2389895431539563763285674450635744796702581809304862754444517476130745995994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_321_800 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 321) oGrid.kl oGrid.kr 400 800 ⟨false,
  2389895431539563763285674450635744796702581809304862754444517476130745995994⟩ ⟨false, 0⟩ ⟨false,
  2687331351301775036873390522408518225276437796894395617451580056796400583982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_321_1200 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 321) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2687331351301775036873390522408518225276437796894395617451580056796400583982⟩ ⟨false, 0⟩ ⟨false,
  2674457051066347955953552200229462345463491958077598291710352946203237432354⟩ ⟨false,
  32271737854164388187237697855326694180229321431568089879225982299205741618⟩ = true := by
  decide +kernel

theorem b_321_1600 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 321) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2674457051066347955953552200229462345463491958077598291710352946203237432354⟩ ⟨false,
  32271737854164388187237697855326694180229321431568089879225982299205741618⟩ ⟨false,
  2515775325204161556756789299448107274442180948248393926452625960296259314498⟩ ⟨false,
  190953463716350787384000598636681765201540331260772455136952968206183859474⟩ = true := by
  decide +kernel

theorem b_321_2000 : bothSeg evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 321) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2515775325204161556756789299448107274442180948248393926452625960296259314498⟩ ⟨false,
  190953463716350787384000598636681765201540331260772455136952968206183859474⟩ ⟨false,
  2510781005640821978046587784921677787824060578911708882219984198025683072352⟩ ⟨false,
  202440502439973089381179350662837411665542591171527708111192220257962421626⟩ = true := by
  decide +kernel

theorem b_321_2400 : bothLoop evalE (oGrid.idx 321) (oGrid.dm 321) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 321) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2510781005640821978046587784921677787824060578911708882219984198025683072352⟩ ⟨false,
  202440502439973089381179350662837411665542591171527708111192220257962421626⟩ = true := by
  decide +kernel

theorem o_row_321 : oGrid.row evalE 321 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_321_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_321_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_321_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_321_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_321_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_321_2000).1
    (bothLoop_sound b_321_2400).1))))))

theorem n_row_321 : nGrid.row evalE 321 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_321_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_321_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_321_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_321_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_321_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_321_2000).2 (bothLoop_sound b_321_2400).2))))))

theorem b_322_0 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 322) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1479425555859368060919018194444480807135054790559887415861298109249784584682⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_322_400 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 322) oGrid.kl oGrid.kr 400 400 ⟨false,
  1479425555859368060919018194444480807135054790559887415861298109249784584682⟩ ⟨false, 0⟩ ⟨false,
  2378970906642572618309986362876448242031921123965628391218088029977664592400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_322_800 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 322) oGrid.kl oGrid.kr 400 800 ⟨false,
  2378970906642572618309986362876448242031921123965628391218088029977664592400⟩ ⟨false, 0⟩ ⟨false,
  2674641871360494016881764496172027645953230597635099882427125928391005441754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_322_1200 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 322) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2674641871360494016881764496172027645953230597635099882427125928391005441754⟩ ⟨false, 0⟩ ⟨false,
  2661419868652396276685994714655661061664380313636698885635916345686197372126⟩ ⟨false,
  32332187356079595262921410394251179427327158895376977646408741561499004294⟩ = true := by
  decide +kernel

theorem b_322_1600 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 322) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2661419868652396276685994714655661061664380313636698885635916345686197372126⟩ ⟨false,
  32332187356079595262921410394251179427327158895376977646408741561499004294⟩ ⟨false,
  2502846053378800431499269542008287220090860502055082149406051063043854714396⟩ ⟨false,
  190906002629675440449646583041625021000846970476993713876274024203841662024⟩ = true := by
  decide +kernel

theorem b_322_2000 : bothSeg evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 322) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2502846053378800431499269542008287220090860502055082149406051063043854714396⟩ ⟨false,
  190906002629675440449646583041625021000846970476993713876274024203841662024⟩ ⟨false,
  2498014197751435390268421855221639600377178224826448498300225961672170407924⟩ ⟨false,
  202268928578297625692675958891096481071890368076740337927340549134740130990⟩ = true := by
  decide +kernel

theorem b_322_2400 : bothLoop evalE (oGrid.idx 322) (oGrid.dm 322) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 322) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2498014197751435390268421855221639600377178224826448498300225961672170407924⟩ ⟨false,
  202268928578297625692675958891096481071890368076740337927340549134740130990⟩ = true := by
  decide +kernel

theorem o_row_322 : oGrid.row evalE 322 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_322_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_322_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_322_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_322_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_322_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_322_2000).1
    (bothLoop_sound b_322_2400).1))))))

theorem n_row_322 : nGrid.row evalE 322 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_322_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_322_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_322_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_322_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_322_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_322_2000).2 (bothLoop_sound b_322_2400).2))))))

theorem b_323_0 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 323) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1472777809050646165770223948698541246789161361722668547393613012679348452836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_323_400 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 323) oGrid.kl oGrid.kr 400 400 ⟨false,
  1472777809050646165770223948698541246789161361722668547393613012679348452836⟩ ⟨false, 0⟩ ⟨false,
  2368081724347017986948863555136690305314012772876532236794768849322310405622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_323_800 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 323) oGrid.kl oGrid.kr 400 800 ⟨false,
  2368081724347017986948863555136690305314012772876532236794768849322310405622⟩ ⟨false, 0⟩ ⟨false,
  2661993326318475870809022843961595384801997089548427696440249879066456166910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_323_1200 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 323) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2661993326318475870809022843961595384801997089548427696440249879066456166910⟩ ⟨false, 0⟩ ⟨false,
  2648418494271463929313789638152802762907783354591690570710103968625858697050⟩ ⟨false,
  32399837671483650905586122385636466445307441218948514057476168954433104266⟩ = true := by
  decide +kernel

theorem b_323_1600 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 323) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2648418494271463929313789638152802762907783354591690570710103968625858697050⟩ ⟨false,
  32399837671483650905586122385636466445307441218948514057476168954433104266⟩ ⟨false,
  2489960087251674575783858990373359230058541881224500197087055039178938433950⟩ ⟨false,
  190858244691273004435516770165079999294548914586138887680525098401353367366⟩ = true := by
  decide +kernel

theorem b_323_2000 : bothSeg evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 323) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2489960087251674575783858990373359230058541881224500197087055039178938433950⟩ ⟨false,
  190858244691273004435516770165079999294548914586138887680525098401353367366⟩ ⟨false,
  2485288300731597859673095775399656419554698324836717163736056803006623091374⟩ ⟨false,
  202097691019675078857580786201802347161521238429506361106972608560067632122⟩ = true := by
  decide +kernel

theorem b_323_2400 : bothLoop evalE (oGrid.idx 323) (oGrid.dm 323) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 323) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2485288300731597859673095775399656419554698324836717163736056803006623091374⟩ ⟨false,
  202097691019675078857580786201802347161521238429506361106972608560067632122⟩ = true := by
  decide +kernel

theorem o_row_323 : oGrid.row evalE 323 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_323_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_323_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_323_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_323_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_323_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_323_2000).1
    (bothLoop_sound b_323_2400).1))))))

theorem n_row_323 : nGrid.row evalE 323 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_323_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_323_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_323_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_323_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_323_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_323_2000).2 (bothLoop_sound b_323_2400).2))))))

end SandierSerfaty.CertData.Box
