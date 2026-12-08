/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 444–455

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_444_0 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 444) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  814588274238702403342938659789857684065764156913828516936302502953549374600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_444_400 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 444) oGrid.kl oGrid.kr 400 400 ⟨false,
  814588274238702403342938659789857684065764156913828516936302502953549374600⟩ ⟨false, 0⟩ ⟨false,
  1287360636711691083530784729454865237868712454254472710490424532832951554914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_444_800 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 444) oGrid.kl oGrid.kr 400 800 ⟨false,
  1287360636711691083530784729454865237868712454254472710490424532832951554914⟩ ⟨false, 0⟩ ⟨false,
  1407187872462079554810329334759935047532994317687241875384622911369259160424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_444_1200 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 444) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1407187872462079554810329334759935047532994317687241875384622911369259160424⟩ ⟨false, 0⟩ ⟨false,
  1328652705511886491581850589817459841267126581400891110384521471827123580194⟩ ⟨false,
  79300389324698519217550557768821613953551437224600951278948023473542352136⟩ = true := by
  decide +kernel

theorem b_444_1600 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 444) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1328652705511886491581850589817459841267126581400891110384521471827123580194⟩ ⟨false,
  79300389324698519217550557768821613953551437224600951278948023473542352136⟩ ⟨false,
  1226661882142564486593814123878774286703626396763959177748487990918928075632⟩ ⟨false,
  181291212694020524205587023707507168517051621861532883914981504381737856698⟩ = true := by
  decide +kernel

theorem b_444_2000 : bothSeg evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 444) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1226661882142564486593814123878774286703626396763959177748487990918928075632⟩ ⟨false,
  181291212694020524205587023707507168517051621861532883914981504381737856698⟩ ⟨false,
  1229021146806176481245499327622504659387718965380630904382604692167329292688⟩ ⟨false,
  187573611295349207192402717160889958238967733255048020120856665724521626752⟩ = true := by
  decide +kernel

theorem b_444_2400 : bothLoop evalE (oGrid.idx 444) (oGrid.dm 444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 444) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1229021146806176481245499327622504659387718965380630904382604692167329292688⟩ ⟨false,
  187573611295349207192402717160889958238967733255048020120856665724521626752⟩ = true := by
  decide +kernel

theorem o_row_444 : oGrid.row evalE 444 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_444_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_444_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_444_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_444_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_444_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_444_2000).1
    (bothLoop_sound b_444_2400).1))))))

theorem n_row_444 : nGrid.row evalE 444 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_444_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_444_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_444_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_444_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_444_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_444_2000).2 (bothLoop_sound b_444_2400).2))))))

theorem b_445_0 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 445) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  810233486239963346211022294380311106324020689034425656514151891537771442504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_445_400 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 445) oGrid.kl oGrid.kr 400 400 ⟨false,
  810233486239963346211022294380311106324020689034425656514151891537771442504⟩ ⟨false, 0⟩ ⟨false,
  1280200083703153540782860671373397689804613902208722684379522183411622768586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_445_800 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 445) oGrid.kl oGrid.kr 400 800 ⟨false,
  1280200083703153540782860671373397689804613902208722684379522183411622768586⟩ ⟨false, 0⟩ ⟨false,
  1398884633072545153849657295469591284356267804295544128895333374240147374114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_445_1200 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 445) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1398884633072545153849657295469591284356267804295544128895333374240147374114⟩ ⟨false, 0⟩ ⟨false,
  1319899078065489228515538362915964125898200251966841417161071416491095401418⟩ ⟨false,
  79733707212751723996206614237397283074717131402365434056468813370841296312⟩ = true := by
  decide +kernel

theorem b_445_1600 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 445) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1319899078065489228515538362915964125898200251966841417161071416491095401418⟩ ⟨false,
  79733707212751723996206614237397283074717131402365434056468813370841296312⟩ ⟨false,
  1218446988376879634489280999401326039424219632098671112184355146871197578420⟩ ⟨false,
  181185796901361318022463977752035369548697751270535739033185082990739119310⟩ = true := by
  decide +kernel

theorem b_445_2000 : bothSeg evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 445) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1218446988376879634489280999401326039424219632098671112184355146871197578420⟩ ⟨false,
  181185796901361318022463977752035369548697751270535739033185082990739119310⟩ ⟨false,
  1220867235011326805787441891218728883709940025219387822427697830648220768202⟩ ⟨false,
  187425812476986997029966847410622985947509327131075593789658286440456051990⟩ = true := by
  decide +kernel

theorem b_445_2400 : bothLoop evalE (oGrid.idx 445) (oGrid.dm 445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 445) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1220867235011326805787441891218728883709940025219387822427697830648220768202⟩ ⟨false,
  187425812476986997029966847410622985947509327131075593789658286440456051990⟩ = true := by
  decide +kernel

theorem o_row_445 : oGrid.row evalE 445 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_445_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_445_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_445_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_445_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_445_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_445_2000).1
    (bothLoop_sound b_445_2400).1))))))

theorem n_row_445 : nGrid.row evalE 445 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_445_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_445_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_445_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_445_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_445_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_445_2000).2 (bothLoop_sound b_445_2400).2))))))

theorem b_446_0 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 446) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  805894606708640696471054515294344922689150335944754366632792791583539576498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_446_400 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 446) oGrid.kl oGrid.kr 400 400 ⟨false,
  805894606708640696471054515294344922689150335944754366632792791583539576498⟩ ⟨false, 0⟩ ⟨false,
  1273065684502400326479616660482898216865044265498274520529284171305067369826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_446_800 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 446) oGrid.kl oGrid.kr 400 800 ⟨false,
  1273065684502400326479616660482898216865044265498274520529284171305067369826⟩ ⟨false, 0⟩ ⟨false,
  1390611218431530242262769624945287927405132669388198872420675847698215486092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_446_1200 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 446) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1390611218431530242262769624945287927405132669388198872420675847698215486092⟩ ⟨false, 0⟩ ⟨false,
  1311180179158326764929390116379090801763643632890057789181666137479805097970⟩ ⟨false,
  80165139407933831246936599717099790285539559326911175489674441065263695038⟩ = true := by
  decide +kernel

theorem b_446_1600 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 446) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1311180179158326764929390116379090801763643632890057789181666137479805097970⟩ ⟨false,
  80165139407933831246936599717099790285539559326911175489674441065263695038⟩ ⟨false,
  1210265124775734097789164223210784407092024249625125432144396226170493254180⟩ ⟨false,
  181080193790526498387162492885406184957158942591843532526944352374575538828⟩ = true := by
  decide +kernel

theorem b_446_2000 : bothSeg evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 446) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1210265124775734097789164223210784407092024249625125432144396226170493254180⟩ ⟨false,
  181080193790526498387162492885406184957158942591843532526944352374575538828⟩ ⟨false,
  1212747995410045400652218062878954406289229997179833291042638334515750090612⟩ ⟨false,
  187276174026707825385084268965161765665954015549658348193607987429317858906⟩ = true := by
  decide +kernel

theorem b_446_2400 : bothLoop evalE (oGrid.idx 446) (oGrid.dm 446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 446) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1212747995410045400652218062878954406289229997179833291042638334515750090612⟩ ⟨false,
  187276174026707825385084268965161765665954015549658348193607987429317858906⟩ = true := by
  decide +kernel

theorem o_row_446 : oGrid.row evalE 446 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_446_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_446_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_446_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_446_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_446_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_446_2000).1
    (bothLoop_sound b_446_2400).1))))))

theorem n_row_446 : nGrid.row evalE 446 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_446_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_446_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_446_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_446_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_446_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_446_2000).2 (bothLoop_sound b_446_2400).2))))))

theorem b_447_0 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 447) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  801571595180278582703197206278760164651659353134238580813187159044687213818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_447_400 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 447) oGrid.kl oGrid.kr 400 400 ⟨false,
  801571595180278582703197206278760164651659353134238580813187159044687213818⟩ ⟨false, 0⟩ ⟨false,
  1265957393099205217547659208570758781997332951213694752135319826350943930476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_447_800 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 447) oGrid.kl oGrid.kr 400 800 ⟨false,
  1265957393099205217547659208570758781997332951213694752135319826350943930476⟩ ⟨false, 0⟩ ⟨false,
  1382367524050805238195069045228789328458612564603096594609694062874408978356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_447_1200 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 447) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1382367524050805238195069045228789328458612564603096594609694062874408978356⟩ ⟨false, 0⟩ ⟨false,
  1302495917100269179984286222299918021721460397785560740068983639743104063070⟩ ⟨false,
  80594425884289167051256917468256472932635312857251872711598081063027903178⟩ = true := by
  decide +kernel

theorem b_447_1600 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 447) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1302495917100269179984286222299918021721460397785560740068983639743104063070⟩ ⟨false,
  80594425884289167051256917468256472932635312857251872711598081063027903178⟩ ⟨false,
  1202116245687581068129211230520344667504575849097320376989757316690485227064⟩ ⟨false,
  180974097296977278906331909247829827149519861545492235790824404115646739184⟩ = true := by
  decide +kernel

theorem b_447_2000 : bothSeg evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 447) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1202116245687581068129211230520344667504575849097320376989757316690485227064⟩ ⟨false,
  180974097296977278906331909247829827149519861545492235790824404115646739184⟩ ⟨false,
  1204663375893072822141158583517552864952999811310796277827541763989557564406⟩ ⟨false,
  187124102874876324456541606067260835969733850793789575829122660380655910618⟩ = true := by
  decide +kernel

theorem b_447_2400 : bothLoop evalE (oGrid.idx 447) (oGrid.dm 447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 447) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1204663375893072822141158583517552864952999811310796277827541763989557564406⟩ ⟨false,
  187124102874876324456541606067260835969733850793789575829122660380655910618⟩ = true := by
  decide +kernel

theorem o_row_447 : oGrid.row evalE 447 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_447_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_447_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_447_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_447_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_447_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_447_2000).1
    (bothLoop_sound b_447_2400).1))))))

theorem n_row_447 : nGrid.row evalE 447 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_447_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_447_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_447_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_447_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_447_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_447_2000).2 (bothLoop_sound b_447_2400).2))))))

theorem b_448_0 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 448) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  797264400873530576122309037321086928067325425468305920044997089934896011356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_448_400 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 448) oGrid.kl oGrid.kr 400 400 ⟨false,
  797264400873530576122309037321086928067325425468305920044997089934896011356⟩ ⟨false, 0⟩ ⟨false,
  1258875111226157491611197419957611575932673500943106517438098095014988758148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_448_800 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 448) oGrid.kl oGrid.kr 400 800 ⟨false,
  1258875111226157491611197419957611575932673500943106517438098095014988758148⟩ ⟨false, 0⟩ ⟨false,
  1374153267356410493750511453126139130411066211423704030196955165598304345358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_448_1200 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 448) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1374153267356410493750511453126139130411066211423704030196955165598304345358⟩ ⟨false, 0⟩ ⟨false,
  1293846378661245961087014904280904920134532948792736614508088451826963115650⟩ ⟨false,
  81021391554624130889289678124948052584779752457628430417290256538207456068⟩ = true := by
  decide +kernel

theorem b_448_1600 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 448) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1293846378661245961087014904280904920134532948792736614508088451826963115650⟩ ⟨false,
  81021391554624130889289678124948052584779752457628430417290256538207456068⟩ ⟨false,
  1194000384850594650222780131983110290024475307921440893329437511530665174068⟩ ⟨false,
  180867385365275441753524450422742682694837393328924151595941196834505397650⟩ = true := by
  decide +kernel

theorem b_448_2000 : bothSeg evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 448) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1194000384850594650222780131983110290024475307921440893329437511530665174068⟩ ⟨false,
  180867385365275441753524450422742682694837393328924151595941196834505397650⟩ ⟨false,
  1196613399213766534726012810437690257888485896112963555937389486581182579918⟩ ⟨false,
  186970053056063630417606513179868732017123008843118963586548160497455494138⟩ = true := by
  decide +kernel

theorem b_448_2400 : bothLoop evalE (oGrid.idx 448) (oGrid.dm 448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 448) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1196613399213766534726012810437690257888485896112963555937389486581182579918⟩ ⟨false,
  186970053056063630417606513179868732017123008843118963586548160497455494138⟩ = true := by
  decide +kernel

theorem o_row_448 : oGrid.row evalE 448 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_448_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_448_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_448_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_448_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_448_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_448_2000).1
    (bothLoop_sound b_448_2400).1))))))

theorem n_row_448 : nGrid.row evalE 448 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_448_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_448_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_448_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_448_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_448_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_448_2000).2 (bothLoop_sound b_448_2400).2))))))

theorem b_449_0 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 449) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  792972991955099467319617796349226233302762633046013828331402794914704363952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_449_400 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 449) oGrid.kl oGrid.kr 400 400 ⟨false,
  792972991955099467319617796349226233302762633046013828331402794914704363952⟩ ⟨false, 0⟩ ⟨false,
  1251818807574876214303535854873249323792237254641291779916507594954168276326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_449_800 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 449) oGrid.kl oGrid.kr 400 800 ⟨false,
  1251818807574876214303535854873249323792237254641291779916507594954168276326⟩ ⟨false, 0⟩ ⟨false,
  1365968299528780671118295693785948071761888426055303173065029419029557488726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_449_1200 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 449) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1365968299528780671118295693785948071761888426055303173065029419029557488726⟩ ⟨false, 0⟩ ⟨false,
  1285231101458586426267901210781145558243760235863723220007579252382074073504⟩ ⟨false,
  81446357319563982808324088182760387270886202350503854951883609577689607556⟩ = true := by
  decide +kernel

theorem b_449_1600 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 449) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1285231101458586426267901210781145558243760235863723220007579252382074073504⟩ ⟨false,
  81446357319563982808324088182760387270886202350503854951883609577689607556⟩ ⟨false,
  1185917122409815185861161394867131274847182263897853222164091580068388396512⟩ ⟨false,
  180760336368335223215063904096774670667464174316373852795371281891375284548⟩ = true := by
  decide +kernel

theorem b_449_2000 : bothSeg evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 449) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1185917122409815185861161394867131274847182263897853222164091580068388396512⟩ ⟨false,
  180760336368335223215063904096774670667464174316373852795371281891375284548⟩ ⟨false,
  1188597637512653431033934587862650754961046829048350300110795491794704615762⟩ ⟨false,
  186814524038188646335045268020037868563873024327796867229722477403457262904⟩ = true := by
  decide +kernel

theorem b_449_2400 : bothLoop evalE (oGrid.idx 449) (oGrid.dm 449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 449) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1188597637512653431033934587862650754961046829048350300110795491794704615762⟩ ⟨false,
  186814524038188646335045268020037868563873024327796867229722477403457262904⟩ = true := by
  decide +kernel

theorem o_row_449 : oGrid.row evalE 449 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_449_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_449_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_449_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_449_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_449_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_449_2000).1
    (bothLoop_sound b_449_2400).1))))))

theorem n_row_449 : nGrid.row evalE 449 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_449_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_449_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_449_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_449_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_449_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_449_2000).2 (bothLoop_sound b_449_2400).2))))))

theorem b_450_0 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 450) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  788697321626124117266844108049019619132666597252045455422647338904002297268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_450_400 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 450) oGrid.kl oGrid.kr 400 400 ⟨false,
  788697321626124117266844108049019619132666597252045455422647338904002297268⟩ ⟨false, 0⟩ ⟨false,
  1244788377219606478929566765549584639878661712732732091269560504935849941458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_450_800 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 450) oGrid.kl oGrid.kr 400 800 ⟨false,
  1244788377219606478929566765549584639878661712732732091269560504935849941458⟩ ⟨false, 0⟩ ⟨false,
  1357812473076799458188713273257603253816739499265112229285436059121262372948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_450_1200 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 450) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1357812473076799458188713273257603253816739499265112229285436059121262372948⟩ ⟨false, 0⟩ ⟨false,
  1276650338601897554633496274425079153715847077556470151843412767563195870384⟩ ⟨false,
  81869946983157996131594380834596249495615858253660481032358408871723081596⟩ = true := by
  decide +kernel

theorem b_450_1600 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 450) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1276650338601897554633496274425079153715847077556470151843412767563195870384⟩ ⟨false,
  81869946983157996131594380834596249495615858253660481032358408871723081596⟩ ⟨false,
  1177866772647843487640779638880018141823738972882452448277797650204342888030⟩ ⟨false,
  180653512937212063124311016379657261387723962927678184597973526230576063950⟩ = true := by
  decide +kernel

theorem b_450_2000 : bothSeg evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 450) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1177866772647843487640779638880018141823738972882452448277797650204342888030⟩ ⟨false,
  180653512937212063124311016379657261387723962927678184597973526230576063950⟩ ⟨false,
  1180616446854944955586734999729018463489690310806206491127080215926370279180⟩ ⟨false,
  186657213693221422352549610231036242530757201778944267735796929695601758230⟩ = true := by
  decide +kernel

theorem b_450_2400 : bothLoop evalE (oGrid.idx 450) (oGrid.dm 450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 450) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1180616446854944955586734999729018463489690310806206491127080215926370279180⟩ ⟨false,
  186657213693221422352549610231036242530757201778944267735796929695601758230⟩ = true := by
  decide +kernel

theorem o_row_450 : oGrid.row evalE 450 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_450_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_450_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_450_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_450_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_450_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_450_2000).1
    (bothLoop_sound b_450_2400).1))))))

theorem n_row_450 : nGrid.row evalE 450 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_450_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_450_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_450_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_450_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_450_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_450_2000).2 (bothLoop_sound b_450_2400).2))))))

theorem b_451_0 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 451) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  784437348877586253926877798175537348889298920632544445332814163559986166804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_451_400 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 451) oGrid.kl oGrid.kr 400 400 ⟨false,
  784437348877586253926877798175537348889298920632544445332814163559986166804⟩ ⟨false, 0⟩ ⟨false,
  1237783796050912383407308402760477161921220750294371947313792937380904478284⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_451_800 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 451) oGrid.kl oGrid.kr 400 800 ⟨false,
  1237783796050912383407308402760477161921220750294371947313792937380904478284⟩ ⟨false, 0⟩ ⟨false,
  1349685627500552458468395763835845320630141162165391740023396243863303883766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_451_1200 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 451) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1349685627500552458468395763835845320630141162165391740023396243863303883766⟩ ⟨false, 0⟩ ⟨false,
  1268103933829847253601083741575417628268876113751764751959087299976383496192⟩ ⟨false,
  82290920541529062915571980688728356058765432741379153730253533463074452094⟩ = true := by
  decide +kernel

theorem b_451_1600 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 451) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1268103933829847253601083741575417628268876113751764751959087299976383496192⟩ ⟨false,
  82290920541529062915571980688728356058765432741379153730253533463074452094⟩ ⟨false,
  1169848968314640282074110284234232674379129649809012128372179772578016244080⟩ ⟨false,
  180545886056736034442545438029913309948511896684131777317161060861441704206⟩ = true := by
  decide +kernel

theorem b_451_2000 : bothSeg evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 451) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1169848968314640282074110284234232674379129649809012128372179772578016244080⟩ ⟨false,
  180545886056736034442545438029913309948511896684131777317161060861441704206⟩ ⟨false,
  1172669406554601178763458307654876412976450060156095420034480751540757100704⟩ ⟨false,
  186497159194251943808017056612473150565236277883674255679362538144368059946⟩ = true := by
  decide +kernel

theorem b_451_2400 : bothLoop evalE (oGrid.idx 451) (oGrid.dm 451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 451) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1172669406554601178763458307654876412976450060156095420034480751540757100704⟩ ⟨false,
  186497159194251943808017056612473150565236277883674255679362538144368059946⟩ = true := by
  decide +kernel

theorem o_row_451 : oGrid.row evalE 451 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_451_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_451_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_451_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_451_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_451_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_451_2000).1
    (bothLoop_sound b_451_2400).1))))))

theorem n_row_451 : nGrid.row evalE 451 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_451_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_451_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_451_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_451_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_451_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_451_2000).2 (bothLoop_sound b_451_2400).2))))))

theorem b_452_0 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 452) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  780193033137139357967955233106683385889222490055607293022912086345223602790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_452_400 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 452) oGrid.kl oGrid.kr 400 400 ⟨false,
  780193033137139357967955233106683385889222490055607293022912086345223602790⟩ ⟨false, 0⟩ ⟨false,
  1230804985087147023643709109401243091148046647405059354249226155196264449208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_452_800 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 452) oGrid.kl oGrid.kr 400 800 ⟨false,
  1230804985087147023643709109401243091148046647405059354249226155196264449208⟩ ⟨false, 0⟩ ⟨false,
  1341587441668122450582189064197090338681520905629349035789641065419371422804⟩ ⟨false,
  2661441860824209500404999442685421269202353964149351889055865336105614⟩ = true := by
  decide +kernel

theorem b_452_1200 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 452) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1341587441668122450582189064197090338681520905629349035789641065419371422804⟩ ⟨false,
  2661441860824209500404999442685421269202353964149351889055865336105614⟩ ⟨false,
  1259591694006237457149903930876844081007666643497318080754050068809650534412⟩ ⟨false,
  82710017990267022889401367347936266332171980350894264975288629340452292890⟩ = true := by
  decide +kernel

theorem b_452_1600 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 452) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1259591694006237457149903930876844081007666643497318080754050068809650534412⟩ ⟨false,
  82710017990267022889401367347936266332171980350894264975288629340452292890⟩ ⟨false,
  1161863690980888418423306829441716919215944451293432902818468300345437702086⟩ ⟨false,
  180438021015616061615998468783063428123894172554779442910870397804665125216⟩ = true := by
  decide +kernel

theorem b_452_2000 : bothSeg evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 452) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1161863690980888418423306829441716919215944451293432902818468300345437702086⟩ ⟨false,
  180438021015616061615998468783063428123894172554779442910870397804665125216⟩ ⟨false,
  1164756533107131194636273794187133829044910605813839567463098713428003525702⟩ ⟨false,
  186336012231040022316967981461329637083917553080962784166944463100503704552⟩ = true := by
  decide +kernel

theorem b_452_2400 : bothLoop evalE (oGrid.idx 452) (oGrid.dm 452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 452) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1164756533107131194636273794187133829044910605813839567463098713428003525702⟩ ⟨false,
  186336012231040022316967981461329637083917553080962784166944463100503704552⟩ = true := by
  decide +kernel

theorem o_row_452 : oGrid.row evalE 452 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_452_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_452_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_452_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_452_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_452_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_452_2000).1
    (bothLoop_sound b_452_2400).1))))))

theorem n_row_452 : nGrid.row evalE 452 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_452_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_452_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_452_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_452_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_452_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_452_2000).2 (bothLoop_sound b_452_2400).2))))))

theorem b_453_0 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 453) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  775964332659355183579411195359288812861775369298757751450659449135992158806⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_453_400 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 453) oGrid.kl oGrid.kr 400 400 ⟨false,
  775964332659355183579411195359288812861775369298757751450659449135992158806⟩ ⟨false, 0⟩ ⟨false,
  1223851877816585971984278314880090835203005105144284920269995364018183222240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_453_800 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 453) oGrid.kl oGrid.kr 400 800 ⟨false,
  1223851877816585971984278314880090835203005105144284920269995364018183222240⟩ ⟨false, 0⟩ ⟨false,
  1333517898649553593003847203596826322628381714648115142444146596723331710910⟩ ⟨false,
  8803150935590936934676123900844216441197149528422720970420806141108344⟩ = true := by
  decide +kernel

theorem b_453_1200 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 453) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1333517898649553593003847203596826322628381714648115142444146596723331710910⟩ ⟨false,
  8803150935590936934676123900844216441197149528422720970420806141108344⟩ ⟨false,
  1251113620669468392539509302089213543319797239543223671788022583606834401448⟩ ⟨false,
  83127044627886463116402144808331907309739047224718958871872927840782727648⟩ = true := by
  decide +kernel

theorem b_453_1600 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 453) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1251113620669468392539509302089213543319797239543223671788022583606834401448⟩ ⟨false,
  83127044627886463116402144808331907309739047224718958871872927840782727648⟩ ⟨false,
  1153910927992643446427434911425158266118012211961649698366238522850738808924⟩ ⟨false,
  180329737304711409228476535472387184511524074806292932293656988596878320172⟩ = true := by
  decide +kernel

theorem b_453_2000 : bothSeg evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 453) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1153910927992643446427434911425158266118012211961649698366238522850738808924⟩ ⟨false,
  180329737304711409228476535472387184511524074806292932293656988596878320172⟩ ⟨false,
  1156877778625228307468649031152814306770619251486691033765488526330953625418⟩ ⟨false,
  186175118564272964941034132664311400945881975490502367123765596682769427362⟩ = true := by
  decide +kernel

theorem b_453_2400 : bothLoop evalE (oGrid.idx 453) (oGrid.dm 453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 453) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1156877778625228307468649031152814306770619251486691033765488526330953625418⟩ ⟨false,
  186175118564272964941034132664311400945881975490502367123765596682769427362⟩ = true := by
  decide +kernel

theorem o_row_453 : oGrid.row evalE 453 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_453_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_453_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_453_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_453_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_453_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_453_2000).1
    (bothLoop_sound b_453_2400).1))))))

theorem n_row_453 : nGrid.row evalE 453 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_453_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_453_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_453_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_453_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_453_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_453_2000).2 (bothLoop_sound b_453_2400).2))))))

theorem b_454_0 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 454) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  771751203694237715819143520309640391646054455154462748480952751802482957554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_454_400 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 454) oGrid.kl oGrid.kr 400 400 ⟨false,
  771751203694237715819143520309640391646054455154462748480952751802482957554⟩ ⟨false, 0⟩ ⟨false,
  1216924412969538663809240600818077194345995025540162657867802799651200138192⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_454_800 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 454) oGrid.kl oGrid.kr 400 800 ⟨false,
  1216924412969538663809240600818077194345995025540162657867802799651200138192⟩ ⟨false, 0⟩ ⟨false,
  1325476778894460371046200109664882059418512544164448892298150833946810399966⟩ ⟨false,
  18619638540848725558098193992729663622542102278203994485994476263754752⟩ = true := by
  decide +kernel

theorem b_454_1200 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 454) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1325476778894460371046200109664882059418512544164448892298150833946810399966⟩ ⟨false,
  18619638540848725558098193992729663622542102278203994485994476263754752⟩ ⟨false,
  1242669611139902624624894792996371978129342714230247674765399984046469473068⟩ ⟨false,
  83542209862313751450842835459931615227089124727930582541486588330990201400⟩ = true := by
  decide +kernel

theorem b_454_1600 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 454) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1242669611139902624624894792996371978129342714230247674765399984046469473068⟩ ⟨false,
  83542209862313751450842835459931615227089124727930582541486588330990201400⟩ ⟨false,
  1145990591976554281227032173978205087234822536983589461549059969100336015022⟩ ⟨false,
  180221229025662094848705454478098506121609301974588795757826603277123659446⟩ = true := by
  decide +kernel

theorem b_454_2000 : bothSeg evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 454) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1145990591976554281227032173978205087234822536983589461549059969100336015022⟩ ⟨false,
  180221229025662094848705454478098506121609301974588795757826603277123659446⟩ ⟨false,
  1149033047805396864015207014691709886259397494954569930171637745130425710728⟩ ⟨false,
  186014008135376489321835531644358127254842510408084681513289448200935020416⟩ = true := by
  decide +kernel

theorem b_454_2400 : bothLoop evalE (oGrid.idx 454) (oGrid.dm 454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 454) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1149033047805396864015207014691709886259397494954569930171637745130425710728⟩ ⟨false,
  186014008135376489321835531644358127254842510408084681513289448200935020416⟩ = true := by
  decide +kernel

theorem o_row_454 : oGrid.row evalE 454 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_454_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_454_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_454_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_454_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_454_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_454_2000).1
    (bothLoop_sound b_454_2400).1))))))

theorem n_row_454 : nGrid.row evalE 454 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_454_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_454_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_454_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_454_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_454_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_454_2000).2 (bothLoop_sound b_454_2400).2))))))

theorem b_455_0 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 455) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  767553598959071820258230285524294842344531231031863495155513356042114650028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_455_400 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 455) oGrid.kl oGrid.kr 400 400 ⟨false,
  767553598959071820258230285524294842344531231031863495155513356042114650028⟩ ⟨false, 0⟩ ⟨false,
  1210022484050033907623358501409776701774731157868119441513731922848616154178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_455_800 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 455) oGrid.kl oGrid.kr 400 800 ⟨false,
  1210022484050033907623358501409776701774731157868119441513731922848616154178⟩ ⟨false, 0⟩ ⟨false,
  1317463682746625923208445352629734975223387788933123506852901035704258657506⟩ ⟨false,
  32307529319806534600765944944331066134565795733723158627600773785949786⟩ = true := by
  decide +kernel

theorem b_455_1200 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 455) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1317463682746625923208445352629734975223387788933123506852901035704258657506⟩ ⟨false,
  32307529319806534600765944944331066134565795733723158627600773785949786⟩ ⟨false,
  1234259524466632924549050984958271542963274804048622533677641683773562119352⟩ ⟨false,
  83955575518543257138873148297114016162373320311775122926525752555509887646⟩ = true := by
  decide +kernel

theorem b_455_1600 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 455) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1234259524466632924549050984958271542963274804048622533677641683773562119352⟩ ⟨false,
  83955575518543257138873148297114016162373320311775122926525752555509887646⟩ ⟨false,
  1138102549866566504705564517271027466970280362577290671154973275344091835444⟩ ⟨false,
  180112550118609676982359615984358092155367761783106985449194160984980171554⟩ = true := by
  decide +kernel

theorem b_455_2000 : bothSeg evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 455) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1138102549866566504705564517271027466970280362577290671154973275344091835444⟩ ⟨false,
  180112550118609676982359615984358092155367761783106985449194160984980171554⟩ ⟨false,
  1141222234529809568492988954506080521672714233421446651236997394803407632054⟩ ⟨false,
  185853440519176622397030514976858778863229249190585039063882242287744625988⟩ = true := by
  decide +kernel

theorem b_455_2400 : bothLoop evalE (oGrid.idx 455) (oGrid.dm 455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 455) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1141222234529809568492988954506080521672714233421446651236997394803407632054⟩ ⟨false,
  185853440519176622397030514976858778863229249190585039063882242287744625988⟩ = true := by
  decide +kernel

theorem o_row_455 : oGrid.row evalE 455 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_455_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_455_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_455_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_455_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_455_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_455_2000).1
    (bothLoop_sound b_455_2400).1))))))

theorem n_row_455 : nGrid.row evalE 455 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_455_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_455_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_455_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_455_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_455_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_455_2000).2 (bothLoop_sound b_455_2400).2))))))

end SandierSerfaty.CertData.Box
