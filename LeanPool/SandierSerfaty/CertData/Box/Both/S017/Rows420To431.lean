/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 420–431

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_420_0 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 420) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  923987805085330601280836224059661601296137258950833002668741909533072154184⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_420_400 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 420) oGrid.kl oGrid.kr 400 400 ⟨false,
  923987805085330601280836224059661601296137258950833002668741909533072154184⟩ ⟨false, 0⟩ ⟨false,
  1467235402843407034239754698743545377774080192817314178530432620379422037490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_420_800 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 420) oGrid.kl oGrid.kr 400 800 ⟨false,
  1467235402843407034239754698743545377774080192817314178530432620379422037490⟩ ⟨false, 0⟩ ⟨false,
  1615785855034802958361023696007439260894956846595434949456719268764772895380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_420_1200 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 420) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1615785855034802958361023696007439260894956846595434949456719268764772895380⟩ ⟨false, 0⟩ ⟨false,
  1549391851289501674852349110768868295328656636631162284596420307344668482574⟩ ⟨false,
  68262210983490190722196746152175999692049488534624885884742232947433625348⟩ = true := by
  decide +kernel

theorem b_420_1600 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 420) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1549391851289501674852349110768868295328656636631162284596420307344668482574⟩ ⟨false,
  68262210983490190722196746152175999692049488534624885884742232947433625348⟩ ⟨false,
  1433944328370139747871465044087923978575835639771186403364869914837948469984⟩ ⟨false,
  183709733902852117703080812833120316444870485394600767116292625454153637938⟩ = true := by
  decide +kernel

theorem b_420_2000 : bothSeg evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 420) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1433944328370139747871465044087923978575835639771186403364869914837948469984⟩ ⟨false,
  183709733902852117703080812833120316444870485394600767116292625454153637938⟩ ⟨false,
  1435285806292187546063118197393030397554656168129966233783132754015691341260⟩ ⟨false,
  190581432209145912003985447710500096915992411393911069348653361704413692372⟩ = true := by
  decide +kernel

theorem b_420_2400 : bothLoop evalE (oGrid.idx 420) (oGrid.dm 420) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 420) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1435285806292187546063118197393030397554656168129966233783132754015691341260⟩ ⟨false,
  190581432209145912003985447710500096915992411393911069348653361704413692372⟩ = true := by
  decide +kernel

theorem o_row_420 : oGrid.row evalE 420 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_420_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_420_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_420_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_420_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_420_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_420_2000).1
    (bothLoop_sound b_420_2400).1))))))

theorem n_row_420 : nGrid.row evalE 420 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_420_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_420_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_420_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_420_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_420_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_420_2000).2 (bothLoop_sound b_420_2400).2))))))

theorem b_421_0 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 421) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  919238225745952992509381172212648787415912985617482541039490917460008056008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_421_400 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 421) oGrid.kl oGrid.kr 400 400 ⟨false,
  919238225745952992509381172212648787415912985617482541039490917460008056008⟩ ⟨false, 0⟩ ⟨false,
  1459426926243969200590652623444571653417023993493005176315619499844171876830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_421_800 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 421) oGrid.kl oGrid.kr 400 800 ⟨false,
  1459426926243969200590652623444571653417023993493005176315619499844171876830⟩ ⟨false, 0⟩ ⟨false,
  1606726888271274122451168830506623323354162458166376821568474139881352505784⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_421_1200 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 421) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1606726888271274122451168830506623323354162458166376821568474139881352505784⟩ ⟨false, 0⟩ ⟨false,
  1539777832757397203809078497605822792697749653090341165039656889907725694650⟩ ⟨false,
  68747495524184307514716093055613711781142173665710602144615953756365073494⟩ = true := by
  decide +kernel

theorem b_421_1600 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 421) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1539777832757397203809078497605822792697749653090341165039656889907725694650⟩ ⟨false,
  68747495524184307514716093055613711781142173665710602144615953756365073494⟩ ⟨false,
  1424911863894562183002160093898543140685870574684489066774212545722166909678⟩ ⟨false,
  183613464387019328321634496762893363793021252071562700410060297941923858466⟩ = true := by
  decide +kernel

theorem b_421_2000 : bothSeg evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 421) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1424911863894562183002160093898543140685870574684489066774212545722166909678⟩ ⟨false,
  183613464387019328321634496762893363793021252071562700410060297941923858466⟩ ⟨false,
  1426281081169633743778944561566199851212631350071320876196582929300669488778⟩ ⟨false,
  190474359988956702318171887442378060538895783785828375320372381261713379150⟩ = true := by
  decide +kernel

theorem b_421_2400 : bothLoop evalE (oGrid.idx 421) (oGrid.dm 421) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 421) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1426281081169633743778944561566199851212631350071320876196582929300669488778⟩ ⟨false,
  190474359988956702318171887442378060538895783785828375320372381261713379150⟩ = true := by
  decide +kernel

theorem o_row_421 : oGrid.row evalE 421 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_421_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_421_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_421_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_421_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_421_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_421_2000).1
    (bothLoop_sound b_421_2400).1))))))

theorem n_row_421 : nGrid.row evalE 421 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_421_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_421_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_421_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_421_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_421_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_421_2000).2 (bothLoop_sound b_421_2400).2))))))

theorem b_422_0 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 422) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  914505602784282252990011630734609687380340999706358653210551995933437457678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_422_400 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 422) oGrid.kl oGrid.kr 400 400 ⟨false,
  914505602784282252990011630734609687380340999706358653210551995933437457678⟩ ⟨false, 0⟩ ⟨false,
  1451646219270357252684881480906464446430949615937321401718813830660110216236⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_422_800 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 422) oGrid.kl oGrid.kr 400 800 ⟨false,
  1451646219270357252684881480906464446430949615937321401718813830660110216236⟩ ⟨false, 0⟩ ⟨false,
  1597700523641262853549772377182844554286064514895906770413710518916865134492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_422_1200 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 422) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1597700523641262853549772377182844554286064514895906770413710518916865134492⟩ ⟨false, 0⟩ ⟨false,
  1530200784510120005918579614722222668525910968299444465124177245854633873560⟩ ⟨false,
  69230054419748196872132843684197385264382469294867821533995597508357295570⟩ = true := by
  decide +kernel

theorem b_422_1600 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 422) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1530200784510120005918579614722222668525910968299444465124177245854633873560⟩ ⟨false,
  69230054419748196872132843684197385264382469294867821533995597508357295570⟩ ⟨false,
  1415914505039615891951623131674453377409640493347587564956355232003054312776⟩ ⟨false,
  183516333890252310839089326731966676380652944246724721701817611359936856354⟩ = true := by
  decide +kernel

theorem b_422_2000 : bothSeg evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 422) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1415914505039615891951623131674453377409640493347587564956355232003054312776⟩ ⟨false,
  183516333890252310839089326731966676380652944246724721701817611359936856354⟩ ⟨false,
  1417312457354405941539388259664225352541588123621070206730248722521823643186⟩ ⟨false,
  190366186557950983191130798007702549453838628931489329508499687993781989878⟩ = true := by
  decide +kernel

theorem b_422_2400 : bothLoop evalE (oGrid.idx 422) (oGrid.dm 422) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 422) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1417312457354405941539388259664225352541588123621070206730248722521823643186⟩ ⟨false,
  190366186557950983191130798007702549453838628931489329508499687993781989878⟩ = true := by
  decide +kernel

theorem o_row_422 : oGrid.row evalE 422 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_422_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_422_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_422_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_422_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_422_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_422_2000).1
    (bothLoop_sound b_422_2400).1))))))

theorem n_row_422 : nGrid.row evalE 422 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_422_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_422_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_422_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_422_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_422_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_422_2000).2 (bothLoop_sound b_422_2400).2))))))

theorem b_423_0 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 423) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  909789891002063910553566765571660195258482623646481658383443134150980326288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_423_400 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 423) oGrid.kl oGrid.kr 400 400 ⟨false,
  909789891002063910553566765571660195258482623646481658383443134150980326288⟩ ⟨false, 0⟩ ⟨false,
  1443893218511527024184710531945840635979737617228120584143733508052284761832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_423_800 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 423) oGrid.kl oGrid.kr 400 800 ⟨false,
  1443893218511527024184710531945840635979737617228120584143733508052284761832⟩ ⟨false, 0⟩ ⟨false,
  1588706657725238212733785229059715358639640031300965569232622825866809184608⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_423_1200 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 423) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1588706657725238212733785229059715358639640031300965569232622825866809184608⟩ ⟨false, 0⟩ ⟨false,
  1520660579272301632987217440036843071574570815284171774884545081533294680522⟩ ⟨false,
  69710969610306518205839511536870142839122235617296984951651732942401116980⟩ = true := by
  decide +kernel

theorem b_423_1600 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 423) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1520660579272301632987217440036843071574570815284171774884545081533294680522⟩ ⟨false,
  69710969610306518205839511536870142839122235617296984951651732942401116980⟩ ⟨false,
  1406952123596743645794611087052990868247930034113854234374109911551744835734⟩ ⟨false,
  183419425285864505398445864520722346165763016787614525462086902923950961768⟩ = true := by
  decide +kernel

theorem b_423_2000 : bothSeg evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 423) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1406952123596743645794611087052990868247930034113854234374109911551744835734⟩ ⟨false,
  183419425285864505398445864520722346165763016787614525462086902923950961768⟩ ⟨false,
  1408379872620967668528831064340484311708388149535808042411749429038822257534⟩ ⟨false,
  190257117190447438145808277019215524042940401933943360307113371313797450774⟩ = true := by
  decide +kernel

theorem b_423_2400 : bothLoop evalE (oGrid.idx 423) (oGrid.dm 423) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 423) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1408379872620967668528831064340484311708388149535808042411749429038822257534⟩ ⟨false,
  190257117190447438145808277019215524042940401933943360307113371313797450774⟩ = true := by
  decide +kernel

theorem o_row_423 : oGrid.row evalE 423 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_423_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_423_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_423_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_423_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_423_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_423_2000).1
    (bothLoop_sound b_423_2400).1))))))

theorem n_row_423 : nGrid.row evalE 423 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_423_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_423_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_423_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_423_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_423_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_423_2000).2 (bothLoop_sound b_423_2400).2))))))

theorem b_424_0 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 424) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  905091048392072980396972847760570304855109494033283922636401169804692441844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_424_400 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 424) oGrid.kl oGrid.kr 400 400 ⟨false,
  905091048392072980396972847760570304855109494033283922636401169804692441844⟩ ⟨false, 0⟩ ⟨false,
  1436167862403878586990874775023202955997137983804785318299352114387666073818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_424_800 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 424) oGrid.kl oGrid.kr 400 800 ⟨false,
  1436167862403878586990874775023202955997137983804785318299352114387666073818⟩ ⟨false, 0⟩ ⟨false,
  1579745145847415608700282837096362940698503383648906531019211894978320176766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_424_1200 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 424) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1579745145847415608700282837096362940698503383648906531019211894978320176766⟩ ⟨false, 0⟩ ⟨false,
  1511156897607628165006687743703621508176335068586873934226508945142163974490⟩ ⟨false,
  70189390283666214354225543482579285040863705835611965467327588155490631220⟩ = true := by
  decide +kernel

theorem b_424_1600 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 424) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1511156897607628165006687743703621508176335068586873934226508945142163974490⟩ ⟨false,
  70189390283666214354225543482579285040863705835611965467327588155490631220⟩ ⟨false,
  1398024404353728806480410517896595255344192486687294836157988883634837389486⟩ ⟨false,
  183321883537565572880502769289605537873006287735191063535847649662817216224⟩ = true := by
  decide +kernel

theorem b_424_2000 : bothSeg evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 424) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1398024404353728806480410517896595255344192486687294836157988883634837389486⟩ ⟨false,
  183321883537565572880502769289605537873006287735191063535847649662817216224⟩ ⟨false,
  1399483057698402127991664728929447189295654669347734869586934658212991789332⟩ ⟨false,
  190145880862274985956739942761595694069936417953618798880974363751877804240⟩ = true := by
  decide +kernel

theorem b_424_2400 : bothLoop evalE (oGrid.idx 424) (oGrid.dm 424) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 424) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1399483057698402127991664728929447189295654669347734869586934658212991789332⟩ ⟨false,
  190145880862274985956739942761595694069936417953618798880974363751877804240⟩ = true := by
  decide +kernel

theorem o_row_424 : oGrid.row evalE 424 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_424_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_424_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_424_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_424_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_424_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_424_2000).1
    (bothLoop_sound b_424_2400).1))))))

theorem n_row_424 : nGrid.row evalE 424 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_424_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_424_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_424_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_424_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_424_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_424_2000).2 (bothLoop_sound b_424_2400).2))))))

theorem b_425_0 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 425) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  900409027689029805147954396738490862811850747895738291388708221985072789140⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_425_400 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 425) oGrid.kl oGrid.kr 400 400 ⟨false,
  900409027689029805147954396738490862811850747895738291388708221985072789140⟩ ⟨false, 0⟩ ⟨false,
  1428470089156868675179469810073658955630087562099766247615918605443187015752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_425_800 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 425) oGrid.kl oGrid.kr 400 800 ⟨false,
  1428470089156868675179469810073658955630087562099766247615918605443187015752⟩ ⟨false, 0⟩ ⟨false,
  1570816060208725096517268491404725229607538236662864798169414360474153776392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_425_1200 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 425) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1570816060208725096517268491404725229607538236662864798169414360474153776392⟩ ⟨false, 0⟩ ⟨false,
  1501689930128051926317140350401905888652435032982511792787577110969825914038⟩ ⟨false,
  70665589725132552627718413932247932498270585442807911506233254947463441478⟩ = true := by
  decide +kernel

theorem b_425_1600 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 425) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1501689930128051926317140350401905888652435032982511792787577110969825914038⟩ ⟨false,
  70665589725132552627718413932247932498270585442807911506233254947463441478⟩ ⟨false,
  1389131568801222398762461939993142726196105937795388346250996383141396489424⟩ ⟨false,
  183223951051962080182396824341011094954599680629931358042813982775892866092⟩ = true := by
  decide +kernel

theorem b_425_2000 : bothSeg evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 425) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1389131568801222398762461939993142726196105937795388346250996383141396489424⟩ ⟨false,
  183223951051962080182396824341011094954599680629931358042813982775892866092⟩ ⟨false,
  1390622265633553706927267342326784762546403142855835410255575741275961979820⟩ ⟨false,
  190033598010114032165641675745200588586133911206670144745564444196012649334⟩ = true := by
  decide +kernel

theorem b_425_2400 : bothLoop evalE (oGrid.idx 425) (oGrid.dm 425) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 425) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1390622265633553706927267342326784762546403142855835410255575741275961979820⟩ ⟨false,
  190033598010114032165641675745200588586133911206670144745564444196012649334⟩ = true := by
  decide +kernel

theorem o_row_425 : oGrid.row evalE 425 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_425_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_425_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_425_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_425_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_425_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_425_2000).1
    (bothLoop_sound b_425_2400).1))))))

theorem n_row_425 : nGrid.row evalE 425 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_425_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_425_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_425_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_425_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_425_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_425_2000).2 (bothLoop_sound b_425_2400).2))))))

theorem b_426_0 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 426) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  895743784115039419258256178179458486349483062821907473233431327290692682970⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_426_400 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 426) oGrid.kl oGrid.kr 400 400 ⟨false,
  895743784115039419258256178179458486349483062821907473233431327290692682970⟩ ⟨false, 0⟩ ⟨false,
  1420799813913126097699753980715130189743626932103859322688624694085347000230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_426_800 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 426) oGrid.kl oGrid.kr 400 800 ⟨false,
  1420799813913126097699753980715130189743626932103859322688624694085347000230⟩ ⟨false, 0⟩ ⟨false,
  1561919265201756901576566873610967363944376081099917233871088244646648161238⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_426_1200 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 426) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1561919265201756901576566873610967363944376081099917233871088244646648161238⟩ ⟨false, 0⟩ ⟨false,
  1492259469040725992907407350229544390214166572259822585785612289537788072370⟩ ⟨false,
  71139859946719055903924363971093889916833145547352465762216165390335575098⟩ = true := by
  decide +kernel

theorem b_426_1600 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 426) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1492259469040725992907407350229544390214166572259822585785612289537788072370⟩ ⟨false,
  71139859946719055903924363971093889916833145547352465762216165390335575098⟩ ⟨false,
  1380273401655107801930248834525473058966438444176865125489567464794037323134⟩ ⟨false,
  183125927332337246881082879675165221164561273630309926058260990134086324334⟩ = true := by
  decide +kernel

theorem b_426_2000 : bothSeg evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 426) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1380273401655107801930248834525473058966438444176865125489567464794037323134⟩ ⟨false,
  183125927332337246881082879675165221164561273630309926058260990134086324334⟩ ⟨false,
  1381797313555244200153058211666096011021786394749012618225990948941832379960⟩ ⟨false,
  189920119535278046129200353969327500513968056557836353273120995493524815034⟩ = true := by
  decide +kernel

theorem b_426_2400 : bothLoop evalE (oGrid.idx 426) (oGrid.dm 426) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 426) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1381797313555244200153058211666096011021786394749012618225990948941832379960⟩ ⟨false,
  189920119535278046129200353969327500513968056557836353273120995493524815034⟩ = true := by
  decide +kernel

theorem o_row_426 : oGrid.row evalE 426 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_426_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_426_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_426_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_426_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_426_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_426_2000).1
    (bothLoop_sound b_426_2400).1))))))

theorem n_row_426 : nGrid.row evalE 426 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_426_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_426_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_426_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_426_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_426_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_426_2000).2 (bothLoop_sound b_426_2400).2))))))

theorem b_427_0 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 427) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  891095274783267633167449155594458004892291080121829913309159430329784259918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_427_400 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 427) oGrid.kl oGrid.kr 400 400 ⟨false,
  891095274783267633167449155594458004892291080121829913309159430329784259918⟩ ⟨false, 0⟩ ⟨false,
  1413156968415555486866330554921385625938566498254383901085678402521396508712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_427_800 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 427) oGrid.kl oGrid.kr 400 800 ⟨false,
  1413156968415555486866330554921385625938566498254383901085678402521396508712⟩ ⟨false, 0⟩ ⟨false,
  1553054553805058288780500035436216877785214944066299702938570496585943712222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_427_1200 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 427) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1553054553805058288780500035436216877785214944066299702938570496585943712222⟩ ⟨false, 0⟩ ⟨false,
  1482865366267668301683169743563787584002988816440853650103435015311646341594⟩ ⟨false,
  71611575114174849251870254388134932059045111203690238847827376490323459862⟩ = true := by
  decide +kernel

theorem b_427_1600 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 427) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1482865366267668301683169743563787584002988816440853650103435015311646341594⟩ ⟨false,
  71611575114174849251870254388134932059045111203690238847827376490323459862⟩ ⟨false,
  1371449756964313311367383386859364921286599344683341585248449058950751089838⟩ ⟨false,
  183027184417529839567656611092557594775434582961202303702813332851218711618⟩ = true := by
  decide +kernel

theorem b_427_2000 : bothSeg evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 427) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1371449756964313311367383386859364921286599344683341585248449058950751089838⟩ ⟨false,
  183027184417529839567656611092557594775434582961202303702813332851218711618⟩ ⟨false,
  1373008118575506906764334269518455714088629562403200736829305252755644618080⟩ ⟨false,
  189804267512359032897274464015037346903785812669689658601609825422798785290⟩ = true := by
  decide +kernel

theorem b_427_2400 : bothLoop evalE (oGrid.idx 427) (oGrid.dm 427) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 427) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1373008118575506906764334269518455714088629562403200736829305252755644618080⟩ ⟨false,
  189804267512359032897274464015037346903785812669689658601609825422798785290⟩ = true := by
  decide +kernel

theorem o_row_427 : oGrid.row evalE 427 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_427_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_427_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_427_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_427_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_427_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_427_2000).1
    (bothLoop_sound b_427_2400).1))))))

theorem n_row_427 : nGrid.row evalE 427 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_427_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_427_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_427_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_427_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_427_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_427_2000).2 (bothLoop_sound b_427_2400).2))))))

theorem b_428_0 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 428) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  886463454676972879327417414069972688830462757656928282118955623619290304484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_428_400 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 428) oGrid.kl oGrid.kr 400 400 ⟨false,
  886463454676972879327417414069972688830462757656928282118955623619290304484⟩ ⟨false, 0⟩ ⟨false,
  1405541487411793433382684372539433125311270527088876808299618254706835141850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_428_800 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 428) oGrid.kl oGrid.kr 400 800 ⟨false,
  1405541487411793433382684372539433125311270527088876808299618254706835141850⟩ ⟨false, 0⟩ ⟨false,
  1544222030488429071177653130756151694019799670213604207799566291111458791754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_428_1200 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 428) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1544222030488429071177653130756151694019799670213604207799566291111458791754⟩ ⟨false, 0⟩ ⟨false,
  1473507640371045874822646438268206061352913800171557748444723885572971104992⟩ ⟨false,
  72081110813571484672467959364542142240929240421807119930105431526508007842⟩ = true := by
  decide +kernel

theorem b_428_1600 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 428) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1473507640371045874822646438268206061352913800171557748444723885572971104992⟩ ⟨false,
  72081110813571484672467959364542142240929240421807119930105431526508007842⟩ ⟨false,
  1362660682446382816531325722657259243988198536782215968726011314119365377292⟩ ⟨false,
  182928068738234542963788674975488959605644503811148899648818002980113735542⟩ = true := by
  decide +kernel

theorem b_428_2000 : bothSeg evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 428) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1362660682446382816531325722657259243988198536782215968726011314119365377292⟩ ⟨false,
  182928068738234542963788674975488959605644503811148899648818002980113735542⟩ ⟨false,
  1364254740004737081423568974712245348027412355788244518632461856317949889256⟩ ⟨false,
  189686969062714759743027039362936905845826053780000509655908507562775849644⟩ = true := by
  decide +kernel

theorem b_428_2400 : bothLoop evalE (oGrid.idx 428) (oGrid.dm 428) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 428) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1364254740004737081423568974712245348027412355788244518632461856317949889256⟩ ⟨false,
  189686969062714759743027039362936905845826053780000509655908507562775849644⟩ = true := by
  decide +kernel

theorem o_row_428 : oGrid.row evalE 428 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_428_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_428_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_428_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_428_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_428_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_428_2000).1
    (bothLoop_sound b_428_2400).1))))))

theorem n_row_428 : nGrid.row evalE 428 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_428_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_428_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_428_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_428_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_428_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_428_2000).2 (bothLoop_sound b_428_2400).2))))))

theorem b_429_0 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 429) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  881848279208456983197561646858497137521870115158806232300153474172816407162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_429_400 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 429) oGrid.kl oGrid.kr 400 400 ⟨false,
  881848279208456983197561646858497137521870115158806232300153474172816407162⟩ ⟨false, 0⟩ ⟨false,
  1397953319054907158796992595475582801076297023263555834203175424795093391856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_429_800 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 429) oGrid.kl oGrid.kr 400 800 ⟨false,
  1397953319054907158796992595475582801076297023263555834203175424795093391856⟩ ⟨false, 0⟩ ⟨false,
  1535421598483040513167464781287297372161713162403546763724666397172883632846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_429_1200 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 429) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1535421598483040513167464781287297372161713162403546763724666397172883632846⟩ ⟨false, 0⟩ ⟨false,
  1464186175659257079296985226571066305676296824330824127336553391722172387788⟩ ⟨false,
  72548072204795274659480147062767468172993030225994178045647929421558484678⟩ = true := by
  decide +kernel

theorem b_429_1600 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 429) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1464186175659257079296985226571066305676296824330824127336553391722172387788⟩ ⟨false,
  72548072204795274659480147062767468172993030225994178045647929421558484678⟩ ⟨false,
  1353906053757141509820784531372686207014464772735141738217375215599472122278⟩ ⟨false,
  182828194106910844135680842261147566834825081821676567164826105544258750188⟩ = true := by
  decide +kernel

theorem b_429_2000 : bothSeg evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 429) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1353906053757141509820784531372686207014464772735141738217375215599472122278⟩ ⟨false,
  182828194106910844135680842261147566834825081821676567164826105544258750188⟩ ⟨false,
  1355537112400288472522564078157279082942185910724594633515211896975285621368⟩ ⟨false,
  189568066675868054277757345203580316320711233244867893411423227102527856836⟩ = true := by
  decide +kernel

theorem b_429_2400 : bothLoop evalE (oGrid.idx 429) (oGrid.dm 429) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 429) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1355537112400288472522564078157279082942185910724594633515211896975285621368⟩ ⟨false,
  189568066675868054277757345203580316320711233244867893411423227102527856836⟩ = true := by
  decide +kernel

theorem o_row_429 : oGrid.row evalE 429 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_429_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_429_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_429_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_429_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_429_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_429_2000).1
    (bothLoop_sound b_429_2400).1))))))

theorem n_row_429 : nGrid.row evalE 429 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_429_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_429_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_429_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_429_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_429_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_429_2000).2 (bothLoop_sound b_429_2400).2))))))

theorem b_430_0 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 430) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  877249704501810221396542160499353303490189127336055425567706878967886469176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_430_400 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 430) oGrid.kl oGrid.kr 400 400 ⟨false,
  877249704501810221396542160499353303490189127336055425567706878967886469176⟩ ⟨false, 0⟩ ⟨false,
  1390392377007569342709740043902425963700783440878165898522945377791596572552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_430_800 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 430) oGrid.kl oGrid.kr 400 800 ⟨false,
  1390392377007569342709740043902425963700783440878165898522945377791596572552⟩ ⟨false, 0⟩ ⟨false,
  1526653014495430246722715356617137356680773445069996758558680479984821158182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_430_1200 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 430) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1526653014495430246722715356617137356680773445069996758558680479984821158182⟩ ⟨false, 0⟩ ⟨false,
  1454900845536398005319513891121089134176330840172369257240294412359620853212⟩ ⟨false,
  73013433167967842405578328431017710870680881585074259637330274688557620994⟩ = true := by
  decide +kernel

theorem b_430_1600 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 430) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1454900845536398005319513891121089134176330840172369257240294412359620853212⟩ ⟨false,
  73013433167967842405578328431017710870680881585074259637330274688557620994⟩ ⟨false,
  1345185759665077221159376373056996361851864695788973901094279102755534633174⟩ ⟨false,
  182728519039288626565715846495110483195147025968469615783345584292643841032⟩ = true := by
  decide +kernel

theorem b_430_2000 : bothSeg evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 430) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1345185759665077221159376373056996361851864695788973901094279102755534633174⟩ ⟨false,
  182728519039288626565715846495110483195147025968469615783345584292643841032⟩ ⟨false,
  1346855132976300003872446276810542212933111376803873601552186387555062687534⟩ ⟨false,
  189447749124569840945780040649020083608966412370643593003168394726412131014⟩ = true := by
  decide +kernel

theorem b_430_2400 : bothLoop evalE (oGrid.idx 430) (oGrid.dm 430) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 430) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1346855132976300003872446276810542212933111376803873601552186387555062687534⟩ ⟨false,
  189447749124569840945780040649020083608966412370643593003168394726412131014⟩ = true := by
  decide +kernel

theorem o_row_430 : oGrid.row evalE 430 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_430_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_430_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_430_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_430_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_430_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_430_2000).1
    (bothLoop_sound b_430_2400).1))))))

theorem n_row_430 : nGrid.row evalE 430 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_430_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_430_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_430_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_430_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_430_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_430_2000).2 (bothLoop_sound b_430_2400).2))))))

theorem b_431_0 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 431) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  872667686579236892174970358388932895395823938303085789238829110354389295894⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_431_400 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 431) oGrid.kl oGrid.kr 400 400 ⟨false,
  872667686579236892174970358388932895395823938303085789238829110354389295894⟩ ⟨false, 0⟩ ⟨false,
  1382858608401949495732292860297895252747176422284137104093026360710902531740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_431_800 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 431) oGrid.kl oGrid.kr 400 800 ⟨false,
  1382858608401949495732292860297895252747176422284137104093026360710902531740⟩ ⟨false, 0⟩ ⟨false,
  1517916371825290604962310929816464959956681876207932387626826720812526706218⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_431_1200 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 431) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1517916371825290604962310929816464959956681876207932387626826720812526706218⟩ ⟨false, 0⟩ ⟨false,
  1445651563044126824726123454192250826251732934614231563198403812046790628112⟩ ⟨false,
  73476772044211306759308737555147947054777321225836523684819740766436706822⟩ = true := by
  decide +kernel

theorem b_431_1600 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 431) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1445651563044126824726123454192250826251732934614231563198403812046790628112⟩ ⟨false,
  73476772044211306759308737555147947054777321225836523684819740766436706822⟩ ⟨false,
  1336499715495568131533781141801069273049496425687613171302537736439704970722⟩ ⟨false,
  182628619592769999951651049946329500257013830152454915580685816373522364212⟩ = true := by
  decide +kernel

theorem b_431_2000 : bothSeg evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 431) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1336499715495568131533781141801069273049496425687613171302537736439704970722⟩ ⟨false,
  182628619592769999951651049946329500257013830152454915580685816373522364212⟩ ⟨false,
  1338208754150293089540464353265612904258551707494331036481892851472206702730⟩ ⟨false,
  189325643018852569859675653023526204157635042097889934270607332463742295856⟩ = true := by
  decide +kernel

theorem b_431_2400 : bothLoop evalE (oGrid.idx 431) (oGrid.dm 431) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 431) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1338208754150293089540464353265612904258551707494331036481892851472206702730⟩ ⟨false,
  189325643018852569859675653023526204157635042097889934270607332463742295856⟩ = true := by
  decide +kernel

theorem o_row_431 : oGrid.row evalE 431 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_431_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_431_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_431_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_431_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_431_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_431_2000).1
    (bothLoop_sound b_431_2400).1))))))

theorem n_row_431 : nGrid.row evalE 431 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_431_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_431_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_431_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_431_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_431_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_431_2000).2 (bothLoop_sound b_431_2400).2))))))

end SandierSerfaty.CertData.Box
