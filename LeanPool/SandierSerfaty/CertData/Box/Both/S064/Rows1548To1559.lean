/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1548–1559

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1548_0 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77770651816934048388730885430652245764187453263866501996744135367138293994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_400 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 400 ⟨false,
  77770651816934048388730885430652245764187453263866501996744135367138293994⟩ ⟨false, 0⟩ ⟨false,
  141293768297271624095813949099008525485823325783992040637869146246230351712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_800 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 800 ⟨false,
  141293768297271624095813949099008525485823325783992040637869146246230351712⟩ ⟨false, 0⟩ ⟨false,
  218855263479308081850359713418023993075838974365527448400625433551683015374⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_1200 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 1200 ⟨false,
  218855263479308081850359713418023993075838974365527448400625433551683015374⟩ ⟨false, 0⟩ ⟨false,
  342037080709364947840467058614243070512176019079295062929049126717600135194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_1600 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 1600 ⟨false,
  342037080709364947840467058614243070512176019079295062929049126717600135194⟩ ⟨false, 0⟩ ⟨false,
  514263172362380435683882624640650349618188265994455124297095256574588616400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_2000 : bothSeg evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr 400 2000 ⟨false,
  514263172362380435683882624640650349618188265994455124297095256574588616400⟩ ⟨false, 0⟩ ⟨false,
  734143200737546698404087304746036345879606551706810288626872862058035718712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1548_2400 : bothLoop evalE (oGrid.idx 1548) (oGrid.dm 1548) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1548) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  734143200737546698404087304746036345879606551706810288626872862058035718712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1548 : oGrid.row evalE 1548 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1548_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1548_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1548_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1548_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1548_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1548_2000).1
    (bothLoop_sound b_1548_2400).1))))))

theorem n_row_1548 : nGrid.row evalE 1548 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1548_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1548_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1548_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1548_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1548_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1548_2000).2 (bothLoop_sound b_1548_2400).2))))))

theorem b_1549_0 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77828517420838581330345263342140783621163192592246124312321193376148396040⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_400 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 400 ⟨false,
  77828517420838581330345263342140783621163192592246124312321193376148396040⟩ ⟨false, 0⟩ ⟨false,
  141157412035014324359539606091844880346405099256020579503576052918361389678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_800 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 800 ⟨false,
  141157412035014324359539606091844880346405099256020579503576052918361389678⟩ ⟨false, 0⟩ ⟨false,
  219056594792799512553824301581270884806637523095489425538527240123138697248⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_1200 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219056594792799512553824301581270884806637523095489425538527240123138697248⟩ ⟨false, 0⟩ ⟨false,
  342544048407699753794331152376178636101681509967246720476638587965700867300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_1600 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 1600 ⟨false,
  342544048407699753794331152376178636101681509967246720476638587965700867300⟩ ⟨false, 0⟩ ⟨false,
  515038871672231605860187655162633405412482755273678755988182652480407040482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_2000 : bothSeg evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr 400 2000 ⟨false,
  515038871672231605860187655162633405412482755273678755988182652480407040482⟩ ⟨false, 0⟩ ⟨false,
  735157879306125556375168701644340261663475801452941552016106613399227541824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1549_2400 : bothLoop evalE (oGrid.idx 1549) (oGrid.dm 1549) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1549) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  735157879306125556375168701644340261663475801452941552016106613399227541824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1549 : oGrid.row evalE 1549 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1549_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1549_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1549_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1549_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1549_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1549_2000).1
    (bothLoop_sound b_1549_2400).1))))))

theorem n_row_1549 : nGrid.row evalE 1549 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1549_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1549_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1549_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1549_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1549_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1549_2000).2 (bothLoop_sound b_1549_2400).2))))))

theorem b_1550_0 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77870678943283512374118391042857230001826502749118180072545013064291964720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_400 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 400 ⟨false,
  77870678943283512374118391042857230001826502749118180072545013064291964720⟩ ⟨false, 0⟩ ⟨false,
  141009735245970358911474784356130022572821543300890228701179928537866457146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_800 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 800 ⟨false,
  141009735245970358911474784356130022572821543300890228701179928537866457146⟩ ⟨false, 0⟩ ⟨false,
  219247357067665576465685353444383608419631873436350503672991548814691003258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_1200 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219247357067665576465685353444383608419631873436350503672991548814691003258⟩ ⟨false, 0⟩ ⟨false,
  343040425425757800032663212491238721357223507076279879602480745361402079238⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_1600 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 1600 ⟨false,
  343040425425757800032663212491238721357223507076279879602480745361402079238⟩ ⟨false, 0⟩ ⟨false,
  515803990771692976945131940394140058517928309049487324121568092648875658232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_2000 : bothSeg evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr 400 2000 ⟨false,
  515803990771692976945131940394140058517928309049487324121568092648875658232⟩ ⟨false, 0⟩ ⟨false,
  736162006329887534246715305334338026326211931588938214867038710765171494814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1550_2400 : bothLoop evalE (oGrid.idx 1550) (oGrid.dm 1550) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1550) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  736162006329887534246715305334338026326211931588938214867038710765171494814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1550 : oGrid.row evalE 1550 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1550_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1550_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1550_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1550_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1550_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1550_2000).1
    (bothLoop_sound b_1550_2400).1))))))

theorem n_row_1550 : nGrid.row evalE 1550 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1550_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1550_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1550_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1550_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1550_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1550_2000).2 (bothLoop_sound b_1550_2400).2))))))

theorem b_1551_0 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77897103204485447065945717664204232201058885356020000762152665154550421732⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_400 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 400 ⟨false,
  77897103204485447065945717664204232201058885356020000762152665154550421732⟩ ⟨false, 0⟩ ⟨false,
  140851008594852034007872395718076408326574757015064203533971488335488921306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_800 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 800 ⟨false,
  140851008594852034007872395718076408326574757015064203533971488335488921306⟩ ⟨false, 0⟩ ⟨false,
  219427768324188882499654210019583646101213775613769031759927046469653712974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_1200 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219427768324188882499654210019583646101213775613769031759927046469653712974⟩ ⟨false, 0⟩ ⟨false,
  343526429757442419976906580125892060978202480065421025817010221326145904824⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_1600 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 1600 ⟨false,
  343526429757442419976906580125892060978202480065421025817010221326145904824⟩ ⟨false, 0⟩ ⟨false,
  516558747601892984494032380957034613201482675686173914439397126522483576028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_2000 : bothSeg evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr 400 2000 ⟨false,
  516558747601892984494032380957034613201482675686173914439397126522483576028⟩ ⟨false, 0⟩ ⟨false,
  737155799693606569367928999968305148089290283630367877790846388332698459242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1551_2400 : bothLoop evalE (oGrid.idx 1551) (oGrid.dm 1551) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1551) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  737155799693606569367928999968305148089290283630367877790846388332698459242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1551 : oGrid.row evalE 1551 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1551_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1551_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1551_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1551_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1551_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1551_2000).1
    (bothLoop_sound b_1551_2400).1))))))

theorem n_row_1551 : nGrid.row evalE 1551 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1551_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1551_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1551_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1551_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1551_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1551_2000).2 (bothLoop_sound b_1551_2400).2))))))

theorem b_1552_0 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77907769917309257945440996176854361535879132955464551275622062850072192264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_400 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 400 ⟨false,
  77907769917309257945440996176854361535879132955464551275622062850072192264⟩ ⟨false, 0⟩ ⟨false,
  140681497135142386049766967256255602223908275561723235269029232442661065656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_800 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 800 ⟨false,
  140681497135142386049766967256255602223908275561723235269029232442661065656⟩ ⟨false, 0⟩ ⟨false,
  219598043010000029572259169040728717374039650765794772498139815541243421082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_1200 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219598043010000029572259169040728717374039650765794772498139815541243421082⟩ ⟨false, 0⟩ ⟨false,
  344002275824096383068823845939511290542748435628171977896578081869250399948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_1600 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 1600 ⟨false,
  344002275824096383068823845939511290542748435628171977896578081869250399948⟩ ⟨false, 0⟩ ⟨false,
  517303356531499086888616932753369603127858532700573465979266012931016472822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_2000 : bothSeg evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr 400 2000 ⟨false,
  517303356531499086888616932753369603127858532700573465979266012931016472822⟩ ⟨false, 0⟩ ⟨false,
  738139473709670929507042598781622429133062479367886885113272901927033662552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1552_2400 : bothLoop evalE (oGrid.idx 1552) (oGrid.dm 1552) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1552) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  738139473709670929507042598781622429133062479367886885113272901927033662552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1552 : oGrid.row evalE 1552 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1552_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1552_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1552_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1552_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1552_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1552_2000).1
    (bothLoop_sound b_1552_2400).1))))))

theorem n_row_1552 : nGrid.row evalE 1552 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1552_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1552_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1552_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1552_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1552_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1552_2000).2 (bothLoop_sound b_1552_2400).2))))))

theorem b_1553_0 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77902710771947761547215101951129847913544243687192844288626925981849671484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_400 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 400 ⟨false,
  77902710771947761547215101951129847913544243687192844288626925981849671484⟩ ⟨false, 0⟩ ⟨false,
  140501513414351738516090082135052121269910614918075026603658099383341478636⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_800 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 800 ⟨false,
  140501513414351738516090082135052121269910614918075026603658099383341478636⟩ ⟨false, 0⟩ ⟨false,
  219758445709087831430160099381950932752880424663981835042063567127263007372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_1200 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219758445709087831430160099381950932752880424663981835042063567127263007372⟩ ⟨false, 0⟩ ⟨false,
  344468228183511905097846280894243296418961663478487689856742402736723160146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_1600 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 1600 ⟨false,
  344468228183511905097846280894243296418961663478487689856742402736723160146⟩ ⟨false, 0⟩ ⟨false,
  518038082065727614878340960045613963642580101363780813890047800308043464992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_2000 : bothSeg evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr 400 2000 ⟨false,
  518038082065727614878340960045613963642580101363780813890047800308043464992⟩ ⟨false, 0⟩ ⟨false,
  739113292827092983919581514210213679786860116956174259848583705672378062346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1553_2400 : bothLoop evalE (oGrid.idx 1553) (oGrid.dm 1553) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1553) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  739113292827092983919581514210213679786860116956174259848583705672378062346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1553 : oGrid.row evalE 1553 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1553_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1553_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1553_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1553_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1553_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1553_2000).1
    (bothLoop_sound b_1553_2400).1))))))

theorem n_row_1553 : nGrid.row evalE 1553 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1553_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1553_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1553_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1553_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1553_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1553_2000).2 (bothLoop_sound b_1553_2400).2))))))

theorem b_1554_0 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77881959293149058795240139207771557735016716645560086308230917173979970446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_400 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 400 ⟨false,
  77881959293149058795240139207771557735016716645560086308230917173979970446⟩ ⟨false, 0⟩ ⟨false,
  140311362948114379794655117289528667031209016803524911205850681179824737090⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_800 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 800 ⟨false,
  140311362948114379794655117289528667031209016803524911205850681179824737090⟩ ⟨false, 0⟩ ⟨false,
  219909234555678678601674365969000379300006318595184309180786021861534404896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_1200 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 1200 ⟨false,
  219909234555678678601674365969000379300006318595184309180786021861534404896⟩ ⟨false, 0⟩ ⟨false,
  344924544943809796118621325649816807597017873106911082967229247738175407726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_1600 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 1600 ⟨false,
  344924544943809796118621325649816807597017873106911082967229247738175407726⟩ ⟨false, 0⟩ ⟨false,
  518763182260222758931778886755930130545669491883454028996646902740000081880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_2000 : bothSeg evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr 400 2000 ⟨false,
  518763182260222758931778886755930130545669491883454028996646902740000081880⟩ ⟨false, 0⟩ ⟨false,
  740077515045388112252130000106998854033186675129330791174434763187066633856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1554_2400 : bothLoop evalE (oGrid.idx 1554) (oGrid.dm 1554) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1554) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  740077515045388112252130000106998854033186675129330791174434763187066633856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1554 : oGrid.row evalE 1554 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1554_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1554_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1554_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1554_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1554_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1554_2000).1
    (bothLoop_sound b_1554_2400).1))))))

theorem n_row_1554 : nGrid.row evalE 1554 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1554_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1554_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1554_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1554_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1554_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1554_2000).2 (bothLoop_sound b_1554_2400).2))))))

theorem b_1555_0 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77845557950445571711451484658001853452423901822690925102900269680538171174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_400 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 400 ⟨false,
  77845557950445571711451484658001853452423901822690925102900269680538171174⟩ ⟨false, 0⟩ ⟨false,
  140111359558834706623603989162800884767069029862388621576183630142054422188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_800 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 800 ⟨false,
  140111359558834706623603989162800884767069029862388621576183630142054422188⟩ ⟨false, 0⟩ ⟨false,
  220050678808235289664458767366278358785748811729071968429649876157890682512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_1200 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220050678808235289664458767366278358785748811729071968429649876157890682512⟩ ⟨false, 0⟩ ⟨false,
  345371495337437998149745658276722991324250491526593319466007644485110589498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_1600 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 1600 ⟨false,
  345371495337437998149745658276722991324250491526593319466007644485110589498⟩ ⟨false, 0⟩ ⟨false,
  519478926295054946588920614760876121482392310792596988234547184581160299740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_2000 : bothSeg evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr 400 2000 ⟨false,
  519478926295054946588920614760876121482392310792596988234547184581160299740⟩ ⟨false, 0⟩ ⟨false,
  741032409488573003472630979168256707378767533570672906297610560148024568120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1555_2400 : bothLoop evalE (oGrid.idx 1555) (oGrid.dm 1555) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1555) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  741032409488573003472630979168256707378767533570672906297610560148024568120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1555 : oGrid.row evalE 1555 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1555_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1555_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1555_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1555_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1555_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1555_2000).1
    (bothLoop_sound b_1555_2400).1))))))

theorem n_row_1555 : nGrid.row evalE 1555 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1555_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1555_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1555_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1555_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1555_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1555_2000).2 (bothLoop_sound b_1555_2400).2))))))

theorem b_1556_0 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77793597600634131522405938831608505834477080381013387006873352334530504812⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_400 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 400 ⟨false,
  77793597600634131522405938831608505834477080381013387006873352334530504812⟩ ⟨false, 0⟩ ⟨false,
  139901844164505449413375082698941316235012436319825684306542881938536126414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_800 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 800 ⟨false,
  139901844164505449413375082698941316235012436319825684306542881938536126414⟩ ⟨false, 0⟩ ⟨false,
  220183075197916454228681607412325388344744500929777397370937668991752392716⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_1200 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220183075197916454228681607412325388344744500929777397370937668991752392716⟩ ⟨false, 0⟩ ⟨false,
  345809376069631115052062489984278289218091413184365861284397875277715006632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_1600 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 1600 ⟨false,
  345809376069631115052062489984278289218091413184365861284397875277715006632⟩ ⟨false, 0⟩ ⟨false,
  520185610823180212212592780678953338221050062821486729858798363625734411584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_2000 : bothSeg evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr 400 2000 ⟨false,
  520185610823180212212592780678953338221050062821486729858798363625734411584⟩ ⟨false, 0⟩ ⟨false,
  741978272753624947225638205526208742419395946520562992963480803369972971086⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1556_2400 : bothLoop evalE (oGrid.idx 1556) (oGrid.dm 1556) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1556) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  741978272753624947225638205526208742419395946520562992963480803369972971086⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1556 : oGrid.row evalE 1556 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1556_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1556_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1556_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1556_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1556_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1556_2000).1
    (bothLoop_sound b_1556_2400).1))))))

theorem n_row_1556 : nGrid.row evalE 1556 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1556_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1556_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1556_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1556_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1556_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1556_2000).2 (bothLoop_sound b_1556_2400).2))))))

theorem b_1557_0 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77726188213802268390689230347547110968762134865310669045918538614074447792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_400 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 400 ⟨false,
  77726188213802268390689230347547110968762134865310669045918538614074447792⟩ ⟨false, 0⟩ ⟨false,
  139683183165651912994700565544657080099146864004176732414979831867747688632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_800 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 800 ⟨false,
  139683183165651912994700565544657080099146864004176732414979831867747688632⟩ ⟨false, 0⟩ ⟨false,
  220306749041346443873601839323163050911148972160973746144660132138495248558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_1200 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220306749041346443873601839323163050911148972160973746144660132138495248558⟩ ⟨false, 0⟩ ⟨false,
  346238512431179610823486264720495225288320143241438835329860185820486776658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_1600 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 1600 ⟨false,
  346238512431179610823486264720495225288320143241438835329860185820486776658⟩ ⟨false, 0⟩ ⟨false,
  520883561083209235375808925186855830934296434926743132330944841421347294564⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_2000 : bothSeg evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr 400 2000 ⟨false,
  520883561083209235375808925186855830934296434926743132330944841421347294564⟩ ⟨false, 0⟩ ⟨false,
  742915430023250793849522651531259939844718087999368245700490901143752723252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1557_2400 : bothLoop evalE (oGrid.idx 1557) (oGrid.dm 1557) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1557) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  742915430023250793849522651531259939844718087999368245700490901143752723252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1557 : oGrid.row evalE 1557 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1557_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1557_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1557_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1557_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1557_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1557_2000).1
    (bothLoop_sound b_1557_2400).1))))))

theorem n_row_1557 : nGrid.row evalE 1557 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1557_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1557_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1557_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1557_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1557_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1557_2000).2 (bothLoop_sound b_1557_2400).2))))))

theorem b_1558_0 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77643449091705107013040484729623275525558288550085534614944392736269775614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_400 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 400 ⟨false,
  77643449091705107013040484729623275525558288550085534614944392736269775614⟩ ⟨false, 0⟩ ⟨false,
  139455739793719120056459321268582248546325863147991571518427080773276276590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_800 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 800 ⟨false,
  139455739793719120056459321268582248546325863147991571518427080773276276590⟩ ⟨false, 0⟩ ⟨false,
  220422022118602476645122072383722948500742183984603244391058329432727665152⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_1200 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220422022118602476645122072383722948500742183984603244391058329432727665152⟩ ⟨false, 0⟩ ⟨false,
  346659226176417061916969497648949153205898576558263084500832491025508963706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_1600 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 1600 ⟨false,
  346659226176417061916969497648949153205898576558263084500832491025508963706⟩ ⟨false, 0⟩ ⟨false,
  521573098777394433491503688032017312535283561228329560541999282811853116668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_2000 : bothSeg evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr 400 2000 ⟨false,
  521573098777394433491503688032017312535283561228329560541999282811853116668⟩ ⟨false, 0⟩ ⟨false,
  743844202943873968662285185807522043949355929133289290951186425579191861832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1558_2400 : bothLoop evalE (oGrid.idx 1558) (oGrid.dm 1558) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1558) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  743844202943873968662285185807522043949355929133289290951186425579191861832⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1558 : oGrid.row evalE 1558 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1558_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1558_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1558_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1558_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1558_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1558_2000).1
    (bothLoop_sound b_1558_2400).1))))))

theorem n_row_1558 : nGrid.row evalE 1558 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1558_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1558_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1558_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1558_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1558_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1558_2000).2 (bothLoop_sound b_1558_2400).2))))))

theorem b_1559_0 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  77545527030250801143932914866753370588374500586314299011766811752078517688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_400 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 400 ⟨false,
  77545527030250801143932914866753370588374500586314299011766811752078517688⟩ ⟨false, 0⟩ ⟨false,
  139219896710113914837145380565695089112310794265569989274476197572785664820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_800 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 800 ⟨false,
  139219896710113914837145380565695089112310794265569989274476197572785664820⟩ ⟨false, 0⟩ ⟨false,
  220529238954182375695375696476550478520462027005955178403374326792527867474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_1200 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 1200 ⟨false,
  220529238954182375695375696476550478520462027005955178403374326792527867474⟩ ⟨false, 0⟩ ⟨false,
  347071861804187604161721658411077105879172513497030319799943460424553723118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_1600 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 1600 ⟨false,
  347071861804187604161721658411077105879172513497030319799943460424553723118⟩ ⟨false, 0⟩ ⟨false,
  522254568352597249264600796386697540403503703274673001665695409267757192396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_2000 : bothSeg evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr 400 2000 ⟨false,
  522254568352597249264600796386697540403503703274673001665695409267757192396⟩ ⟨false, 0⟩ ⟨false,
  744764935906601681096121405466547276663363684990707327794284189005040213466⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1559_2400 : bothLoop evalE (oGrid.idx 1559) (oGrid.dm 1559) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1559) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  744764935906601681096121405466547276663363684990707327794284189005040213466⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1559 : oGrid.row evalE 1559 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1559_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1559_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1559_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1559_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1559_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1559_2000).1
    (bothLoop_sound b_1559_2400).1))))))

theorem n_row_1559 : nGrid.row evalE 1559 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1559_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1559_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1559_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1559_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1559_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1559_2000).2 (bothLoop_sound b_1559_2400).2))))))

end SandierSerfaty.CertData.Box
