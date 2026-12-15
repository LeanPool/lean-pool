/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1596–1607

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1596_0 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66570550260530751958095961187282190913603763287621435955604944608463243814⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_400 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 400 ⟨false,
  66570550260530751958095961187282190913603763287621435955604944608463243814⟩ ⟨false, 0⟩ ⟨false,
  129120465854450788455643313150795810074327207973648644845766633682563192256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_800 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 800 ⟨false,
  129120465854450788455643313150795810074327207973648644845766633682563192256⟩ ⟨false, 0⟩ ⟨false,
  223157101230344096860201986573777152383130023086651685040490471841064097412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_1200 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223157101230344096860201986573777152383130023086651685040490471841064097412⟩ ⟨false, 0⟩ ⟨false,
  360984614326088307870818954205885925707402265428434955682962612718060220762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_1600 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 1600 ⟨false,
  360984614326088307870818954205885925707402265428434955682962612718060220762⟩ ⟨false, 0⟩ ⟨false,
  546120739674719927756125040283001664389372944271001455350129201179651282448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_2000 : bothSeg evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr 400 2000 ⟨false,
  546120739674719927756125040283001664389372944271001455350129201179651282448⟩ ⟨false, 0⟩ ⟨false,
  777503147046974926158102828969382634769343990871938727236738626047708961540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1596_2400 : bothLoop evalE (oGrid.idx 1596) (oGrid.dm 1596) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1596) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  777503147046974926158102828969382634769343990871938727236738626047708961540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1596 : oGrid.row evalE 1596 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1596_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1596_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1596_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1596_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1596_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1596_2000).1
    (bothLoop_sound b_1596_2400).1))))))

theorem n_row_1596 : nGrid.row evalE 1596 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1596_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1596_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1596_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1596_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1596_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1596_2000).2 (bothLoop_sound b_1596_2400).2))))))

theorem b_1597_0 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66205011069444892508605077758077265076533984547498304746865825708141598330⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_400 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 400 ⟨false,
  66205011069444892508605077758077265076533984547498304746865825708141598330⟩ ⟨false, 0⟩ ⟨false,
  128945971732878947392377600399228959545388397848612174373024302180807760960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_800 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 800 ⟨false,
  128945971732878947392377600399228959545388397848612174373024302180807760960⟩ ⟨false, 0⟩ ⟨false,
  223325611937559348954913735890585747491964389248571467810672323416971406906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_1200 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223325611937559348954913735890585747491964389248571467810672323416971406906⟩ ⟨false, 0⟩ ⟨false,
  361457694403756525305447583495849583967393545905957122580455877962374745674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_1600 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 1600 ⟨false,
  361457694403756525305447583495849583967393545905957122580455877962374745674⟩ ⟨false, 0⟩ ⟨false,
  546862996079935997904634899608227412883441346679175457913483465536029942160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_2000 : bothSeg evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr 400 2000 ⟨false,
  546862996079935997904634899608227412883441346679175457913483465536029942160⟩ ⟨false, 0⟩ ⟨false,
  778485696377841582688514612267520347974187012282784295523863125900136753874⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1597_2400 : bothLoop evalE (oGrid.idx 1597) (oGrid.dm 1597) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1597) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  778485696377841582688514612267520347974187012282784295523863125900136753874⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1597 : oGrid.row evalE 1597 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1597_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1597_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1597_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1597_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1597_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1597_2000).1
    (bothLoop_sound b_1597_2400).1))))))

theorem n_row_1597 : nGrid.row evalE 1597 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1597_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1597_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1597_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1597_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1597_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1597_2000).2 (bothLoop_sound b_1597_2400).2))))))

theorem b_1598_0 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65843833874161041086600003701155934030234024525925964865656407643847561356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_400 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 400 ⟨false,
  65843833874161041086600003701155934030234024525925964865656407643847561356⟩ ⟨false, 0⟩ ⟨false,
  128783687826831181838275624217574024245075743421161216274849985598138545690⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_800 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 800 ⟨false,
  128783687826831181838275624217574024245075743421161216274849985598138545690⟩ ⟨false, 0⟩ ⟨false,
  223506268170673244218950056727512168248966616597895525551288074470107043094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_1200 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223506268170673244218950056727512168248966616597895525551288074470107043094⟩ ⟨false, 0⟩ ⟨false,
  361942897198996939284595428098305380984556754859942434005670783888379806744⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_1600 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 1600 ⟨false,
  361942897198996939284595428098305380984556754859942434005670783888379806744⟩ ⟨false, 0⟩ ⟨false,
  547617383249011596564269207258347600793018842886825802681048343944721046840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_2000 : bothSeg evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr 400 2000 ⟨false,
  547617383249011596564269207258347600793018842886825802681048343944721046840⟩ ⟨false, 0⟩ ⟨false,
  779480402516719746608158166532010036986635896644935772050394118205682085104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1598_2400 : bothLoop evalE (oGrid.idx 1598) (oGrid.dm 1598) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1598) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  779480402516719746608158166532010036986635896644935772050394118205682085104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1598 : oGrid.row evalE 1598 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1598_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1598_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1598_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1598_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1598_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1598_2000).1
    (bothLoop_sound b_1598_2400).1))))))

theorem n_row_1598 : nGrid.row evalE 1598 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1598_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1598_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1598_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1598_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1598_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1598_2000).2 (bothLoop_sound b_1598_2400).2))))))

theorem b_1599_0 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65487633885304201557638303175299924186063476172178816692190210394206026364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_400 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 400 ⟨false,
  65487633885304201557638303175299924186063476172178816692190210394206026364⟩ ⟨false, 0⟩ ⟨false,
  128634075841971366684427157304928737979747832051920440767478752905165047328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_800 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 800 ⟨false,
  128634075841971366684427157304928737979747832051920440767478752905165047328⟩ ⟨false, 0⟩ ⟨false,
  223699531665328141900362336100388508754519368121296167151719519978036961706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_1200 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223699531665328141900362336100388508754519368121296167151719519978036961706⟩ ⟨false, 0⟩ ⟨false,
  362440684425227962810181831186703063273219330729118278631924009709182012106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_1600 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 1600 ⟨false,
  362440684425227962810181831186703063273219330729118278631924009709182012106⟩ ⟨false, 0⟩ ⟨false,
  548384362847192810301665472977104711598841145249748957516042250550247161438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_2000 : bothSeg evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr 400 2000 ⟨false,
  548384362847192810301665472977104711598841145249748957516042250550247161438⟩ ⟨false, 0⟩ ⟨false,
  780487727076027730316212489983741446472440667119050292257338729609257405242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1599_2400 : bothLoop evalE (oGrid.idx 1599) (oGrid.dm 1599) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1599) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  780487727076027730316212489983741446472440667119050292257338729609257405242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1599 : oGrid.row evalE 1599 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1599_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1599_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1599_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1599_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1599_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1599_2000).1
    (bothLoop_sound b_1599_2400).1))))))

theorem n_row_1599 : nGrid.row evalE 1599 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1599_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1599_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1599_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1599_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1599_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1599_2000).2 (bothLoop_sound b_1599_2400).2))))))

theorem b_1600_0 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  65137012459468084974461781294113003712030316878448053040562303641295299672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_400 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 400 ⟨false,
  65137012459468084974461781294113003712030316878448053040562303641295299672⟩ ⟨false, 0⟩ ⟨false,
  128497585425013144541810336750261514075120545841689349555032615139996169082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_800 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 800 ⟨false,
  128497585425013144541810336750261514075120545841689349555032615139996169082⟩ ⟨false, 0⟩ ⟨false,
  223905852098229593415805768800269415753215549370932402645097164416609338190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_1200 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223905852098229593415805768800269415753215549370932402645097164416609338190⟩ ⟨false, 0⟩ ⟨false,
  362951505737012860479488928239486347581221791090382848606709151094084875928⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_1600 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 1600 ⟨false,
  362951505737012860479488928239486347581221791090382848606709151094084875928⟩ ⟨false, 0⟩ ⟨false,
  549164384480962691546637267477722793995208472960013159184560691794373652782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_2000 : bothSeg evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr 400 2000 ⟨false,
  549164384480962691546637267477722793995208472960013159184560691794373652782⟩ ⟨false, 0⟩ ⟨false,
  781508119609492384932146502128514897739416449099430570093509164849972084892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1600_2400 : bothLoop evalE (oGrid.idx 1600) (oGrid.dm 1600) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1600) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  781508119609492384932146502128514897739416449099430570093509164849972084892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1600 : oGrid.row evalE 1600 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1600_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1600_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1600_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1600_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1600_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1600_2000).1
    (bothLoop_sound b_1600_2400).1))))))

theorem n_row_1600 : nGrid.row evalE 1600 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1600_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1600_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1600_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1600_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1600_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1600_2000).2 (bothLoop_sound b_1600_2400).2))))))

theorem b_1601_0 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64792566395835125082960033177686429497539253850880440719533880814743993362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_400 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 400 ⟨false,
  64792566395835125082960033177686429497539253850880440719533880814743993362⟩ ⟨false, 0⟩ ⟨false,
  128374644839003403378087510725924412657375526830738423358895211177574526782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_800 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 800 ⟨false,
  128374644839003403378087510725924412657375526830738423358895211177574526782⟩ ⟨false, 0⟩ ⟨false,
  224125657762429706335548146612818064544783843687727650197139120149842589110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_1200 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 1200 ⟨false,
  224125657762429706335548146612818064544783843687727650197139120149842589110⟩ ⟨false, 0⟩ ⟨false,
  363475789405342919287123030950569715518877520100413993893243346158757310056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_1600 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 1600 ⟨false,
  363475789405342919287123030950569715518877520100413993893243346158757310056⟩ ⟨false, 0⟩ ⟨false,
  549957876373324278975489346611839662862525378469369044814875220768540505200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_2000 : bothSeg evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr 400 2000 ⟨false,
  549957876373324278975489346611839662862525378469369044814875220768540505200⟩ ⟨false, 0⟩ ⟨false,
  782542008287432043637154501474858422519039037330689238307277969158217966076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1601_2400 : bothLoop evalE (oGrid.idx 1601) (oGrid.dm 1601) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1601) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  782542008287432043637154501474858422519039037330689238307277969158217966076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1601 : oGrid.row evalE 1601 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1601_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1601_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1601_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1601_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1601_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1601_2000).1
    (bothLoop_sound b_1601_2400).1))))))

theorem n_row_1601 : nGrid.row evalE 1601 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1601_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1601_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1601_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1601_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1601_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1601_2000).2 (bothLoop_sound b_1601_2400).2))))))

theorem b_1602_0 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64454871861301768147324556348339221428020967994292368013050698924823936688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_400 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 400 ⟨false,
  64454871861301768147324556348339221428020967994292368013050698924823936688⟩ ⟨false, 0⟩ ⟨false,
  128265663429066276039112480395864046835372579673659452684982599287938165276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_800 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 800 ⟨false,
  128265663429066276039112480395864046835372579673659452684982599287938165276⟩ ⟨false, 0⟩ ⟨false,
  224359358033071030647175287100379965853689533383926249229927178723289603700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_1200 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 1200 ⟨false,
  224359358033071030647175287100379965853689533383926249229927178723289603700⟩ ⟨false, 0⟩ ⟨false,
  364013944783381142127614464912051567219636380664745798313885413457923917312⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_1600 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 1600 ⟨false,
  364013944783381142127614464912051567219636380664745798313885413457923917312⟩ ⟨false, 0⟩ ⟨false,
  550765247829544140806727146194397276947631505707712976664191894598230222888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_2000 : bothSeg evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr 400 2000 ⟨false,
  550765247829544140806727146194397276947631505707712976664191894598230222888⟩ ⟨false, 0⟩ ⟨false,
  783589802362499987962057388840126704100130821462911168982665075557009288026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1602_2400 : bothLoop evalE (oGrid.idx 1602) (oGrid.dm 1602) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1602) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  783589802362499987962057388840126704100130821462911168982665075557009288026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1602 : oGrid.row evalE 1602 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1602_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1602_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1602_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1602_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1602_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1602_2000).1
    (bothLoop_sound b_1602_2400).1))))))

theorem n_row_1602 : nGrid.row evalE 1602 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1602_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1602_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1602_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1602_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1602_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1602_2000).2 (bothLoop_sound b_1602_2400).2))))))

theorem b_1603_0 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  64124499012147346443585235127598502140617730604550375036546532288922094242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_400 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 400 ⟨false,
  64124499012147346443585235127598502140617730604550375036546532288922094242⟩ ⟨false, 0⟩ ⟨false,
  128171039875937610766292075158966921139001801295756294659178428756488758616⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_800 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 800 ⟨false,
  128171039875937610766292075158966921139001801295756294659178428756488758616⟩ ⟨false, 0⟩ ⟨false,
  224607351620920916407910065421550462588852391975692929709337256811003000498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_1200 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 1200 ⟨false,
  224607351620920916407910065421550462588852391975692929709337256811003000498⟩ ⟨false, 0⟩ ⟨false,
  364566370559996413107695780851533130482851924773699353476906192735768279348⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_1600 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 1600 ⟨false,
  364566370559996413107695780851533130482851924773699353476906192735768279348⟩ ⟨false, 0⟩ ⟨false,
  551586897490686390118021048662836435080555235211583629379532464790343781328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_2000 : bothSeg evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr 400 2000 ⟨false,
  551586897490686390118021048662836435080555235211583629379532464790343781328⟩ ⟨false, 0⟩ ⟨false,
  784651900423218386130690673248877660605258618118958965340917747524921343990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1603_2400 : bothLoop evalE (oGrid.idx 1603) (oGrid.dm 1603) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1603) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  784651900423218386130690673248877660605258618118958965340917747524921343990⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1603 : oGrid.row evalE 1603 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1603_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1603_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1603_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1603_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1603_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1603_2000).1
    (bothLoop_sound b_1603_2400).1))))))

theorem n_row_1603 : nGrid.row evalE 1603 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1603_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1603_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1603_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1603_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1603_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1603_2000).2 (bothLoop_sound b_1603_2400).2))))))

theorem b_1604_0 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63801999682314744155001885883639887062576690545480924688284048708771396124⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_400 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 400 ⟨false,
  63801999682314744155001885883639887062576690545480924688284048708771396124⟩ ⟨false, 0⟩ ⟨false,
  128091150735763555755620408933725720544857281354798979713614139090393020468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_800 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 800 ⟨false,
  128091150735763555755620408933725720544857281354798979713614139090393020468⟩ ⟨false, 0⟩ ⟨false,
  224870015112169985830141190382592233163151285553137002472356192372642343700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_1200 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 1200 ⟨false,
  224870015112169985830141190382592233163151285553137002472356192372642343700⟩ ⟨false, 0⟩ ⟨false,
  365133443299561777711979061369941691730905851799757337583520235739301640840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_1600 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 1600 ⟨false,
  365133443299561777711979061369941691730905851799757337583520235739301640840⟩ ⟨false, 0⟩ ⟨false,
  552423201873410815227966255761177333893645186181832838726585894930489804370⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_2000 : bothSeg evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr 400 2000 ⟨false,
  552423201873410815227966255761177333893645186181832838726585894930489804370⟩ ⟨false, 0⟩ ⟨false,
  785728678933776346502479954855958365660712501160962056347653782217846260446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1604_2400 : bothLoop evalE (oGrid.idx 1604) (oGrid.dm 1604) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1604) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  785728678933776346502479954855958365660712501160962056347653782217846260446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1604 : oGrid.row evalE 1604 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1604_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1604_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1604_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1604_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1604_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1604_2000).1
    (bothLoop_sound b_1604_2400).1))))))

theorem n_row_1604 : nGrid.row evalE 1604 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1604_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1604_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1604_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1604_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1604_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1604_2000).2 (bothLoop_sound b_1604_2400).2))))))

theorem b_1605_0 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63487909989927667682763043093689145726235554821419931948097065790091470930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_400 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 400 ⟨false,
  63487909989927667682763043093689145726235554821419931948097065790091470930⟩ ⟨false, 0⟩ ⟨false,
  128026354367588604023313545709281816334626302502587644379155134183489209622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_800 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 800 ⟨false,
  128026354367588604023313545709281816334626302502587644379155134183489209622⟩ ⟨false, 0⟩ ⟨false,
  225147706895920066063871002923075954983055740139975235935313492806661661878⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_1200 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 1200 ⟨false,
  225147706895920066063871002923075954983055740139975235935313492806661661878⟩ ⟨false, 0⟩ ⟨false,
  365715521369442184084867804656504634066641142237834092041160240100678311270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_1600 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 1600 ⟨false,
  365715521369442184084867804656504634066641142237834092041160240100678311270⟩ ⟨false, 0⟩ ⟨false,
  553274519297460471405293494789445289297846336034704540896297241792241958308⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_2000 : bothSeg evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr 400 2000 ⟨false,
  553274519297460471405293494789445289297846336034704540896297241792241958308⟩ ⟨false, 0⟩ ⟨false,
  786820496161517432377018219280152917429810732317298471860560720380274245520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1605_2400 : bothLoop evalE (oGrid.idx 1605) (oGrid.dm 1605) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1605) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  786820496161517432377018219280152917429810732317298471860560720380274245520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1605 : oGrid.row evalE 1605 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1605_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1605_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1605_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1605_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1605_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1605_2000).1
    (bothLoop_sound b_1605_2400).1))))))

theorem n_row_1605 : nGrid.row evalE 1605 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1605_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1605_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1605_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1605_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1605_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1605_2000).2 (bothLoop_sound b_1605_2400).2))))))

theorem b_1606_0 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  63182755064329121841922599306554897717384646209257901375867283078558262282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_400 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 400 ⟨false,
  63182755064329121841922599306554897717384646209257901375867283078558262282⟩ ⟨false, 0⟩ ⟨false,
  127976992006325576468214247974575345496048880856068540769747779857769940804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_800 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 800 ⟨false,
  127976992006325576468214247974575345496048880856068540769747779857769940804⟩ ⟨false, 0⟩ ⟨false,
  225440768237154060565037265505134479896021855256030943181290265573169433278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_1200 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 1200 ⟨false,
  225440768237154060565037265505134479896021855256030943181290265573169433278⟩ ⟨false, 0⟩ ⟨false,
  366312946012964163316786177521892022272988927134259459356705387592342121460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_1600 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 1600 ⟨false,
  366312946012964163316786177521892022272988927134259459356705387592342121460⟩ ⟨false, 0⟩ ⟨false,
  554141190958631211793432733600347957714627079110243230699776684741179477844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_2000 : bothSeg evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr 400 2000 ⟨false,
  554141190958631211793432733600347957714627079110243230699776684741179477844⟩ ⟨false, 0⟩ ⟨false,
  787927693249909116048705474162109249613200809488281992936293559158950607148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1606_2400 : bothLoop evalE (oGrid.idx 1606) (oGrid.dm 1606) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1606) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  787927693249909116048705474162109249613200809488281992936293559158950607148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1606 : oGrid.row evalE 1606 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1606_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1606_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1606_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1606_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1606_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1606_2000).1
    (bothLoop_sound b_1606_2400).1))))))

theorem n_row_1606 : nGrid.row evalE 1606 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1606_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1606_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1606_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1606_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1606_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1606_2000).2 (bothLoop_sound b_1606_2400).2))))))

theorem b_1607_0 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  62887034265043109987224311505299385054517307760470447273513352283199304046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_400 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 400 ⟨false,
  62887034265043109987224311505299385054517307760470447273513352283199304046⟩ ⟨false, 0⟩ ⟨false,
  127943383767166544111627882131200038386125180481730612923929213136944683266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_800 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 800 ⟨false,
  127943383767166544111627882131200038386125180481730612923929213136944683266⟩ ⟨false, 0⟩ ⟨false,
  225749519281146760029159044676859968180807086352400912842245687477829643898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_1200 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 1200 ⟨false,
  225749519281146760029159044676859968180807086352400912842245687477829643898⟩ ⟨false, 0⟩ ⟨false,
  366926037353826449713305182559581147190808327941087740567505949993115798544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_1600 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 1600 ⟨false,
  366926037353826449713305182559581147190808327941087740567505949993115798544⟩ ⟨false, 0⟩ ⟨false,
  555023536933182158528828471716731461155005280832647775015353213259762211226⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_2000 : bothSeg evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr 400 2000 ⟨false,
  555023536933182158528828471716731461155005280832647775015353213259762211226⟩ ⟨false, 0⟩ ⟨false,
  789050590222953173090006901916708734092149115698534930419758256229847793442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1607_2400 : bothLoop evalE (oGrid.idx 1607) (oGrid.dm 1607) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1607) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  789050590222953173090006901916708734092149115698534930419758256229847793442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1607 : oGrid.row evalE 1607 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1607_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1607_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1607_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1607_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1607_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1607_2000).1
    (bothLoop_sound b_1607_2400).1))))))

theorem n_row_1607 : nGrid.row evalE 1607 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1607_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1607_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1607_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1607_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1607_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1607_2000).2 (bothLoop_sound b_1607_2400).2))))))

end SandierSerfaty.CertData.Box
