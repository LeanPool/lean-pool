/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 276–287

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_276_0 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 276) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1809950171424721014272064278224180291920358911152601971139546432830874308512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_276_400 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 276) oGrid.kl oGrid.kr 400 400 ⟨false,
  1809950171424721014272064278224180291920358911152601971139546432830874308512⟩ ⟨false, 0⟩ ⟨false,
  2919489012313253816563517615890974046792392247216827924237486143525283816626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_276_800 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 276) oGrid.kl oGrid.kr 400 800 ⟨false,
  2919489012313253816563517615890974046792392247216827924237486143525283816626⟩ ⟨false, 0⟩ ⟨false,
  3302222704449410388335111660792584781187005332656017467393257684346450159748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_276_1200 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 276) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3302222704449410388335111660792584781187005332656017467393257684346450159748⟩ ⟨false, 0⟩ ⟨false,
  3302886587987742319087689227400244939649193222336830562521158073773749364572⟩ ⟨false,
  33799827333345813677337463817409631797565865351265847454213214052158808020⟩ = true := by
  decide +kernel

theorem b_276_1600 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 276) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3302886587987742319087689227400244939649193222336830562521158073773749364572⟩ ⟨false,
  33799827333345813677337463817409631797565865351265847454213214052158808020⟩ ⟨false,
  3144607242192625256129005462800949122954659178273401998127238225696704236258⟩ ⟨false,
  192426703577360554664989097716628244562181410908091969170023614487428865856⟩ = true := by
  decide +kernel

theorem b_276_2000 : bothSeg evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 276) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3144607242192625256129005462800949122954659178273401998127238225696704236258⟩ ⟨false,
  192426703577360554664989097716628244562181410908091969170023614487428865856⟩ ⟨false,
  3130309420951132457877200965796916860068261489638389098548147345508047673770⟩ ⟨false,
  210413796456935238733939004454337119518058058039018069396547931208929125842⟩ = true := by
  decide +kernel

theorem b_276_2400 : bothLoop evalE (oGrid.idx 276) (oGrid.dm 276) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 276) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3130309420951132457877200965796916860068261489638389098548147345508047673770⟩ ⟨false,
  210413796456935238733939004454337119518058058039018069396547931208929125842⟩ = true := by
  decide +kernel

theorem o_row_276 : oGrid.row evalE 276 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_276_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_276_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_276_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_276_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_276_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_276_2000).1
    (bothLoop_sound b_276_2400).1))))))

theorem n_row_276 : nGrid.row evalE 276 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_276_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_276_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_276_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_276_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_276_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_276_2000).2 (bothLoop_sound b_276_2400).2))))))

theorem b_277_0 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 277) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1802229165987707545920008219635323010483847385015029220932131216145919959342⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_277_400 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 277) oGrid.kl oGrid.kr 400 400 ⟨false,
  1802229165987707545920008219635323010483847385015029220932131216145919959342⟩ ⟨false, 0⟩ ⟨false,
  2906883467358899437401370266167085323705589602682666201503392145778749587366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_277_800 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 277) oGrid.kl oGrid.kr 400 800 ⟨false,
  2906883467358899437401370266167085323705589602682666201503392145778749587366⟩ ⟨false, 0⟩ ⟨false,
  3287594601183809971233406306521442482354426004558305800163056753313366867966⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_277_1200 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 277) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3287594601183809971233406306521442482354426004558305800163056753313366867966⟩ ⟨false, 0⟩ ⟨false,
  3287939715914671077771184132048948801304657206081601109187490534674625680056⟩ ⟨false,
  33738755129035750432223008236827384328500435805011608127710956851349428504⟩ = true := by
  decide +kernel

theorem b_277_1600 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 277) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3287939715914671077771184132048948801304657206081601109187490534674625680056⟩ ⟨false,
  33738755129035750432223008236827384328500435805011608127710956851349428504⟩ ⟨false,
  3129601205272239682459631881870185665082157042109136920064657076408932929622⟩ ⟨false,
  192408621410931845236722857211523972006696655222801592334957289278444180300⟩ = true := by
  decide +kernel

theorem b_277_2000 : bothSeg evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 277) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3129601205272239682459631881870185665082157042109136920064657076408932929622⟩ ⟨false,
  192408621410931845236722857211523972006696655222801592334957289278444180300⟩ ⟨false,
  3115540361115388082194479075673364697975004533880616951281553285654197961934⟩ ⟨false,
  210230922675159210072383702678599829768342165801485584915339189215432200546⟩ = true := by
  decide +kernel

theorem b_277_2400 : bothLoop evalE (oGrid.idx 277) (oGrid.dm 277) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 277) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3115540361115388082194479075673364697975004533880616951281553285654197961934⟩ ⟨false,
  210230922675159210072383702678599829768342165801485584915339189215432200546⟩ = true := by
  decide +kernel

theorem o_row_277 : oGrid.row evalE 277 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_277_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_277_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_277_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_277_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_277_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_277_2000).1
    (bothLoop_sound b_277_2400).1))))))

theorem n_row_277 : nGrid.row evalE 277 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_277_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_277_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_277_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_277_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_277_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_277_2000).2 (bothLoop_sound b_277_2400).2))))))

theorem b_278_0 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 278) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1794532880215828185746399423792305513331547493579145907908829464931016785052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_278_400 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 278) oGrid.kl oGrid.kr 400 400 ⟨false,
  1794532880215828185746399423792305513331547493579145907908829464931016785052⟩ ⟨false, 0⟩ ⟨false,
  2894317257725739727634058607304570294620968680232770372507723914649015585672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_278_800 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 278) oGrid.kl oGrid.kr 400 800 ⟨false,
  2894317257725739727634058607304570294620968680232770372507723914649015585672⟩ ⟨false, 0⟩ ⟨false,
  3273011707036439259440899891130128546230536376696258101935418359001354849318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_278_1200 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 278) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3273011707036439259440899891130128546230536376696258101935418359001354849318⟩ ⟨false, 0⟩ ⟨false,
  3273041882139642537685201906480469986687488315391057837200225789634072377818⟩ ⟨false,
  33677681436628365369373887351851909386655549031699200661237546697784596896⟩ = true := by
  decide +kernel

theorem b_278_1600 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 278) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3273041882139642537685201906480469986687488315391057837200225789634072377818⟩ ⟨false,
  33677681436628365369373887351851909386655549031699200661237546697784596896⟩ ⟨false,
  3114643694409771484963004213619704231157042047258853460049836648296804672908⟩ ⟨false,
  192389719698374249088099162490121574061495218901391867487001022933923205148⟩ = true := by
  decide +kernel

theorem b_278_2000 : bothSeg evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 278) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3114643694409771484963004213619704231157042047258853460049836648296804672908⟩ ⟨false,
  192389719698374249088099162490121574061495218901391867487001022933923205148⟩ ⟨false,
  3100819006521982481547818499060005887613978832120070721836538968631243303252⟩ ⟨false,
  210048316147879928976776469177252260911991108812171216019488326957448451098⟩ = true := by
  decide +kernel

theorem b_278_2400 : bothLoop evalE (oGrid.idx 278) (oGrid.dm 278) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 278) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3100819006521982481547818499060005887613978832120070721836538968631243303252⟩ ⟨false,
  210048316147879928976776469177252260911991108812171216019488326957448451098⟩ = true := by
  decide +kernel

theorem o_row_278 : oGrid.row evalE 278 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_278_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_278_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_278_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_278_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_278_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_278_2000).1
    (bothLoop_sound b_278_2400).1))))))

theorem n_row_278 : nGrid.row evalE 278 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_278_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_278_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_278_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_278_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_278_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_278_2000).2 (bothLoop_sound b_278_2400).2))))))

theorem b_279_0 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 279) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1786861259763035681595560706295632931151143248819059968203533241279554944908⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_279_400 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 279) oGrid.kl oGrid.kr 400 400 ⟨false,
  1786861259763035681595560706295632931151143248819059968203533241279554944908⟩ ⟨false, 0⟩ ⟨false,
  2881790292384280451891288271523910248258505144224245371192575725000671026116⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_279_800 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 279) oGrid.kl oGrid.kr 400 800 ⟨false,
  2881790292384280451891288271523910248258505144224245371192575725000671026116⟩ ⟨false, 0⟩ ⟨false,
  3258473929209683237140357734318306905544998764063756959605140032326822317640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_279_1200 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 279) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3258473929209683237140357734318306905544998764063756959605140032326822317640⟩ ⟨false, 0⟩ ⟨false,
  3258192706059898994699580097569803942407509644341830826900052800238877296170⟩ ⟨false,
  33616679041142247306747787334012853639744834586982931632867754319122922716⟩ = true := by
  decide +kernel

theorem b_279_1600 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 279) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3258192706059898994699580097569803942407509644341830826900052800238877296170⟩ ⟨false,
  33616679041142247306747787334012853639744834586982931632867754319122922716⟩ ⟨false,
  3099734325327562160856574441531429383714195460654903736167024747265067038934⟩ ⟨false,
  192370232946851618231185025664758438498106539028188879324041830484855933368⟩ = true := by
  decide +kernel

theorem b_279_2000 : bothSeg evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 279) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3099734325327562160856574441531429383714195460654903736167024747265067038934⟩ ⟨false,
  192370232946851618231185025664758438498106539028188879324041830484855933368⟩ ⟨false,
  3086144966445312274922918372913021444377447723934317621743976288502075617476⟩ ⟨false,
  209866280398591615257079310912213026012227538122772962781182985331597566192⟩ = true := by
  decide +kernel

theorem b_279_2400 : bothLoop evalE (oGrid.idx 279) (oGrid.dm 279) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 279) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3086144966445312274922918372913021444377447723934317621743976288502075617476⟩ ⟨false,
  209866280398591615257079310912213026012227538122772962781182985331597566192⟩ = true := by
  decide +kernel

theorem o_row_279 : oGrid.row evalE 279 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_279_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_279_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_279_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_279_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_279_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_279_2000).1
    (bothLoop_sound b_279_2400).1))))))

theorem n_row_279 : nGrid.row evalE 279 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_279_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_279_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_279_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_279_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_279_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_279_2000).2 (bothLoop_sound b_279_2400).2))))))

theorem b_280_0 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 280) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1779214243782433697314445588876970591326586810685380836982218939404865714974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_280_400 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 280) oGrid.kl oGrid.kr 400 400 ⟨false,
  1779214243782433697314445588876970591326586810685380836982218939404865714974⟩ ⟨false, 0⟩ ⟨false,
  2869302485667336644135230599176296331678161951276874577205322206831290546416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_280_800 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 280) oGrid.kl oGrid.kr 400 800 ⟨false,
  2869302485667336644135230599176296331678161951276874577205322206831290546416⟩ ⟨false, 0⟩ ⟨false,
  3243981146809631760266821248475806706916012306991346461453943103846218894968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_280_1200 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 280) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3243981146809631760266821248475806706916012306991346461453943103846218894968⟩ ⟨false, 0⟩ ⟨false,
  3243391862439120245643448638252625840969239247127612898531673362703110056752⟩ ⟨false,
  33555756018209410829590225002831930037040628078459503346168340688340687360⟩ = true := by
  decide +kernel

theorem b_280_1600 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 280) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3243391862439120245643448638252625840969239247127612898531673362703110056752⟩ ⟨false,
  33555756018209410829590225002831930037040628078459503346168340688340687360⟩ ⟨false,
  3084873031438693134299189643824344145942754042084125465784926429151888217420⟩ ⟨false,
  192350092885444859498660010814991930977336649142634000803857991195741258284⟩ = true := by
  decide +kernel

theorem b_280_2000 : bothSeg evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 280) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3084873031438693134299189643824344145942754042084125465784926429151888217420⟩ ⟨false,
  192350092885444859498660010814991930977336649142634000803857991195741258284⟩ ⟨false,
  3071518123210597119378720005151191700035752162824494379815815384741266163280⟩ ⟨false,
  209684265720238867112345845912407191507248017868676920955363967893115091956⟩ = true := by
  decide +kernel

theorem b_280_2400 : bothLoop evalE (oGrid.idx 280) (oGrid.dm 280) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 280) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3071518123210597119378720005151191700035752162824494379815815384741266163280⟩ ⟨false,
  209684265720238867112345845912407191507248017868676920955363967893115091956⟩ = true := by
  decide +kernel

theorem o_row_280 : oGrid.row evalE 280 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_280_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_280_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_280_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_280_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_280_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_280_2000).1
    (bothLoop_sound b_280_2400).1))))))

theorem n_row_280 : nGrid.row evalE 280 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_280_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_280_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_280_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_280_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_280_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_280_2000).2 (bothLoop_sound b_280_2400).2))))))

theorem b_281_0 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 281) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1771591759886263114778180046842682866496727252067068676275228568580352575878⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_281_400 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 281) oGrid.kl oGrid.kr 400 400 ⟨false,
  1771591759886263114778180046842682866496727252067068676275228568580352575878⟩ ⟨false, 0⟩ ⟨false,
  2856853742986081716974449399623652185238262803028817823307263087328964492512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_281_800 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 281) oGrid.kl oGrid.kr 400 800 ⟨false,
  2856853742986081716974449399623652185238262803028817823307263087328964492512⟩ ⟨false, 0⟩ ⟨false,
  3229533269385266329478204973232406827740291550369844379462059842316302770398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_281_1200 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 281) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3229533269385266329478204973232406827740291550369844379462059842316302770398⟩ ⟨false, 0⟩ ⟨false,
  3228639017419933082665067743381598453602987559455959267099673329532807359660⟩ ⟨false,
  33494934980039454336377216610937843859242579371023737803177816824032163692⟩ = true := by
  decide +kernel

theorem b_281_1600 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 281) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3228639017419933082665067743381598453602987559455959267099673329532807359660⟩ ⟨false,
  33494934980039454336377216610937843859242579371023737803177816824032163692⟩ ⟨false,
  3070059768895376009480446289516216534827480414988305499155455314556024498912⟩ ⟨false,
  192329296038126404868391708876089224952534253987511604866064090770166279034⟩ = true := by
  decide +kernel

theorem b_281_2000 : bothSeg evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 281) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3070059768895376009480446289516216534827480414988305499155455314556024498912⟩ ⟨false,
  192329296038126404868391708876089224952534253987511604866064090770166279034⟩ ⟨false,
  3056938382643488855596110656209428888648392197535783889232038338444692489206⟩ ⟨false,
  209502281316337605475826063388655607462229630890333946660895754619551585582⟩ = true := by
  decide +kernel

theorem b_281_2400 : bothLoop evalE (oGrid.idx 281) (oGrid.dm 281) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 281) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3056938382643488855596110656209428888648392197535783889232038338444692489206⟩ ⟨false,
  209502281316337605475826063388655607462229630890333946660895754619551585582⟩ = true := by
  decide +kernel

theorem o_row_281 : oGrid.row evalE 281 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_281_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_281_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_281_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_281_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_281_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_281_2000).1
    (bothLoop_sound b_281_2400).1))))))

theorem n_row_281 : nGrid.row evalE 281 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_281_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_281_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_281_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_281_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_281_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_281_2000).2 (bothLoop_sound b_281_2400).2))))))

theorem b_282_0 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 282) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1763993748653372166470632596623010802494135974594725622315865570120276639156⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_282_400 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 282) oGrid.kl oGrid.kr 400 400 ⟨false,
  1763993748653372166470632596623010802494135974594725622315865570120276639156⟩ ⟨false, 0⟩ ⟨false,
  2844443955231602244713671173063310850887685206123759367117548167747860322588⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_282_800 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 282) oGrid.kl oGrid.kr 400 800 ⟨false,
  2844443955231602244713671173063310850887685206123759367117548167747860322588⟩ ⟨false, 0⟩ ⟨false,
  3215130217701869638215122929114647633514900238226591825980434125210770734448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_282_1200 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 282) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3215130217701869638215122929114647633514900238226591825980434125210770734448⟩ ⟨false, 0⟩ ⟨false,
  3213933706330011306729290235213367722140220499693043489885783691809374007220⟩ ⟨false,
  33434309497206777127982910078538591440470027114485194478937155712921088334⟩ = true := by
  decide +kernel

theorem b_282_1600 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 282) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3213933706330011306729290235213367722140220499693043489885783691809374007220⟩ ⟨false,
  33434309497206777127982910078538591440470027114485194478937155712921088334⟩ ⟨false,
  3055294182588141326613231123372891603041996816894232617805458384520368361902⟩ ⟨false,
  192308012253397009861701422655118908065614272369286148906707489639977816684⟩ = true := by
  decide +kernel

theorem b_282_2000 : bothSeg evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 282) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3055294182588141326613231123372891603041996816894232617805458384520368361902⟩ ⟨false,
  192308012253397009861701422655118908065614272369286148906707489639977816684⟩ ⟨false,
  3042405334903001423403915056103898609684146885315217035845980933088568761280⟩ ⟨false,
  209321497945446051064400657817896046859728496297354637069460166095001939554⟩ = true := by
  decide +kernel

theorem b_282_2400 : bothLoop evalE (oGrid.idx 282) (oGrid.dm 282) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 282) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3042405334903001423403915056103898609684146885315217035845980933088568761280⟩ ⟨false,
  209321497945446051064400657817896046859728496297354637069460166095001939554⟩ = true := by
  decide +kernel

theorem o_row_282 : oGrid.row evalE 282 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_282_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_282_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_282_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_282_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_282_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_282_2000).1
    (bothLoop_sound b_282_2400).1))))))

theorem n_row_282 : nGrid.row evalE 282 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_282_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_282_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_282_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_282_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_282_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_282_2000).2 (bothLoop_sound b_282_2400).2))))))

theorem b_283_0 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 283) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1756420152450437431445715448103686735197237066175830948320168330029299159976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_283_400 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 283) oGrid.kl oGrid.kr 400 400 ⟨false,
  1756420152450437431445715448103686735197237066175830948320168330029299159976⟩ ⟨false, 0⟩ ⟨false,
  2832073059245904089370414602382716671549882320766990662867763732005830047946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_283_800 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 283) oGrid.kl oGrid.kr 400 800 ⟨false,
  2832073059245904089370414602382716671549882320766990662867763732005830047946⟩ ⟨false, 0⟩ ⟨false,
  3200771865717902714520562682310749094134952933532759780157525375332101390272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_283_1200 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 283) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3200771865717902714520562682310749094134952933532759780157525375332101390272⟩ ⟨false, 0⟩ ⟨false,
  3199276116378214137939844602091122203124219304162296072011985735359155575772⟩ ⟨false,
  33373429716605179250919697690310824634057135860657415956406019852447949464⟩ = true := by
  decide +kernel

theorem b_283_1600 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 283) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3199276116378214137939844602091122203124219304162296072011985735359155575772⟩ ⟨false,
  33373429716605179250919697690310824634057135860657415956406019852447949464⟩ ⟨false,
  3040576726729986355389932837946436414188422301924049903213785303144308943278⟩ ⟨false,
  192285710093427870191485981582847988036143753958853739861199250337284981002⟩ = true := by
  decide +kernel

theorem b_283_2000 : bothSeg evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 283) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3040576726729986355389932837946436414188422301924049903213785303144308943278⟩ ⟨false,
  192285710093427870191485981582847988036143753958853739861199250337284981002⟩ ⟨false,
  3027919426382664111441815856698463585431220777286358782176641967254799114920⟩ ⟨false,
  209140234049728416005418950960971359846439840345556759218341581556640908154⟩ = true := by
  decide +kernel

theorem b_283_2400 : bothLoop evalE (oGrid.idx 283) (oGrid.dm 283) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 283) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3027919426382664111441815856698463585431220777286358782176641967254799114920⟩ ⟨false,
  209140234049728416005418950960971359846439840345556759218341581556640908154⟩ = true := by
  decide +kernel

theorem o_row_283 : oGrid.row evalE 283 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_283_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_283_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_283_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_283_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_283_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_283_2000).1
    (bothLoop_sound b_283_2400).1))))))

theorem n_row_283 : nGrid.row evalE 283 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_283_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_283_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_283_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_283_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_283_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_283_2000).2 (bothLoop_sound b_283_2400).2))))))

theorem b_284_0 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 284) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1748870894298199768062128476655760876468960137966077443951670573424168700650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_284_400 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 284) oGrid.kl oGrid.kr 400 400 ⟨false,
  1748870894298199768062128476655760876468960137966077443951670573424168700650⟩ ⟨false, 0⟩ ⟨false,
  2819740943237381553141703997694777285178705243948493137548302053219501095588⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_284_800 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 284) oGrid.kl oGrid.kr 400 800 ⟨false,
  2819740943237381553141703997694777285178705243948493137548302053219501095588⟩ ⟨false, 0⟩ ⟨false,
  3186458130448740015081430637115335424897752665374866854699287540610268273868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_284_1200 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 284) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3186458130448740015081430637115335424897752665374866854699287540610268273868⟩ ⟨false, 0⟩ ⟨false,
  3184665966000731021262090031212930655601123676911154422247214259205879864540⟩ ⟨false,
  33312279302455608754529519490387188048066253554898994443698919321502366136⟩ = true := by
  decide +kernel

theorem b_284_1600 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 284) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3184665966000731021262090031212930655601123676911154422247214259205879864540⟩ ⟨false,
  33312279302455608754529519490387188048066253554898994443698919321502366136⟩ ⟨false,
  3025907344038488674901738985342183571047787935381124336167048289100103345746⟩ ⟨false,
  192262415169416190752206936496148131724964627437599175657039757727530584356⟩ = true := by
  decide +kernel

theorem b_284_2000 : bothSeg evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 284) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3025907344038488674901738985342183571047787935381124336167048289100103345746⟩ ⟨false,
  192262415169416190752206936496148131724964627437599175657039757727530584356⟩ ⟨false,
  3013480552840266123795290522055550321462657727464343643012794459192745302582⟩ ⟨false,
  208958807669124488515497545282189562676486217329336827182271803311988562716⟩ = true := by
  decide +kernel

theorem b_284_2400 : bothLoop evalE (oGrid.idx 284) (oGrid.dm 284) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 284) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3013480552840266123795290522055550321462657727464343643012794459192745302582⟩ ⟨false,
  208958807669124488515497545282189562676486217329336827182271803311988562716⟩ = true := by
  decide +kernel

theorem o_row_284 : oGrid.row evalE 284 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_284_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_284_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_284_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_284_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_284_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_284_2000).1
    (bothLoop_sound b_284_2400).1))))))

theorem n_row_284 : nGrid.row evalE 284 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_284_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_284_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_284_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_284_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_284_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_284_2000).2 (bothLoop_sound b_284_2400).2))))))

theorem b_285_0 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 285) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1741345910645921433242635475914265345497061055938629323531266578325236559916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_285_400 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 285) oGrid.kl oGrid.kr 400 400 ⟨false,
  1741345910645921433242635475914265345497061055938629323531266578325236559916⟩ ⟨false, 0⟩ ⟨false,
  2807447520037906514253537456972350836253465733530154409328562941329723351546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_285_800 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 285) oGrid.kl oGrid.kr 400 800 ⟨false,
  2807447520037906514253537456972350836253465733530154409328562941329723351546⟩ ⟨false, 0⟩ ⟨false,
  3172188915403815294050215375116808012114740104342493986049631163069215416254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_285_1200 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 285) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3172188915403815294050215375116808012114740104342493986049631163069215416254⟩ ⟨false, 0⟩ ⟨false,
  3170102595976627317024126006549946309327849488052907272082751321273628815156⟩ ⟨false,
  33251455786924813709466390797992821203554892435923449531635652137626763394⟩ = true := by
  decide +kernel

theorem b_285_1600 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 285) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3170102595976627317024126006549946309327849488052907272082751321273628815156⟩ ⟨false,
  33251455786924813709466390797992821203554892435923449531635652137626763394⟩ ⟨false,
  3011285529499345310599516062935192799143278455896712095294509661078070988426⟩ ⟨false,
  192238825870596869280630889266452231923720431753284813540998200920701399846⟩ = true := by
  decide +kernel

theorem b_285_2000 : bothSeg evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 285) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3011285529499345310599516062935192799143278455896712095294509661078070988426⟩ ⟨false,
  192238825870596869280630889266452231923720431753284813540998200920701399846⟩ ⟨false,
  2999088143920008454817868779486101617418611660714411351113519128453865359046⟩ ⟨false,
  208778137683015386604701733264249541828769307675453925097151654038806165596⟩ = true := by
  decide +kernel

theorem b_285_2400 : bothLoop evalE (oGrid.idx 285) (oGrid.dm 285) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 285) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2999088143920008454817868779486101617418611660714411351113519128453865359046⟩ ⟨false,
  208778137683015386604701733264249541828769307675453925097151654038806165596⟩ = true := by
  decide +kernel

theorem o_row_285 : oGrid.row evalE 285 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_285_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_285_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_285_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_285_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_285_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_285_2000).1
    (bothLoop_sound b_285_2400).1))))))

theorem n_row_285 : nGrid.row evalE 285 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_285_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_285_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_285_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_285_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_285_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_285_2000).2 (bothLoop_sound b_285_2400).2))))))

theorem b_286_0 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 286) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1733845136637757145657347921948782637564772951659807304033406920097097597096⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_286_400 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 286) oGrid.kl oGrid.kr 400 400 ⟨false,
  1733845136637757145657347921948782637564772951659807304033406920097097597096⟩ ⟨false, 0⟩ ⟨false,
  2795192684109912976412970279375244382645376878875451448924269027245676246258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_286_800 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 286) oGrid.kl oGrid.kr 400 800 ⟨false,
  2795192684109912976412970279375244382645376878875451448924269027245676246258⟩ ⟨false, 0⟩ ⟨false,
  3157964107645372490459724436850208939700518094281888000264708341866267610460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_286_1200 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 286) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3157964107645372490459724436850208939700518094281888000264708341866267610460⟩ ⟨false, 0⟩ ⟨false,
  3155585695976700113644996064351402092148099045010773317767995422043564923656⟩ ⟨false,
  33190708461726132337931275559179496305202654448060825672917066665638827082⟩ = true := by
  decide +kernel

theorem b_286_1600 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 286) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3155585695976700113644996064351402092148099045010773317767995422043564923656⟩ ⟨false,
  33190708461726132337931275559179496305202654448060825672917066665638827082⟩ ⟨false,
  2996711209690830157658222659155002740072963814379579186302829353606379976308⟩ ⟨false,
  192214605707618755988697539234394220179855337814141099728572213940410136946⟩ = true := by
  decide +kernel

theorem b_286_2000 : bothSeg evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 286) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2996711209690830157658222659155002740072963814379579186302829353606379976308⟩ ⟨false,
  192214605707618755988697539234394220179855337814141099728572213940410136946⟩ ⟨false,
  2984742115936089590297658017589465743043852197287207989096283875940490858468⟩ ⟨false,
  208597905057163829264991804500647954910733653739766487277447814640420366872⟩ = true := by
  decide +kernel

theorem b_286_2400 : bothLoop evalE (oGrid.idx 286) (oGrid.dm 286) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 286) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2984742115936089590297658017589465743043852197287207989096283875940490858468⟩ ⟨false,
  208597905057163829264991804500647954910733653739766487277447814640420366872⟩ = true := by
  decide +kernel

theorem o_row_286 : oGrid.row evalE 286 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_286_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_286_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_286_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_286_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_286_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_286_2000).1
    (bothLoop_sound b_286_2400).1))))))

theorem n_row_286 : nGrid.row evalE 286 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_286_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_286_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_286_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_286_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_286_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_286_2000).2 (bothLoop_sound b_286_2400).2))))))

theorem b_287_0 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 287) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1726368534369770996283279072801587145090759046780267352942620620490167570238⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_287_400 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 287) oGrid.kl oGrid.kr 400 400 ⟨false,
  1726368534369770996283279072801587145090759046780267352942620620490167570238⟩ ⟨false, 0⟩ ⟨false,
  2782976370077475254971652113748787907677418082472783783362874725501428734774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_287_800 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 287) oGrid.kl oGrid.kr 400 800 ⟨false,
  2782976370077475254971652113748787907677418082472783783362874725501428734774⟩ ⟨false, 0⟩ ⟨false,
  3143783602212425379004209691444377453480046590606331002608916855970886355764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_287_1200 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 287) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3143783602212425379004209691444377453480046590606331002608916855970886355764⟩ ⟨false, 0⟩ ⟨false,
  3141114925664918622775030085273847531694922825858562566220437277862081716814⟩ ⟨false,
  33130056004049202629158828376527646098001020782393334765186729048554348960⟩ = true := by
  decide +kernel

theorem b_287_1600 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 287) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3141114925664918622775030085273847531694922825858562566220437277862081716814⟩ ⟨false,
  33130056004049202629158828376527646098001020782393334765186729048554348960⟩ ⟨false,
  2982184234593405757251019674503981544105611170855209735310664266031858203494⟩ ⟨false,
  192189761257165210436799567672077676124814765300047466255868190144907238490⟩ = true := by
  decide +kernel

theorem b_287_2000 : bothSeg evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 287) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2982184234593405757251019674503981544105611170855209735310664266031858203494⟩ ⟨false,
  192189761257165210436799567672077676124814765300047466255868190144907238490⟩ ⟨false,
  2970442242567486195697234038348462272287096896369338602010192483735702348554⟩ ⟨false,
  208417919284723993346149736521875137411240142229635300843115692944571151874⟩ = true := by
  decide +kernel

theorem b_287_2400 : bothLoop evalE (oGrid.idx 287) (oGrid.dm 287) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 287) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2970442242567486195697234038348462272287096896369338602010192483735702348554⟩ ⟨false,
  208417919284723993346149736521875137411240142229635300843115692944571151874⟩ = true := by
  decide +kernel

theorem o_row_287 : oGrid.row evalE 287 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_287_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_287_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_287_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_287_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_287_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_287_2000).1
    (bothLoop_sound b_287_2400).1))))))

theorem n_row_287 : nGrid.row evalE 287 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_287_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_287_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_287_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_287_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_287_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_287_2000).2 (bothLoop_sound b_287_2400).2))))))

end SandierSerfaty.CertData.Box
