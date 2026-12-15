/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1572–1583

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1572_0 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75002298391434130984614180354452774320314726911269611017165726624030500608⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_400 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 400 ⟨false,
  75002298391434130984614180354452774320314726911269611017165726624030500608⟩ ⟨false, 0⟩ ⟨false,
  135591197565921737782897535268322816223031736303416512021890453145830010662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_800 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 800 ⟨false,
  135591197565921737782897535268322816223031736303416512021890453145830010662⟩ ⟨false, 0⟩ ⟨false,
  221376248154290303548295346919642602985641778037365260966720048933422132154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_1200 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221376248154290303548295346919642602985641778037365260966720048933422132154⟩ ⟨false, 0⟩ ⟨false,
  351887313095800797576205519532174982095130922555506661063462877869770398362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_1600 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 1600 ⟨false,
  351887313095800797576205519532174982095130922555506661063462877869770398362⟩ ⟨false, 0⟩ ⟨false,
  530565747349021769482966827715166225382169891942745829728965460435398408314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_2000 : bothSeg evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr 400 2000 ⟨false,
  530565747349021769482966827715166225382169891942745829728965460435398408314⟩ ⟨false, 0⟩ ⟨false,
  756189076367160363415455930709867571580858479216025262424806199939720031188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1572_2400 : bothLoop evalE (oGrid.idx 1572) (oGrid.dm 1572) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1572) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  756189076367160363415455930709867571580858479216025262424806199939720031188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1572 : oGrid.row evalE 1572 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1572_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1572_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1572_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1572_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1572_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1572_2000).1
    (bothLoop_sound b_1572_2400).1))))))

theorem n_row_1572 : nGrid.row evalE 1572 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1572_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1572_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1572_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1572_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1572_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1572_2000).2 (bothLoop_sound b_1572_2400).2))))))

theorem b_1573_0 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74720623024969313666412972793975542889774615690799848262380216858672198148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_400 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 400 ⟨false,
  74720623024969313666412972793975542889774615690799848262380216858672198148⟩ ⟨false, 0⟩ ⟨false,
  135285968499126332166408726143662152634924690270113377556048342182967953370⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_800 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 800 ⟨false,
  135285968499126332166408726143662152634924690270113377556048342182967953370⟩ ⟨false, 0⟩ ⟨false,
  221415572890342142386689216865567031112791916199631241917063792755825992644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_1200 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221415572890342142386689216865567031112791916199631241917063792755825992644⟩ ⟨false, 0⟩ ⟨false,
  352231747719209686478034611039026851771437772808455315179733839905122162704⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_1600 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 1600 ⟨false,
  352231747719209686478034611039026851771437772808455315179733839905122162704⟩ ⟨false, 0⟩ ⟨false,
  531179150495226773888110818794838669465667330826351431357941803916637181328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_2000 : bothSeg evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr 400 2000 ⟨false,
  531179150495226773888110818794838669465667330826351431357941803916637181328⟩ ⟨false, 0⟩ ⟨false,
  757042131343591426720823582736201304403042632314210409814763657485689774164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1573_2400 : bothLoop evalE (oGrid.idx 1573) (oGrid.dm 1573) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1573) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  757042131343591426720823582736201304403042632314210409814763657485689774164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1573 : oGrid.row evalE 1573 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1573_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1573_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1573_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1573_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1573_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1573_2000).1
    (bothLoop_sound b_1573_2400).1))))))

theorem n_row_1573 : nGrid.row evalE 1573 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1573_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1573_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1573_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1573_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1573_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1573_2000).2 (bothLoop_sound b_1573_2400).2))))))

theorem b_1574_0 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74428744434537191425799889286301896222287920037694653897387333460775444870⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_400 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 400 ⟨false,
  74428744434537191425799889286301896222287920037694653897387333460775444870⟩ ⟨false, 0⟩ ⟨false,
  134979661138939438635532370292177030174318011779406206495880645400111938972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_800 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 800 ⟨false,
  134979661138939438635532370292177030174318011779406206495880645400111938972⟩ ⟨false, 0⟩ ⟨false,
  221453763575843170691621492503112858003438229442683007727926314788552674162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_1200 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221453763575843170691621492503112858003438229442683007727926314788552674162⟩ ⟨false, 0⟩ ⟨false,
  352575026042123624129929116538795384136248439666225050402745230255677853478⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_1600 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 1600 ⟨false,
  352575026042123624129929116538795384136248439666225050402745230255677853478⟩ ⟨false, 0⟩ ⟨false,
  531791406571389096058874061512668515289624871549469795649745914774511419000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_2000 : bothSeg evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr 400 2000 ⟨false,
  531791406571389096058874061512668515289624871549469795649745914774511419000⟩ ⟨false, 0⟩ ⟨false,
  757894066583671114514464937662898126699420194620263632866044130669001243412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1574_2400 : bothLoop evalE (oGrid.idx 1574) (oGrid.dm 1574) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1574) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  757894066583671114514464937662898126699420194620263632866044130669001243412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1574 : oGrid.row evalE 1574 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1574_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1574_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1574_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1574_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1574_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1574_2000).1
    (bothLoop_sound b_1574_2400).1))))))

theorem n_row_1574 : nGrid.row evalE 1574 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1574_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1574_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1574_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1574_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1574_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1574_2000).2 (bothLoop_sound b_1574_2400).2))))))

theorem b_1575_0 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74127165426200854568531010403187323614227847120834661872801872844506334572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_400 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 400 ⟨false,
  74127165426200854568531010403187323614227847120834661872801872844506334572⟩ ⟨false, 0⟩ ⟨false,
  134672838322857418657879101820767750857705514724565426439871423430739109422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_800 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 800 ⟨false,
  134672838322857418657879101820767750857705514724565426439871423430739109422⟩ ⟨false, 0⟩ ⟨false,
  221491376047629423314243590530034154654725658422621138002230912175374014758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_1200 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221491376047629423314243590530034154654725658422621138002230912175374014758⟩ ⟨false, 0⟩ ⟨false,
  352917703877135805379083255845424331355618326726038861204185102313259509978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_1600 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 1600 ⟨false,
  352917703877135805379083255845424331355618326726038861204185102313259509978⟩ ⟨false, 0⟩ ⟨false,
  532403071339673182707554104344013428646381317151047303780525569190355210680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_2000 : bothSeg evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr 400 2000 ⟨false,
  532403071339673182707554104344013428646381317151047303780525569190355210680⟩ ⟨false, 0⟩ ⟨false,
  758745437794995152515074290539807104353014929682538045218434764520393481214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1575_2400 : bothLoop evalE (oGrid.idx 1575) (oGrid.dm 1575) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1575) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  758745437794995152515074290539807104353014929682538045218434764520393481214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1575 : oGrid.row evalE 1575 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1575_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1575_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1575_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1575_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1575_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1575_2000).1
    (bothLoop_sound b_1575_2400).1))))))

theorem n_row_1575 : nGrid.row evalE 1575 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1575_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1575_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1575_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1575_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1575_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1575_2000).2 (bothLoop_sound b_1575_2400).2))))))

theorem b_1576_0 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73816390164822964509642327010191657755356821497989477977881151539503429672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_400 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 400 ⟨false,
  73816390164822964509642327010191657755356821497989477977881151539503429672⟩ ⟨false, 0⟩ ⟨false,
  134366050429777979274968616694050228000853074679241068523347555729473050124⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_800 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 800 ⟨false,
  134366050429777979274968616694050228000853074679241068523347555729473050124⟩ ⟨false, 0⟩ ⟨false,
  221528958365497462044797244971520463286470862437955181862296889621432005386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_1200 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221528958365497462044797244971520463286470862437955181862296889621432005386⟩ ⟨false, 0⟩ ⟨false,
  353260329259886376723231889848271871009546961281607119722058707527517668038⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_1600 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 1600 ⟨false,
  353260329259886376723231889848271871009546961281607119722058707527517668038⟩ ⟨false, 0⟩ ⟨false,
  533014692785386220499059524331731205692615705647037861875021767308987571154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_2000 : bothSeg evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr 400 2000 ⟨false,
  533014692785386220499059524331731205692615705647037861875021767308987571154⟩ ⟨false, 0⟩ ⟨false,
  759596792908375438046522557499026910455070321621097507756236872331342612558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1576_2400 : bothLoop evalE (oGrid.idx 1576) (oGrid.dm 1576) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1576) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  759596792908375438046522557499026910455070321621097507756236872331342612558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1576 : oGrid.row evalE 1576 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1576_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1576_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1576_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1576_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1576_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1576_2000).1
    (bothLoop_sound b_1576_2400).1))))))

theorem n_row_1576 : nGrid.row evalE 1576 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1576_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1576_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1576_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1576_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1576_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1576_2000).2 (bothLoop_sound b_1576_2400).2))))))

theorem b_1577_0 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73496953704726510496854112791234465052371422128701307415253931344684976450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_400 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 400 ⟨false,
  73496953704726510496854112791234465052371422128701307415253931344684976450⟩ ⟨false, 0⟩ ⟨false,
  134059869260027228721229599524525480068484435048235622140892416347233796378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_800 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 800 ⟨false,
  134059869260027228721229599524525480068484435048235622140892416347233796378⟩ ⟨false, 0⟩ ⟨false,
  221567082090827163237865603435330041033968275165228856491841573833747257994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_1200 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221567082090827163237865603435330041033968275165228856491841573833747257994⟩ ⟨false, 0⟩ ⟨false,
  353603473727685020358880720127841156032554172947204725911701884794869880418⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_1600 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 1600 ⟨false,
  353603473727685020358880720127841156032554172947204725911701884794869880418⟩ ⟨false, 0⟩ ⟨false,
  533626842395600564545509450993838000065421258348394212375043704485699220472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_2000 : bothSeg evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr 400 2000 ⟨false,
  533626842395600564545509450993838000065421258348394212375043704485699220472⟩ ⟨false, 0⟩ ⟨false,
  760448703356462390723051748664497632018545613748453415732835518517830603158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1577_2400 : bothLoop evalE (oGrid.idx 1577) (oGrid.dm 1577) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1577) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  760448703356462390723051748664497632018545613748453415732835518517830603158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1577 : oGrid.row evalE 1577 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1577_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1577_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1577_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1577_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1577_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1577_2000).1
    (bothLoop_sound b_1577_2400).1))))))

theorem n_row_1577 : nGrid.row evalE 1577 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1577_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1577_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1577_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1577_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1577_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1577_2000).2 (bothLoop_sound b_1577_2400).2))))))

theorem b_1578_0 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73169396241414747193929367993766778757462497116647650112153599747544224706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_400 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 400 ⟨false,
  73169396241414747193929367993766778757462497116647650112153599747544224706⟩ ⟨false, 0⟩ ⟨false,
  133754858106127596410271114722312069204317862974641452324863365316253407446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_800 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 800 ⟨false,
  133754858106127596410271114722312069204317862974641452324863365316253407446⟩ ⟨false, 0⟩ ⟨false,
  221606310545810562700196370404710935721588027923539182554389139842134684460⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_1200 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221606310545810562700196370404710935721588027923539182554389139842134684460⟩ ⟨false, 0⟩ ⟨false,
  353947700578739595935591649456802723913721030976846986356229440068378404374⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_1600 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 1600 ⟨false,
  353947700578739595935591649456802723913721030976846986356229440068378404374⟩ ⟨false, 0⟩ ⟨false,
  534240083418382224822833922912243006126566965038424182738578036020526408812⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_2000 : bothSeg evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr 400 2000 ⟨false,
  534240083418382224822833922912243006126566965038424182738578036020526408812⟩ ⟨false, 0⟩ ⟨false,
  761301732332973361086454447954482580430728861255654879487002126622236593702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1578_2400 : bothLoop evalE (oGrid.idx 1578) (oGrid.dm 1578) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1578) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  761301732332973361086454447954482580430728861255654879487002126622236593702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1578 : oGrid.row evalE 1578 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1578_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1578_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1578_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1578_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1578_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1578_2000).1
    (bothLoop_sound b_1578_2400).1))))))

theorem n_row_1578 : nGrid.row evalE 1578 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1578_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1578_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1578_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1578_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1578_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1578_2000).2 (bothLoop_sound b_1578_2400).2))))))

theorem b_1579_0 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72834275910724954077231547549561588403667690175759500212004819352475070690⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_400 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 400 ⟨false,
  72834275910724954077231547549561588403667690175759500212004819352475070690⟩ ⟨false, 0⟩ ⟨false,
  133451594640607317965667946974011273110044714592397672803726236722773911822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_800 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 800 ⟨false,
  133451594640607317965667946974011273110044714592397672803726236722773911822⟩ ⟨false, 0⟩ ⟨false,
  221647221432661406807206380805636639596428670214491874151799890062048161464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_1200 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221647221432661406807206380805636639596428670214491874151799890062048161464⟩ ⟨false, 0⟩ ⟨false,
  354293587491365488981516091324488984106107647958871657018252619984505240238⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_1600 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 1600 ⟨false,
  354293587491365488981516091324488984106107647958871657018252619984505240238⟩ ⟨false, 0⟩ ⟨false,
  534854993482000059474398130472492920499978963506492299419286450775956065910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_2000 : bothSeg evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr 400 2000 ⟨false,
  534854993482000059474398130472492920499978963506492299419286450775956065910⟩ ⟨false, 0⟩ ⟨false,
  762156457411901746160440770949116447677266852936826366584980794586291549508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1579_2400 : bothLoop evalE (oGrid.idx 1579) (oGrid.dm 1579) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1579) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  762156457411901746160440770949116447677266852936826366584980794586291549508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1579 : oGrid.row evalE 1579 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1579_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1579_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1579_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1579_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1579_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1579_2000).1
    (bothLoop_sound b_1579_2400).1))))))

theorem n_row_1579 : nGrid.row evalE 1579 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1579_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1579_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1579_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1579_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1579_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1579_2000).2 (bothLoop_sound b_1579_2400).2))))))

theorem b_1580_0 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72492170862756421531403606320469987772341388633613218480721512547869618380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_400 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 400 ⟨false,
  72492170862756421531403606320469987772341388633613218480721512547869618380⟩ ⟨false, 0⟩ ⟨false,
  133150653620936015066608783697009995401211885134409098879758299862998262046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_800 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 800 ⟨false,
  133150653620936015066608783697009995401211885134409098879758299862998262046⟩ ⟨false, 0⟩ ⟨false,
  221690389538550610133153420332046152931571383173435390776727401808516821822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_1200 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221690389538550610133153420332046152931571383173435390776727401808516821822⟩ ⟨false, 0⟩ ⟨false,
  354641709228920866284247119052934477806869451654385840683604961603621730344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_1600 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 1600 ⟨false,
  354641709228920866284247119052934477806869451654385840683604961603621730344⟩ ⟨false, 0⟩ ⟨false,
  535472147299860875285551256360279305023280176962664705584696567777000438374⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_2000 : bothSeg evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr 400 2000 ⟨false,
  535472147299860875285551256360279305023280176962664705584696567777000438374⟩ ⟨false, 0⟩ ⟨false,
  763013453252452012206272120703957752340425828421638784522725446721881575600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1580_2400 : bothLoop evalE (oGrid.idx 1580) (oGrid.dm 1580) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1580) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  763013453252452012206272120703957752340425828421638784522725446721881575600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1580 : oGrid.row evalE 1580 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1580_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1580_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1580_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1580_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1580_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1580_2000).1
    (bothLoop_sound b_1580_2400).1))))))

theorem n_row_1580 : nGrid.row evalE 1580 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1580_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1580_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1580_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1580_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1580_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1580_2000).2 (bothLoop_sound b_1580_2400).2))))))

theorem b_1581_0 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72143652091876828904848289847548191314555353190400233466920937165131260796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_400 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 400 ⟨false,
  72143652091876828904848289847548191314555353190400233466920937165131260796⟩ ⟨false, 0⟩ ⟨false,
  132852602991423588695957139831268969500102262852399508310219373072403935000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_800 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 800 ⟨false,
  132852602991423588695957139831268969500102262852399508310219373072403935000⟩ ⟨false, 0⟩ ⟨false,
  221736382837505026904342948203243873827252201633571333312304946511931756766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_1200 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221736382837505026904342948203243873827252201633571333312304946511931756766⟩ ⟨false, 0⟩ ⟨false,
  354992633741705245535444851639037509775475753443907920676293704562533287176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_1600 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 1600 ⟨false,
  354992633741705245535444851639037509775475753443907920676293704562533287176⟩ ⟨false, 0⟩ ⟨false,
  536092112772407842637383690975452316951349338675648755458601110038042572580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_2000 : bothSeg evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr 400 2000 ⟨false,
  536092112772407842637383690975452316951349338675648755458601110038042572580⟩ ⟨false, 0⟩ ⟨false,
  763873287700938031988123319813729494288504628805097010225566183073674231576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1581_2400 : bothLoop evalE (oGrid.idx 1581) (oGrid.dm 1581) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1581) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  763873287700938031988123319813729494288504628805097010225566183073674231576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1581 : oGrid.row evalE 1581 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1581_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1581_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1581_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1581_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1581_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1581_2000).1
    (bothLoop_sound b_1581_2400).1))))))

theorem n_row_1581 : nGrid.row evalE 1581 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1581_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1581_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1581_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1581_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1581_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1581_2000).2 (bothLoop_sound b_1581_2400).2))))))

theorem b_1582_0 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71789329157957254926962626481306797806869509953044273327416610024237873566⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_400 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 400 ⟨false,
  71789329157957254926962626481306797806869509953044273327416610024237873566⟩ ⟨false, 0⟩ ⟨false,
  132558036261323616974945971384068173764374737969516037342512812010955157050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_800 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 800 ⟨false,
  132558036261323616974945971384068173764374737969516037342512812010955157050⟩ ⟨false, 0⟩ ⟨false,
  221785794868510727458282808773005810910761891398942144933876092682640679026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_1200 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221785794868510727458282808773005810910761891398942144933876092682640679026⟩ ⟨false, 0⟩ ⟨false,
  355346954545062570421236569766758666218437811983661410426886952234570408120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_1600 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 1600 ⟨false,
  355346954545062570421236569766758666218437811983661410426886952234570408120⟩ ⟨false, 0⟩ ⟨false,
  536715483365223416121523058491173261604779251916080975850753362099401044086⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_2000 : bothSeg evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr 400 2000 ⟨false,
  536715483365223416121523058491173261604779251916080975850753362099401044086⟩ ⟨false, 0⟩ ⟨false,
  764736554168885927730180550756367132922423804302093252444271227526914736402⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1582_2400 : bothLoop evalE (oGrid.idx 1582) (oGrid.dm 1582) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1582) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  764736554168885927730180550756367132922423804302093252444271227526914736402⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1582 : oGrid.row evalE 1582 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1582_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1582_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1582_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1582_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1582_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1582_2000).1
    (bothLoop_sound b_1582_2400).1))))))

theorem n_row_1582 : nGrid.row evalE 1582 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1582_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1582_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1582_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1582_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1582_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1582_2000).2 (bothLoop_sound b_1582_2400).2))))))

theorem b_1583_0 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71429798941523671118058127190595643277043209128828690567412459630521933398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_400 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 400 ⟨false,
  71429798941523671118058127190595643277043209128828690567412459630521933398⟩ ⟨false, 0⟩ ⟨false,
  132267525560332514802806969238266883173771609753760670781891068324738281718⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_800 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 800 ⟨false,
  132267525560332514802806969238266883173771609753760670781891068324738281718⟩ ⟨false, 0⟩ ⟨false,
  221839197791012036925783084647906438075301515752425181864190188800087635486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_1200 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221839197791012036925783084647906438075301515752425181864190188800087635486⟩ ⟨false, 0⟩ ⟨false,
  355705243774880048374478785417763746138553441917025634176612130070888890056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_1600 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 1600 ⟨false,
  355705243774880048374478785417763746138553441917025634176612130070888890056⟩ ⟨false, 0⟩ ⟨false,
  537342831164528018031884784783482580002271340150381157887600878992589085338⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_2000 : bothSeg evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr 400 2000 ⟨false,
  537342831164528018031884784783482580002271340150381157887600878992589085338⟩ ⟨false, 0⟩ ⟨false,
  765603824688532676981567029490452541630751961585937452548542991860719051772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1583_2400 : bothLoop evalE (oGrid.idx 1583) (oGrid.dm 1583) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1583) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  765603824688532676981567029490452541630751961585937452548542991860719051772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1583 : oGrid.row evalE 1583 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1583_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1583_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1583_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1583_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1583_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1583_2000).1
    (bothLoop_sound b_1583_2400).1))))))

theorem n_row_1583 : nGrid.row evalE 1583 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1583_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1583_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1583_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1583_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1583_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1583_2000).2 (bothLoop_sound b_1583_2400).2))))))

end SandierSerfaty.CertData.Box
