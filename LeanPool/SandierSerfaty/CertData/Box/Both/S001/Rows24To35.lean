/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 24–35

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_24_0 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4753492480355323163801399611886700364627854016138289169533266280345209789578⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_24_400 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 400 ⟨false,
  4753492480355323163801399611886700364627854016138289169533266280345209789578⟩ ⟨false, 0⟩ ⟨false,
  7640986476917258239833709065288116055849952220176147523613242040820843292444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_24_800 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 800 ⟨false,
  7640986476917258239833709065288116055849952220176147523613242040820843292444⟩ ⟨false, 0⟩ ⟨false,
  8731252266664570579784371072529527248943338771303198255160920661244727948334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_24_1200 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8731252266664570579784371072529527248943338771303198255160920661244727948334⟩ ⟨false, 0⟩ ⟨false,
  8944011852605029093040449603666337525716036819659178613750726558787049425234⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_24_1600 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8944011852605029093040449603666337525716036819659178613750726558787049425234⟩ ⟨false, 0⟩ ⟨false,
  8780944941828745708572525708379328408965272623194962661120472024501518687848⟩ ⟨false,
  165270078428333934890910362621620144606500047391487164520946326443473992934⟩ = true := by
  decide +kernel

theorem b_24_2000 : bothSeg evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8780944941828745708572525708379328408965272623194962661120472024501518687848⟩ ⟨false,
  165270078428333934890910362621620144606500047391487164520946326443473992934⟩ ⟨false,
  8686633282969910439646529479051349767595100261440557204552683049470670276842⟩ ⟨false,
  260041446067653243878695626455386402839274582216628229925574853575319610058⟩ = true := by
  decide +kernel

theorem b_24_2400 : bothLoop evalE (oGrid.idx 24) (oGrid.dm 24) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 24) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8686633282969910439646529479051349767595100261440557204552683049470670276842⟩ ⟨false,
  260041446067653243878695626455386402839274582216628229925574853575319610058⟩ = true := by
  decide +kernel

theorem o_row_24 : oGrid.row evalE 24 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_24_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_24_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_24_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_24_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_24_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_24_2000).1
    (bothLoop_sound b_24_2400).1))))))

theorem n_row_24 : nGrid.row evalE 24 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_24_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_24_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_24_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_24_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_24_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_24_2000).2 (bothLoop_sound b_24_2400).2))))))

theorem b_25_0 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4736898008465566285284465591147411348082561416428509510247604559245919277606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_25_400 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 400 ⟨false,
  4736898008465566285284465591147411348082561416428509510247604559245919277606⟩ ⟨false, 0⟩ ⟨false,
  7614851670076946709632497666031821940008670682617594346825065129535348355092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_25_800 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 800 ⟨false,
  7614851670076946709632497666031821940008670682617594346825065129535348355092⟩ ⟨false, 0⟩ ⟨false,
  8701515427313405182058674718984779423062341143599610010524115643578150279902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_25_1200 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8701515427313405182058674718984779423062341143599610010524115643578150279902⟩ ⟨false, 0⟩ ⟨false,
  8913306150989136543380130031314353692919921308209911386913107819141327099922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_25_1600 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8913306150989136543380130031314353692919921308209911386913107819141327099922⟩ ⟨false, 0⟩ ⟨false,
  8749909173900629946768353879582455657596384803978828719221299817761447378640⟩ ⟨false,
  165547423687303126292340029095387146768906354923868739396621290442465486638⟩ = true := by
  decide +kernel

theorem b_25_2000 : bothSeg evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8749909173900629946768353879582455657596384803978828719221299817761447378640⟩ ⟨false,
  165547423687303126292340029095387146768906354923868739396621290442465486638⟩ ⟨false,
  8656132711591294694660144208440300694814098232562526852668583605598777406360⟩ ⟨false,
  259791560168960405638253913155717027442395079965153724873035060128306149010⟩ = true := by
  decide +kernel

theorem b_25_2400 : bothLoop evalE (oGrid.idx 25) (oGrid.dm 25) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 25) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8656132711591294694660144208440300694814098232562526852668583605598777406360⟩ ⟨false,
  259791560168960405638253913155717027442395079965153724873035060128306149010⟩ = true := by
  decide +kernel

theorem o_row_25 : oGrid.row evalE 25 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_25_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_25_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_25_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_25_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_25_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_25_2000).1
    (bothLoop_sound b_25_2400).1))))))

theorem n_row_25 : nGrid.row evalE 25 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_25_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_25_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_25_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_25_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_25_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_25_2000).2 (bothLoop_sound b_25_2400).2))))))

theorem b_26_0 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4720352097525200152897671147921006598774276419638982377512617002362103509828⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_26_400 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 400 ⟨false,
  4720352097525200152897671147921006598774276419638982377512617002362103509828⟩ ⟨false, 0⟩ ⟨false,
  7588787797655082040034047386821552178967083264757111097184467451197497207562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_26_800 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 800 ⟨false,
  7588787797655082040034047386821552178967083264757111097184467451197497207562⟩ ⟨false, 0⟩ ⟨false,
  8671855729935631862702334187664440985919713095377044033436267867023092585142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_26_1200 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8671855729935631862702334187664440985919713095377044033436267867023092585142⟩ ⟨false, 0⟩ ⟨false,
  8882679128561302962598611986254397693736350300540590460937547626741575792444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_26_1600 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8882679128561302962598611986254397693736350300540590460937547626741575792444⟩ ⟨false, 0⟩ ⟨false,
  8718954485842272732904549683610755030735758349675481199745890809147904863120⟩ ⟨false,
  165823935600101162884212119745628438616623515938979905807364800948220039954⟩ = true := by
  decide +kernel

theorem b_26_2000 : bothSeg evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8718954485842272732904549683610755030735758349675481199745890809147904863120⟩ ⟨false,
  165823935600101162884212119745628438616623515938979905807364800948220039954⟩ ⟨false,
  8625710940220406171530134773685607756963597394625185262764956539404195810842⟩ ⟨false,
  259542997381391980027168794372819578949435122658501946797444896121699402814⟩ = true := by
  decide +kernel

theorem b_26_2400 : bothLoop evalE (oGrid.idx 26) (oGrid.dm 26) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 26) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8625710940220406171530134773685607756963597394625185262764956539404195810842⟩ ⟨false,
  259542997381391980027168794372819578949435122658501946797444896121699402814⟩ = true := by
  decide +kernel

theorem o_row_26 : oGrid.row evalE 26 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_26_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_26_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_26_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_26_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_26_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_26_2000).1
    (bothLoop_sound b_26_2400).1))))))

theorem n_row_26 : nGrid.row evalE 26 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_26_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_26_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_26_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_26_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_26_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_26_2000).2 (bothLoop_sound b_26_2400).2))))))

theorem b_27_0 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4703854552263956112587453552817338943723924277976129058954083842246100776308⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_27_400 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 400 ⟨false,
  4703854552263956112587453552817338943723924277976129058954083842246100776308⟩ ⟨false, 0⟩ ⟨false,
  7562794751037919945048955878071734277388888567968264398098876618279704705544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_27_800 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 800 ⟨false,
  7562794751037919945048955878071734277388888567968264398098876618279704705544⟩ ⟨false, 0⟩ ⟨false,
  8642273042290492020856381105039037032834692133631375432181523221636322379552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_27_1200 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8642273042290492020856381105039037032834692133631375432181523221636322379552⟩ ⟨false, 0⟩ ⟨false,
  8852130700901478817182608517231881853330739818531068558872827919187470177044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_27_1600 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8852130700901478817182608517231881853330739818531068558872827919187470177044⟩ ⟨false, 0⟩ ⟨false,
  8688080747482422896495564139744047849734766483975552023238297050267309576696⟩ ⟨false,
  166097980310251874014062966037449775307006573400714819961680811714284060824⟩ = true := by
  decide +kernel

theorem b_27_2000 : bothSeg evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8688080747482422896495564139744047849734766483975552023238297050267309576696⟩ ⟨false,
  166097980310251874014062966037449775307006573400714819961680811714284060824⟩ ⟨false,
  8595367865896874840973520974425991217324347007282357112492812373154808217948⟩ ⟨false,
  259294165786349654044476034267493246150553781436056994762303722963599437168⟩ = true := by
  decide +kernel

theorem b_27_2400 : bothLoop evalE (oGrid.idx 27) (oGrid.dm 27) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 27) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8595367865896874840973520974425991217324347007282357112492812373154808217948⟩ ⟨false,
  259294165786349654044476034267493246150553781436056994762303722963599437168⟩ = true := by
  decide +kernel

theorem o_row_27 : oGrid.row evalE 27 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_27_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_27_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_27_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_27_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_27_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_27_2000).1
    (bothLoop_sound b_27_2400).1))))))

theorem n_row_27 : nGrid.row evalE 27 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_27_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_27_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_27_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_27_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_27_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_27_2000).2 (bothLoop_sound b_27_2400).2))))))

theorem b_28_0 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4687405206766001084338667310624164364183287971451171448943959597593043417194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_28_400 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 400 ⟨false,
  4687405206766001084338667310624164364183287971451171448943959597593043417194⟩ ⟨false, 0⟩ ⟨false,
  7536872354838548516979355096102584104304488576141253031464361646693523940988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_28_800 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 800 ⟨false,
  7536872354838548516979355096102584104304488576141253031464361646693523940988⟩ ⟨false, 0⟩ ⟨false,
  8612767203322164182392463372303496710289500683362894422904286707221670477512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_28_1200 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8612767203322164182392463372303496710289500683362894422904286707221670477512⟩ ⟨false, 0⟩ ⟨false,
  8821660662675199455447064180729728314385318729873605439917268045227259206488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_28_1600 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8821660662675199455447064180729728314385318729873605439917268045227259206488⟩ ⟨false, 0⟩ ⟨false,
  8657287845826375794092124535573987997966868509927563277517665962857380505634⟩ ⟨false,
  166369692911857645392071832327061259310151597685801818466310775540326111514⟩ = true := by
  decide +kernel

theorem b_28_2000 : bothSeg evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8657287845826375794092124535573987997966868509927563277517665962857380505634⟩ ⟨false,
  166369692911857645392071832327061259310151597685801818466310775540326111514⟩ ⟨false,
  8565103371141956731129363403784630866247163023298990356205800419602837116578⟩ ⟨false,
  259045186363467511976191382086478641139829194238328353722166905851564380892⟩ = true := by
  decide +kernel

theorem b_28_2400 : bothLoop evalE (oGrid.idx 28) (oGrid.dm 28) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 28) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8565103371141956731129363403784630866247163023298990356205800419602837116578⟩ ⟨false,
  259045186363467511976191382086478641139829194238328353722166905851564380892⟩ = true := by
  decide +kernel

theorem o_row_28 : oGrid.row evalE 28 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_28_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_28_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_28_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_28_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_28_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_28_2000).1
    (bothLoop_sound b_28_2400).1))))))

theorem n_row_28 : nGrid.row evalE 28 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_28_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_28_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_28_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_28_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_28_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_28_2000).2 (bothLoop_sound b_28_2400).2))))))

theorem b_29_0 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4671004040989165471646992690610644402418482862663511507743032206712241021960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_29_400 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 400 ⟨false,
  4671004040989165471646992690610644402418482862663511507743032206712241021960⟩ ⟨false, 0⟩ ⟨false,
  7511020527728384700554855689371827292339013005850038955653546704087006656548⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_29_800 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 800 ⟨false,
  7511020527728384700554855689371827292339013005850038955653546704087006656548⟩ ⟨false, 0⟩ ⟨false,
  8583338153339446566254271958204345147120123044821751548553761960518688878916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_29_1200 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8583338153339446566254271958204345147120123044821751548553761960518688878916⟩ ⟨false, 0⟩ ⟨false,
  8791268995662948383117607517020105073841970832453159393271410149639278962182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_29_1600 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8791268995662948383117607517020105073841970832453159393271410149639278962182⟩ ⟨false, 0⟩ ⟨false,
  8626575770136288188170185939219989514234589064631903010262843966777994674240⟩ ⟨false,
  166640257790635214609806823772409252601536814750102316480188010913066448392⟩ = true := by
  decide +kernel

theorem b_29_2000 : bothSeg evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8626575770136288188170185939219989514234589064631903010262843966777994674240⟩ ⟨false,
  166640257790635214609806823772409252601536814750102316480188010913066448392⟩ ⟨false,
  8534917396174443275088811299202213896537452480713429237535637340993277449404⟩ ⟨false,
  258797255257670494656436918277033159699965447456111717920213402268909192478⟩ = true := by
  decide +kernel

theorem b_29_2400 : bothLoop evalE (oGrid.idx 29) (oGrid.dm 29) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 29) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8534917396174443275088811299202213896537452480713429237535637340993277449404⟩ ⟨false,
  258797255257670494656436918277033159699965447456111717920213402268909192478⟩ = true := by
  decide +kernel

theorem o_row_29 : oGrid.row evalE 29 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_29_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_29_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_29_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_29_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_29_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_29_2000).1
    (bothLoop_sound b_29_2400).1))))))

theorem n_row_29 : nGrid.row evalE 29 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_29_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_29_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_29_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_29_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_29_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_29_2000).2 (bothLoop_sound b_29_2400).2))))))

theorem b_30_0 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4654650895713907971744887336240355558756931037058016147665814816209106407816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_30_400 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 400 ⟨false,
  4654650895713907971744887336240355558756931037058016147665814816209106407816⟩ ⟨false, 0⟩ ⟨false,
  7485239028538318259599846597883760633405777680066921991946148275315210255074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_30_800 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 800 ⟨false,
  7485239028538318259599846597883760633405777680066921991946148275315210255074⟩ ⟨false, 0⟩ ⟨false,
  8553985630010107946875627027150591452889644519106831704921205067439197449250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_30_1200 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8553985630010107946875627027150591452889644519106831704921205067439197449250⟩ ⟨false, 0⟩ ⟨false,
  8760955428061159449135682770162955070389888523230492488346726991016472220144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_30_1600 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8760955428061159449135682770162955070389888523230492488346726991016472220144⟩ ⟨false, 0⟩ ⟨false,
  8595944303035817264885886652674643448458798283404491319511490820079585365762⟩ ⟨false,
  166909288669365578802488392309644096332706769715380000393974963624342928484⟩ = true := by
  decide +kernel

theorem b_30_2000 : bothSeg evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8595944303035817264885886652674643448458798283404491319511490820079585365762⟩ ⟨false,
  166909288669365578802488392309644096332706769715380000393974963624342928484⟩ ⟨false,
  8504809733131505855373481026227060028472788086443555563463535062572533530360⟩ ⟨false,
  258550009480852933413872897751974968192670438010676260484148286313846308242⟩ = true := by
  decide +kernel

theorem b_30_2400 : bothLoop evalE (oGrid.idx 30) (oGrid.dm 30) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 30) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8504809733131505855373481026227060028472788086443555563463535062572533530360⟩ ⟨false,
  258550009480852933413872897751974968192670438010676260484148286313846308242⟩ = true := by
  decide +kernel

theorem o_row_30 : oGrid.row evalE 30 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_30_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_30_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_30_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_30_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_30_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_30_2000).1
    (bothLoop_sound b_30_2400).1))))))

theorem n_row_30 : nGrid.row evalE 30 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_30_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_30_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_30_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_30_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_30_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_30_2000).2 (bothLoop_sound b_30_2400).2))))))

theorem b_31_0 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4638345533824786352458091104810666955571987728761277745191676452287350773252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_31_400 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 400 ⟨false,
  4638345533824786352458091104810666955571987728761277745191676452287350773252⟩ ⟨false, 0⟩ ⟨false,
  7459527723929474152495451633631869324963568313896972925237105407743002897470⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_31_800 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 800 ⟨false,
  7459527723929474152495451633631869324963568313896972925237105407743002897470⟩ ⟨false, 0⟩ ⟨false,
  8524709509721846622369648157654263263899809327569958011712188997065232039570⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_31_1200 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8524709509721846622369648157654263263899809327569958011712188997065232039570⟩ ⟨false, 0⟩ ⟨false,
  8730719849652270251750694271237167934278618431583573127361374186094137699244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_31_1600 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8730719849652270251750694271237167934278618431583573127361374186094137699244⟩ ⟨false, 0⟩ ⟨false,
  8565393329808311374418217854324646245768916710046075192934316712870470632236⟩ ⟨false,
  167175862173674883254550523444641124330121061083748942449712068936318529958⟩ = true := by
  decide +kernel

theorem b_31_2000 : bothSeg evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8565393329808311374418217854324646245768916710046075192934316712870470632236⟩ ⟨false,
  167175862173674883254550523444641124330121061083748942449712068936318529958⟩ ⟨false,
  8474780350632683546706966312555131454319245241586587634638568489662327993166⟩ ⟨false,
  258302359149781303700993394656437049896184184746432328236351083660720741558⟩ = true := by
  decide +kernel

theorem b_31_2400 : bothLoop evalE (oGrid.idx 31) (oGrid.dm 31) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 31) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8474780350632683546706966312555131454319245241586587634638568489662327993166⟩ ⟨false,
  258302359149781303700993394656437049896184184746432328236351083660720741558⟩ = true := by
  decide +kernel

theorem o_row_31 : oGrid.row evalE 31 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_31_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_31_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_31_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_31_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_31_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_31_2000).1
    (bothLoop_sound b_31_2400).1))))))

theorem n_row_31 : nGrid.row evalE 31 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_31_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_31_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_31_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_31_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_31_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_31_2000).2 (bothLoop_sound b_31_2400).2))))))

theorem b_32_0 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4622087849868427778958684320954244084475491588718112271882538227696934669178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_32_400 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 400 ⟨false,
  4622087849868427778958684320954244084475491588718112271882538227696934669178⟩ ⟨false, 0⟩ ⟨false,
  7433886325001773545070121855162274209080529693126816599298805368227034114934⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_32_800 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 800 ⟨false,
  7433886325001773545070121855162274209080529693126816599298805368227034114934⟩ ⟨false, 0⟩ ⟨false,
  8495509524838668243037714148531939274942443021337223820367002085301439829504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_32_1200 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8495509524838668243037714148531939274942443021337223820367002085301439829504⟩ ⟨false, 0⟩ ⟨false,
  8700561991190289583753934560632087458303568445133120045747548975207071109418⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_32_1600 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8700561991190289583753934560632087458303568445133120045747548975207071109418⟩ ⟨false, 0⟩ ⟨false,
  8534922285653262948732791764101125091384491848593185871169701452532914261290⟩ ⟨false,
  167441016967676496442381300839709978241969021382139371646471105561188211192⟩ = true := by
  decide +kernel

theorem b_32_2000 : bothSeg evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8534922285653262948732791764101125091384491848593185871169701452532914261290⟩ ⟨false,
  167441016967676496442381300839709978241969021382139371646471105561188211192⟩ ⟨false,
  8444828639421175680177121057985167207389662346513412207540239618086472817750⟩ ⟨false,
  258055527331615484478638639336655984607996393858701018553693753590415015932⟩ = true := by
  decide +kernel

theorem b_32_2400 : bothLoop evalE (oGrid.idx 32) (oGrid.dm 32) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 32) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8444828639421175680177121057985167207389662346513412207540239618086472817750⟩ ⟨false,
  258055527331615484478638639336655984607996393858701018553693753590415015932⟩ = true := by
  decide +kernel

theorem o_row_32 : oGrid.row evalE 32 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_32_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_32_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_32_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_32_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_32_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_32_2000).1
    (bothLoop_sound b_32_2400).1))))))

theorem n_row_32 : nGrid.row evalE 32 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_32_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_32_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_32_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_32_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_32_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_32_2000).2 (bothLoop_sound b_32_2400).2))))))

theorem b_33_0 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4605877798726145276287471442851017681201695953601445748805682862626455481228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_33_400 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 400 ⟨false,
  4605877798726145276287471442851017681201695953601445748805682862626455481228⟩ ⟨false, 0⟩ ⟨false,
  7408314807314775652651382636094883924364147158105647990687932966257024498274⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_33_800 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 800 ⟨false,
  7408314807314775652651382636094883924364147158105647990687932966257024498274⟩ ⟨false, 0⟩ ⟨false,
  8466385645815735692602872372732859605712904042413825991459245876326042152710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_33_1200 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8466385645815735692602872372732859605712904042413825991459245876326042152710⟩ ⟨false, 0⟩ ⟨false,
  8670481820131673084328551984234928134439714377522528985582779451118946352786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_33_1600 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8670481820131673084328551984234928134439714377522528985582779451118946352786⟩ ⟨false, 0⟩ ⟨false,
  8504531290204855739412229529017081313197139811535365701132080136725025912068⟩ ⟨false,
  167704602725715449237354622167347246039574648681749257984775163842096470970⟩ = true := by
  decide +kernel

theorem b_33_2000 : bothSeg evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8504531290204855739412229529017081313197139811535365701132080136725025912068⟩ ⟨false,
  167704602725715449237354622167347246039574648681749257984775163842096470970⟩ ⟨false,
  8414954693545354452384389813899283418926432368041822762577400225933542536552⟩ ⟨false,
  257809211002182984090967955841626724437800601771101975110355192811071073872⟩ = true := by
  decide +kernel

theorem b_33_2400 : bothLoop evalE (oGrid.idx 33) (oGrid.dm 33) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 33) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8414954693545354452384389813899283418926432368041822762577400225933542536552⟩ ⟨false,
  257809211002182984090967955841626724437800601771101975110355192811071073872⟩ = true := by
  decide +kernel

theorem o_row_33 : oGrid.row evalE 33 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_33_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_33_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_33_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_33_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_33_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_33_2000).1
    (bothLoop_sound b_33_2400).1))))))

theorem n_row_33 : nGrid.row evalE 33 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_33_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_33_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_33_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_33_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_33_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_33_2000).2 (bothLoop_sound b_33_2400).2))))))

theorem b_34_0 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4589715154695903529900150121632672154466759601178810460979384223891393948252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_34_400 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 400 ⟨false,
  4589715154695903529900150121632672154466759601178810460979384223891393948252⟩ ⟨false, 0⟩ ⟨false,
  7382813002993475500138469022515058218812799604771005236298693884363558214412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_34_800 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 800 ⟨false,
  7382813002993475500138469022515058218812799604771005236298693884363558214412⟩ ⟨false, 0⟩ ⟨false,
  8437337697939051502600234827204684582742496131615184228538947365143603976152⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_34_1200 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8437337697939051502600234827204684582742496131615184228538947365143603976152⟩ ⟨false, 0⟩ ⟨false,
  8640479178516887803955119472431611252438884416952792906411992501005171584508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_34_1600 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8640479178516887803955119472431611252438884416952792906411992501005171584508⟩ ⟨false, 0⟩ ⟨false,
  8474220311339192367370500690084244131299806067492255787857635234111664154580⟩ ⟨false,
  167966181225364966676052800410777224919016491072673601388368943544279096054⟩ = true := by
  decide +kernel

theorem b_34_2000 : bothSeg evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8474220311339192367370500690084244131299806067492255787857635234111664154580⟩ ⟨false,
  167966181225364966676052800410777224919016491072673601388368943544279096054⟩ ⟨false,
  8385158470792199216914553648479788220178475301844657283216120372727575894242⟩ ⟨false,
  257563085347493120200984785274349955287636657859195299250661712846944493934⟩ = true := by
  decide +kernel

theorem b_34_2400 : bothLoop evalE (oGrid.idx 34) (oGrid.dm 34) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 34) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8385158470792199216914553648479788220178475301844657283216120372727575894242⟩ ⟨false,
  257563085347493120200984785274349955287636657859195299250661712846944493934⟩ = true := by
  decide +kernel

theorem o_row_34 : oGrid.row evalE 34 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_34_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_34_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_34_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_34_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_34_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_34_2000).1
    (bothLoop_sound b_34_2400).1))))))

theorem n_row_34 : nGrid.row evalE 34 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_34_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_34_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_34_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_34_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_34_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_34_2000).2 (bothLoop_sound b_34_2400).2))))))

theorem b_35_0 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4573599864231593323001032043094907785115264047578512660430534827935210430516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_35_400 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 400 ⟨false,
  4573599864231593323001032043094907785115264047578512660430534827935210430516⟩ ⟨false, 0⟩ ⟨false,
  7357380705510489629882921846608738939894206539028286315381788577556478015434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_35_800 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 800 ⟨false,
  7357380705510489629882921846608738939894206539028286315381788577556478015434⟩ ⟨false, 0⟩ ⟨false,
  8408365516827845228552303972341763718202105673342134647205744118466976573362⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_35_1200 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8408365516827845228552303972341763718202105673342134647205744118466976573362⟩ ⟨false, 0⟩ ⟨false,
  8610553914052408660467942442925018977221801976842928348170247430417929896666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_35_1600 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8610553914052408660467942442925018977221801976842928348170247430417929896666⟩ ⟨false, 0⟩ ⟨false,
  8443988902635743643688311006753714426101881555765479243739539899308295507886⟩ ⟨false,
  168226312194643039969127202768371546125706477547329536182214083390206542980⟩ = true := by
  decide +kernel

theorem b_35_2000 : bothSeg evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8443988902635743643688311006753714426101881555765479243739539899308295507886⟩ ⟨false,
  168226312194643039969127202768371546125706477547329536182214083390206542980⟩ ⟨false,
  8355439513705291986303417776548271265645704454790148311445735671278151849098⟩ ⟨false,
  257317653462739182532982952459780049716892544755245284369189745778287759492⟩ = true := by
  decide +kernel

theorem b_35_2400 : bothLoop evalE (oGrid.idx 35) (oGrid.dm 35) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 35) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8355439513705291986303417776548271265645704454790148311445735671278151849098⟩ ⟨false,
  257317653462739182532982952459780049716892544755245284369189745778287759492⟩ = true := by
  decide +kernel

theorem o_row_35 : oGrid.row evalE 35 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_35_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_35_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_35_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_35_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_35_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_35_2000).1
    (bothLoop_sound b_35_2400).1))))))

theorem n_row_35 : nGrid.row evalE 35 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_35_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_35_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_35_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_35_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_35_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_35_2000).2 (bothLoop_sound b_35_2400).2))))))

end SandierSerfaty.CertData.Box
