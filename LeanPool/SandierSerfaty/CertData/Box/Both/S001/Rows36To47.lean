/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 36–47

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_36_0 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4557531795547938740866631519720824055197243374445501865911300160727757421708⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_36_400 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 400 ⟨false,
  4557531795547938740866631519720824055197243374445501865911300160727757421708⟩ ⟨false, 0⟩ ⟨false,
  7332017768003064544221039004486656873672323960194378406834800615967488068922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_36_800 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 800 ⟨false,
  7332017768003064544221039004486656873672323960194378406834800615967488068922⟩ ⟨false, 0⟩ ⟨false,
  8379468920161249880148836860368828368810024982985714285367811417741306495228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_36_1200 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8379468920161249880148836860368828368810024982985714285367811417741306495228⟩ ⟨false, 0⟩ ⟨false,
  8580705811159483882102753454110188869105411537156142734813019651233244634226⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_36_1600 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8580705811159483882102753454110188869105411537156142734813019651233244634226⟩ ⟨false, 0⟩ ⟨false,
  8413837200585514306452816953019230799567981919208115412699608937056066248020⟩ ⟨false,
  168484636285930499264409099524001295358773184610875807489473279235556346400⟩ = true := by
  decide +kernel

theorem b_36_2000 : bothSeg evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8413837200585514306452816953019230799567981919208115412699608937056066248020⟩ ⟨false,
  168484636285930499264409099524001295358773184610875807489473279235556346400⟩ ⟨false,
  8325798017971433837283554375890588581142291243503771748177057344187583820854⟩ ⟨false,
  257072530246451520041648536224655515339647261209888659278658849251874549542⟩ = true := by
  decide +kernel

theorem b_36_2400 : bothLoop evalE (oGrid.idx 36) (oGrid.dm 36) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 36) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8325798017971433837283554375890588581142291243503771748177057344187583820854⟩ ⟨false,
  257072530246451520041648536224655515339647261209888659278658849251874549542⟩ = true := by
  decide +kernel

theorem o_row_36 : oGrid.row evalE 36 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_36_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_36_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_36_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_36_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_36_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_36_2000).1
    (bothLoop_sound b_36_2400).1))))))

theorem n_row_36 : nGrid.row evalE 36 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_36_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_36_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_36_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_36_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_36_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_36_2000).2 (bothLoop_sound b_36_2400).2))))))

theorem b_37_0 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4541510743645139955643027747714759507880451602782925550039688561451032955194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_37_400 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 400 ⟨false,
  4541510743645139955643027747714759507880451602782925550039688561451032955194⟩ ⟨false, 0⟩ ⟨false,
  7306723998264271812988261001770410668984101675783753108297733656614820749138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_37_800 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 800 ⟨false,
  7306723998264271812988261001770410668984101675783753108297733656614820749138⟩ ⟨false, 0⟩ ⟨false,
  8350647727576745793965379188978507156111819956576442362928286743603493011480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_37_1200 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8350647727576745793965379188978507156111819956576442362928286743603493011480⟩ ⟨false, 0⟩ ⟨false,
  8550934740713539433336363061172235826265483980435294323615625625059614858332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_37_1600 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8550934740713539433336363061172235826265483980435294323615625625059614858332⟩ ⟨false, 0⟩ ⟨false,
  8383764901353086539157905870262036481037654022560289029871730315390559317408⟩ ⟨false,
  168741259546376323726003547332223749413508337633168260280346156769271490386⟩ = true := by
  decide +kernel

theorem b_37_2000 : bothSeg evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8383764901353086539157905870262036481037654022560289029871730315390559317408⟩ ⟨false,
  168741259546376323726003547332223749413508337633168260280346156769271490386⟩ ⟨false,
  8296233664294760323098284192610122381288991704731862866215541288445433751746⟩ ⟨false,
  256827818893533553415406719026263175417469876570102008059125993238961186376⟩ = true := by
  decide +kernel

theorem b_37_2400 : bothLoop evalE (oGrid.idx 37) (oGrid.dm 37) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 37) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8296233664294760323098284192610122381288991704731862866215541288445433751746⟩ ⟨false,
  256827818893533553415406719026263175417469876570102008059125993238961186376⟩ = true := by
  decide +kernel

theorem o_row_37 : oGrid.row evalE 37 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_37_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_37_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_37_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_37_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_37_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_37_2000).1
    (bothLoop_sound b_37_2400).1))))))

theorem n_row_37 : nGrid.row evalE 37 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_37_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_37_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_37_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_37_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_37_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_37_2000).2 (bothLoop_sound b_37_2400).2))))))

theorem b_38_0 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4525536600229696731660870224709102198892579289538500348468236235920744485858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_38_400 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 400 ⟨false,
  4525536600229696731660870224709102198892579289538500348468236235920744485858⟩ ⟨false, 0⟩ ⟨false,
  7281499216321360406205142831203586756234544052073591585078207028798151104060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_38_800 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 800 ⟨false,
  7281499216321360406205142831203586756234544052073591585078207028798151104060⟩ ⟨false, 0⟩ ⟨false,
  8321901788890243778387735545372940889399985151398646067533498201855932007842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_38_1200 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8321901788890243778387735545372940889399985151398646067533498201855932007842⟩ ⟨false, 0⟩ ⟨false,
  8521240509169778175544780441313382728063821796759816134428480820201381813536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_38_1600 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8521240509169778175544780441313382728063821796759816134428480820201381813536⟩ ⟨false, 0⟩ ⟨false,
  8353771926326973385757769336880582550207928270062544471259201999632452581012⟩ ⟨false,
  168995644888727044150839242982974151308242880230173540068120945015513083678⟩ = true := by
  decide +kernel

theorem b_38_2000 : bothSeg evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8353771926326973385757769336880582550207928270062544471259201999632452581012⟩ ⟨false,
  168995644888727044150839242982974151308242880230173540068120945015513083678⟩ ⟨false,
  8266746334190551336531804940659554177149196228461058566007692353101366144070⟩ ⟨false,
  256582939682129839212675280633400798161462161385333400225286747687625610836⟩ = true := by
  decide +kernel

theorem b_38_2400 : bothLoop evalE (oGrid.idx 38) (oGrid.dm 38) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 38) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8266746334190551336531804940659554177149196228461058566007692353101366144070⟩ ⟨false,
  256582939682129839212675280633400798161462161385333400225286747687625610836⟩ = true := by
  decide +kernel

theorem o_row_38 : oGrid.row evalE 38 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_38_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_38_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_38_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_38_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_38_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_38_2000).1
    (bothLoop_sound b_38_2400).1))))))

theorem n_row_38 : nGrid.row evalE 38 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_38_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_38_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_38_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_38_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_38_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_38_2000).2 (bothLoop_sound b_38_2400).2))))))

theorem b_39_0 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4509609239616135423805071302707615549875199778261568980004973854356193769426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_39_400 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 400 ⟨false,
  4509609239616135423805071302707615549875199778261568980004973854356193769426⟩ ⟨false, 0⟩ ⟨false,
  7256343356376189398652077070756851944087767397251899807690470033318266239224⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_39_800 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 800 ⟨false,
  7256343356376189398652077070756851944087767397251899807690470033318266239224⟩ ⟨false, 0⟩ ⟨false,
  8293231023082848517990482797535439837229221369624289302715552326391132146126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_39_1200 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8293231023082848517990482797535439837229221369624289302715552326391132146126⟩ ⟨false, 0⟩ ⟨false,
  8491623073919055030040292663799568630244290453710481147403285888188343365700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_39_1600 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8491623073919055030040292663799568630244290453710481147403285888188343365700⟩ ⟨false, 0⟩ ⟨false,
  8323858043152940844057128304616517058421430550336141670045860539440536443948⟩ ⟨false,
  169249016265248728388987221320433392646292102576366649158971116048741661530⟩ = true := by
  decide +kernel

theorem b_39_2000 : bothSeg evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8323858043152940844057128304616517058421430550336141670045860539440536443948⟩ ⟨false,
  169249016265248728388987221320433392646292102576366649158971116048741661530⟩ ⟨false,
  8237335829032518970274319574831680990184056585454779809646071961214220376190⟩ ⟨false,
  256339215181584585536034309383175693207050552287043799216054752537662875748⟩ = true := by
  decide +kernel

theorem b_39_2400 : bothLoop evalE (oGrid.idx 39) (oGrid.dm 39) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 39) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8237335829032518970274319574831680990184056585454779809646071961214220376190⟩ ⟨false,
  256339215181584585536034309383175693207050552287043799216054752537662875748⟩ = true := by
  decide +kernel

theorem o_row_39 : oGrid.row evalE 39 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_39_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_39_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_39_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_39_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_39_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_39_2000).1
    (bothLoop_sound b_39_2400).1))))))

theorem n_row_39 : nGrid.row evalE 39 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_39_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_39_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_39_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_39_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_39_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_39_2000).2 (bothLoop_sound b_39_2400).2))))))

theorem b_40_0 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4493728604883189659908669270491620731645936042317318527396235149034738886052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_40_400 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 400 ⟨false,
  4493728604883189659908669270491620731645936042317318527396235149034738886052⟩ ⟨false, 0⟩ ⟨false,
  7231256198956916740110682338431487191171985969425826766106878302404441998488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_40_800 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 800 ⟨false,
  7231256198956916740110682338431487191171985969425826766106878302404441998488⟩ ⟨false, 0⟩ ⟨false,
  8264635209568071839818914790856171558684105553466215787967339363133329367844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_40_1200 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8264635209568071839818914790856171558684105553466215787967339363133329367844⟩ ⟨false, 0⟩ ⟨false,
  8462082192446890926678141811312173358045548237530107343418006935255686183366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_40_1600 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8462082192446890926678141811312173358045548237530107343418006935255686183366⟩ ⟨false, 0⟩ ⟨false,
  8294023255340140371144190180658982890415123452997215755542346690640595548174⟩ ⟨false,
  169500261443442317680187753206069090188331435210766752633824417301125634066⟩ = true := by
  decide +kernel

theorem b_40_2000 : bothSeg evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8294023255340140371144190180658982890415123452997215755542346690640595548174⟩ ⟨false,
  169500261443442317680187753206069090188331435210766752633824417301125634066⟩ ⟨false,
  8208002134688902115028997968953285330050349304171123969980686102098232342476⟩ ⟨false,
  256095389085425027233586924703927645766999434328730164081382774169340808972⟩ = true := by
  decide +kernel

theorem b_40_2400 : bothLoop evalE (oGrid.idx 40) (oGrid.dm 40) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 40) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8208002134688902115028997968953285330050349304171123969980686102098232342476⟩ ⟨false,
  256095389085425027233586924703927645766999434328730164081382774169340808972⟩ = true := by
  decide +kernel

theorem o_row_40 : oGrid.row evalE 40 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_40_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_40_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_40_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_40_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_40_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_40_2000).1
    (bothLoop_sound b_40_2400).1))))))

theorem n_row_40 : nGrid.row evalE 40 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_40_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_40_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_40_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_40_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_40_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_40_2000).2 (bothLoop_sound b_40_2400).2))))))

theorem b_41_0 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4477894468669685938268017671503769436466521156937458822669581540210841337294⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_41_400 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 400 ⟨false,
  4477894468669685938268017671503769436466521156937458822669581540210841337294⟩ ⟨false, 0⟩ ⟨false,
  7206237540763987617043602986541825488429832569607461434567413123051197373674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_41_800 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 800 ⟨false,
  7206237540763987617043602986541825488429832569607461434567413123051197373674⟩ ⟨false, 0⟩ ⟨false,
  8236114172116476484877115356872767371677417503443688898380223912523552197522⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_41_1200 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8236114172116476484877115356872767371677417503443688898380223912523552197522⟩ ⟨false, 0⟩ ⟨false,
  8432617724090100418959924837408321742143089070371900302286401791618332108310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_41_1600 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8432617724090100418959924837408321742143089070371900302286401791618332108310⟩ ⟨false, 0⟩ ⟨false,
  8264266948695507856418979724413207279073337858716111595641442309196611117802⟩ ⟨false,
  169750127798135301472735644037049756014167947855417448944921450473714314720⟩ = true := by
  decide +kernel

theorem b_41_2000 : bothSeg evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8264266948695507856418979724413207279073337858716111595641442309196611117802⟩ ⟨false,
  169750127798135301472735644037049756014167947855417448944921450473714314720⟩ ⟨false,
  8178744608648274996315987538118905434583213783369951502829424573097948487874⟩ ⟨false,
  255852400987566993943772945745381451905199588308754374015350994592237716930⟩ = true := by
  decide +kernel

theorem b_41_2400 : bothLoop evalE (oGrid.idx 41) (oGrid.dm 41) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 41) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8178744608648274996315987538118905434583213783369951502829424573097948487874⟩ ⟨false,
  255852400987566993943772945745381451905199588308754374015350994592237716930⟩ = true := by
  decide +kernel

theorem o_row_41 : oGrid.row evalE 41 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_41_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_41_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_41_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_41_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_41_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_41_2000).1
    (bothLoop_sound b_41_2400).1))))))

theorem n_row_41 : nGrid.row evalE 41 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_41_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_41_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_41_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_41_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_41_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_41_2000).2 (bothLoop_sound b_41_2400).2))))))

theorem b_42_0 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4462106752308590419523397849469311309850595994266077888777765183241569775902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_42_400 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 400 ⟨false,
  4462106752308590419523397849469311309850595994266077888777765183241569775902⟩ ⟨false, 0⟩ ⟨false,
  7181287230022954400180923369700633595912945333478715761955413957874820492054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_42_800 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 800 ⟨false,
  7181287230022954400180923369700633595912945333478715761955413957874820492054⟩ ⟨false, 0⟩ ⟨false,
  8207667735021628173432816863740118673492817868942433498456081890565626528120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_42_1200 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8207667735021628173432816863740118673492817868942433498456081890565626528120⟩ ⟨false, 0⟩ ⟨false,
  8403229470707194596907783162030230602402872065862317416354113675150085991524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_42_1600 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8403229470707194596907783162030230602402872065862317416354113675150085991524⟩ ⟨false, 0⟩ ⟨false,
  8234589248962193248507076983372189350124498136845713710949687961686830365520⟩ ⟨false,
  169998028627044360274570480930017648789848323451930009235442940991876091170⟩ = true := by
  decide +kernel

theorem b_42_2000 : bothSeg evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8234589248962193248507076983372189350124498136845713710949687961686830365520⟩ ⟨false,
  169998028627044360274570480930017648789848323451930009235442940991876091170⟩ ⟨false,
  8149563382551790555402895835907719323118347420643974760446858890810113972978⟩ ⟨false,
  255609451362739317858141840797504861428129089300503227931255675143813549886⟩ = true := by
  decide +kernel

theorem b_42_2400 : bothLoop evalE (oGrid.idx 42) (oGrid.dm 42) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 42) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8149563382551790555402895835907719323118347420643974760446858890810113972978⟩ ⟨false,
  255609451362739317858141840797504861428129089300503227931255675143813549886⟩ = true := by
  decide +kernel

theorem o_row_42 : oGrid.row evalE 42 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_42_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_42_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_42_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_42_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_42_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_42_2000).1
    (bothLoop_sound b_42_2400).1))))))

theorem n_row_42 : nGrid.row evalE 42 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_42_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_42_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_42_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_42_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_42_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_42_2000).2 (bothLoop_sound b_42_2400).2))))))

theorem b_43_0 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4446365328149498229436257951051724266249320756775872009183321286926311404198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_43_400 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 400 ⟨false,
  4446365328149498229436257951051724266249320756775872009183321286926311404198⟩ ⟨false, 0⟩ ⟨false,
  7156405236652205579620165323769749381055077358309936155308041607839255044508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_43_800 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 800 ⟨false,
  7156405236652205579620165323769749381055077358309936155308041607839255044508⟩ ⟨false, 0⟩ ⟨false,
  8179295888728928306434768621617861639605022617440845396750097407014312691094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_43_1200 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8179295888728928306434768621617861639605022617440845396750097407014312691094⟩ ⟨false, 0⟩ ⟨false,
  8373917428600506836984840798428991429785050084159906950214789735712244055158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_43_1600 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8373917428600506836984840798428991429785050084159906950214789735712244055158⟩ ⟨false, 0⟩ ⟨false,
  8204990072729907157070399363274049204116545337517376621978484771110936216660⟩ ⟨false,
  170244413173854394651799074731175162032484084014284504053543779593869554368⟩ = true := by
  decide +kernel

theorem b_43_2000 : bothSeg evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8204990072729907157070399363274049204116545337517376621978484771110936216660⟩ ⟨false,
  170244413173854394651799074731175162032484084014284504053543779593869554368⟩ ⟨false,
  8120458443052467087318182962937932929082928665259264526798198238106167874728⟩ ⟨false,
  255367070237165827517561148956781296272195553954782047755855449412374334132⟩ = true := by
  decide +kernel

theorem b_43_2400 : bothLoop evalE (oGrid.idx 43) (oGrid.dm 43) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 43) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8120458443052467087318182962937932929082928665259264526798198238106167874728⟩ ⟨false,
  255367070237165827517561148956781296272195553954782047755855449412374334132⟩ = true := by
  decide +kernel

theorem o_row_43 : oGrid.row evalE 43 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_43_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_43_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_43_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_43_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_43_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_43_2000).1
    (bothLoop_sound b_43_2400).1))))))

theorem n_row_43 : nGrid.row evalE 43 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_43_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_43_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_43_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_43_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_43_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_43_2000).2 (bothLoop_sound b_43_2400).2))))))

theorem b_44_0 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4430670009716798741629867000339568432590950840473592594810987432351417252858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_44_400 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 400 ⟨false,
  4430670009716798741629867000339568432590950840473592594810987432351417252858⟩ ⟨false, 0⟩ ⟨false,
  7131591218031693612310853726846502184302076822627850858580398276150105397558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_44_800 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 800 ⟨false,
  7131591218031693612310853726846502184302076822627850858580398276150105397558⟩ ⟨false, 0⟩ ⟨false,
  8150998305463628913271091037883407057471226086913870897472476174703611752444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_44_1200 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8150998305463628913271091037883407057471226086913870897472476174703611752444⟩ ⟨false, 0⟩ ⟨false,
  8344681295771615984038547087139667496582681355767860552289666058107447587412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_44_1600 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8344681295771615984038547087139667496582681355767860552289666058107447587412⟩ ⟨false, 0⟩ ⟨false,
  8175469125187557051959760833901593034916656692130695276514552283480491175740⟩ ⟨false,
  170488968776014644304942661740902282993867057113894904685004373034450370104⟩ = true := by
  decide +kernel

theorem b_44_2000 : bothSeg evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8175469125187557051959760833901593034916656692130695276514552283480491175740⟩ ⟨false,
  170488968776014644304942661740902282993867057113894904685004373034450370104⟩ ⟨false,
  8091429422703504435517182890233973795644150930392318185885967898894239893230⟩ ⟨false,
  255124934350983756254670970625374868667619719683272574187638947811748733934⟩ = true := by
  decide +kernel

theorem b_44_2400 : bothLoop evalE (oGrid.idx 44) (oGrid.dm 44) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 44) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8091429422703504435517182890233973795644150930392318185885967898894239893230⟩ ⟨false,
  255124934350983756254670970625374868667619719683272574187638947811748733934⟩ = true := by
  decide +kernel

theorem o_row_44 : oGrid.row evalE 44 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_44_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_44_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_44_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_44_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_44_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_44_2000).1
    (bothLoop_sound b_44_2400).1))))))

theorem n_row_44 : nGrid.row evalE 44 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_44_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_44_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_44_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_44_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_44_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_44_2000).2 (bothLoop_sound b_44_2400).2))))))

theorem b_45_0 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4415020783994660816472664533113769682145643048823972713133002355966962649494⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_45_400 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 400 ⟨false,
  4415020783994660816472664533113769682145643048823972713133002355966962649494⟩ ⟨false, 0⟩ ⟨false,
  7106845146735594435158992341520733852935291765973607553008682317018586910860⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_45_800 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 800 ⟨false,
  7106845146735594435158992341520733852935291765973607553008682317018586910860⟩ ⟨false, 0⟩ ⟨false,
  8122774948514955387069214283749051854945411023425013678905739238280428775450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_45_1200 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8122774948514955387069214283749051854945411023425013678905739238280428775450⟩ ⟨false, 0⟩ ⟨false,
  8315521024231619037690894512356244504547413851558446627989917121747600725260⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_45_1600 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8315521024231619037690894512356244504547413851558446627989917121747600725260⟩ ⟨false, 0⟩ ⟨false,
  8146026501281382940978671145001940684089146747531955208343345531881658086054⟩ ⟨false,
  170731939136765157071375180319470250305341696108418370122054196560502932056⟩ = true := by
  decide +kernel

theorem b_45_2000 : bothSeg evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8146026501281382940978671145001940684089146747531955208343345531881658086054⟩ ⟨false,
  170731939136765157071375180319470250305341696108418370122054196560502932056⟩ ⟨false,
  8062476438842846968801515135109814919606745946850163039108922791167728203176⟩ ⟨false,
  254883261740368518413396075025233655829457224807043325885279045359680987512⟩ = true := by
  decide +kernel

theorem b_45_2400 : bothLoop evalE (oGrid.idx 45) (oGrid.dm 45) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 45) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8062476438842846968801515135109814919606745946850163039108922791167728203176⟩ ⟨false,
  254883261740368518413396075025233655829457224807043325885279045359680987512⟩ = true := by
  decide +kernel

theorem o_row_45 : oGrid.row evalE 45 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_45_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_45_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_45_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_45_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_45_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_45_2000).1
    (bothLoop_sound b_45_2400).1))))))

theorem n_row_45 : nGrid.row evalE 45 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_45_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_45_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_45_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_45_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_45_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_45_2000).2 (bothLoop_sound b_45_2400).2))))))

theorem b_46_0 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4399417434278842507065586998806222694299859270437283542577020780058579956314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_46_400 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 400 ⟨false,
  4399417434278842507065586998806222694299859270437283542577020780058579956314⟩ ⟨false, 0⟩ ⟨false,
  7082166739276433127576249986439881757230975274191228645346965341944877983444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_46_800 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 800 ⟨false,
  7082166739276433127576249986439881757230975274191228645346965341944877983444⟩ ⟨false, 0⟩ ⟨false,
  8094625519658121588744652892857359491634604059069721357116713359913497673006⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_46_1200 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8094625519658121588744652892857359491634604059069721357116713359913497673006⟩ ⟨false, 0⟩ ⟨false,
  8286436314254096080484627693430169588691462583627064144246618057422292117434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_46_1600 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8286436314254096080484627693430169588691462583627064144246618057422292117434⟩ ⟨false, 0⟩ ⟨false,
  8116661659229883238221441644330930288757722339469039445282029922011430616820⟩ ⟨false,
  170973607255695000319588220058712694143574237873404661676467838049207633534⟩ = true := by
  decide +kernel

theorem b_46_2000 : bothSeg evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8116661659229883238221441644330930288757722339469039445282029922011430616820⟩ ⟨false,
  170973607255695000319588220058712694143574237873404661676467838049207633534⟩ ⟨false,
  8033598921945295979553192874963742817158117034245821554672826335061046085588⟩ ⟨false,
  254642374275386979396905542063871430013062708728638840677405652337186964212⟩ = true := by
  decide +kernel

theorem b_46_2400 : bothLoop evalE (oGrid.idx 46) (oGrid.dm 46) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 46) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8033598921945295979553192874963742817158117034245821554672826335061046085588⟩ ⟨false,
  254642374275386979396905542063871430013062708728638840677405652337186964212⟩ = true := by
  decide +kernel

theorem o_row_46 : oGrid.row evalE 46 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_46_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_46_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_46_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_46_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_46_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_46_2000).1
    (bothLoop_sound b_46_2400).1))))))

theorem n_row_46 : nGrid.row evalE 46 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_46_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_46_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_46_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_46_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_46_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_46_2000).2 (bothLoop_sound b_46_2400).2))))))

theorem b_47_0 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4383859834212540704758799834791434684454514667962535052650926379209318739594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_47_400 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 400 ⟨false,
  4383859834212540704758799834791434684454514667962535052650926379209318739594⟩ ⟨false, 0⟩ ⟨false,
  7057555972602966867380250618747272431948143816675463265554020263417802065064⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_47_800 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 800 ⟨false,
  7057555972602966867380250618747272431948143816675463265554020263417802065064⟩ ⟨false, 0⟩ ⟨false,
  8066550051279589626033670174691915900656703886636499145981067830434229156342⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_47_1200 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 1200 ⟨false,
  8066550051279589626033670174691915900656703886636499145981067830434229156342⟩ ⟨false, 0⟩ ⟨false,
  8257427210927728564651846800813450027531377864399214879692641064412176834364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_47_1600 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 1600 ⟨false,
  8257427210927728564651846800813450027531377864399214879692641064412176834364⟩ ⟨false, 0⟩ ⟨false,
  8087374936759756170398571971812551322904480221729290071890845972412553345958⟩ ⟨false,
  171213165753816763458565768273028559424058119872360767759879445644484563934⟩ = true := by
  decide +kernel

theorem b_47_2000 : bothSeg evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr 400 2000 ⟨false,
  8087374936759756170398571971812551322904480221729290071890845972412553345958⟩ ⟨false,
  171213165753816763458565768273028559424058119872360767759879445644484563934⟩ ⟨false,
  8004797206275247521359899264432367338159123255994104761568278752394613645836⟩ ⟨false,
  254401386792492891929999272018314745417116385373371863940584236622253584922⟩ = true := by
  decide +kernel

theorem b_47_2400 : bothLoop evalE (oGrid.idx 47) (oGrid.dm 47) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 47) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  8004797206275247521359899264432367338159123255994104761568278752394613645836⟩ ⟨false,
  254401386792492891929999272018314745417116385373371863940584236622253584922⟩ = true := by
  decide +kernel

theorem o_row_47 : oGrid.row evalE 47 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_47_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_47_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_47_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_47_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_47_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_47_2000).1
    (bothLoop_sound b_47_2400).1))))))

theorem n_row_47 : nGrid.row evalE 47 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_47_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_47_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_47_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_47_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_47_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_47_2000).2 (bothLoop_sound b_47_2400).2))))))

end SandierSerfaty.CertData.Box
