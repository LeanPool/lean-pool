/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 120–131

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_120_0 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 120) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3363730844970994712361153820819321492910481987074469877337927921706530664414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_120_400 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 120) oGrid.kl oGrid.kr 400 400 ⟨false,
  3363730844970994712361153820819321492910481987074469877337927921706530664414⟩ ⟨false, 0⟩ ⟨false,
  5433244318748006213814360472366179325231207207696696048866015080718798623024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_120_800 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 120) oGrid.kl oGrid.kr 400 800 ⟨false,
  5433244318748006213814360472366179325231207207696696048866015080718798623024⟩ ⟨false, 0⟩ ⟨false,
  6206493969188327880173736326877257460784770144717281603208984808176752814830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_120_1200 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 120) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6206493969188327880173736326877257460784770144717281603208984808176752814830⟩ ⟨false, 0⟩ ⟨false,
  6332098811849502746278946308663455480872915835448226679939051951879898455880⟩ ⟨false,
  1685061650270128315686730735705764908473986626554366918932027584939489192⟩ = true := by
  decide +kernel

theorem b_120_1600 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 120) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6332098811849502746278946308663455480872915835448226679939051951879898455880⟩ ⟨false,
  1685061650270128315686730735705764908473986626554366918932027584939489192⟩ ⟨false,
  6149456295212994370538810197805168099617140566107206638361844337422629626626⟩ ⟨false,
  184597003727533490846952949853374559598764023314649377798419977328495124002⟩ = true := by
  decide +kernel

theorem b_120_2000 : bothSeg evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 120) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6149456295212994370538810197805168099617140566107206638361844337422629626626⟩ ⟨false,
  184597003727533490846952949853374559598764023314649377798419977328495124002⟩ ⟨false,
  6096007127086932460494953665640467757205583541027818829446319393026052355514⟩ ⟨false,
  238777655769263033538570786383530306887004538476981427463472941386641595414⟩ = true := by
  decide +kernel

theorem b_120_2400 : bothLoop evalE (oGrid.idx 120) (oGrid.dm 120) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 120) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6096007127086932460494953665640467757205583541027818829446319393026052355514⟩ ⟨false,
  238777655769263033538570786383530306887004538476981427463472941386641595414⟩ = true := by
  decide +kernel

theorem o_row_120 : oGrid.row evalE 120 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_120_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_120_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_120_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_120_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_120_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_120_2000).1
    (bothLoop_sound b_120_2400).1))))))

theorem n_row_120 : nGrid.row evalE 120 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_120_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_120_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_120_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_120_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_120_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_120_2000).2 (bothLoop_sound b_120_2400).2))))))

theorem b_121_0 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 121) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3351235644188951750792838021960319011892488095063515777081380372664528015558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_121_400 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 121) oGrid.kl oGrid.kr 400 400 ⟨false,
  3351235644188951750792838021960319011892488095063515777081380372664528015558⟩ ⟨false, 0⟩ ⟨false,
  5413219340678810778952753481159699525374291084136281364918381582281821167348⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_121_800 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 121) oGrid.kl oGrid.kr 400 800 ⟨false,
  5413219340678810778952753481159699525374291084136281364918381582281821167348⟩ ⟨false, 0⟩ ⟨false,
  6183476538779865496729323219606890015867552830779533496581893392874516587456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_121_1200 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 121) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6183476538779865496729323219606890015867552830779533496581893392874516587456⟩ ⟨false, 0⟩ ⟨false,
  6308162361833242479869909564841519408012894462839013634932899119510980755594⟩ ⟨false,
  1811145934572315484623601427431986727382832218767366149254277176398819208⟩ = true := by
  decide +kernel

theorem b_121_1600 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 121) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6308162361833242479869909564841519408012894462839013634932899119510980755594⟩ ⟨false,
  1811145934572315484623601427431986727382832218767366149254277176398819208⟩ ⟨false,
  6125514836498879040538443248479664539859690380836582529508834827507834409068⟩ ⟨false,
  184728874785463103555704871541357005239318174607645130349200574595165026886⟩ = true := by
  decide +kernel

theorem b_121_2000 : bothSeg evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 121) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6125514836498879040538443248479664539859690380836582529508834827507834409068⟩ ⟨false,
  184728874785463103555704871541357005239318174607645130349200574595165026886⟩ ⟨false,
  6072381503644771453432439315045893893687259353991618688439125815103032036378⟩ ⟨false,
  238595416302712839022295704613104562166738512402321008915332962475516652612⟩ = true := by
  decide +kernel

theorem b_121_2400 : bothLoop evalE (oGrid.idx 121) (oGrid.dm 121) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 121) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6072381503644771453432439315045893893687259353991618688439125815103032036378⟩ ⟨false,
  238595416302712839022295704613104562166738512402321008915332962475516652612⟩ = true := by
  decide +kernel

theorem o_row_121 : oGrid.row evalE 121 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_121_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_121_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_121_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_121_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_121_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_121_2000).1
    (bothLoop_sound b_121_2400).1))))))

theorem n_row_121 : nGrid.row evalE 121 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_121_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_121_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_121_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_121_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_121_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_121_2000).2 (bothLoop_sound b_121_2400).2))))))

theorem b_122_0 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 122) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3338777716278288841467520585326672942834572721010287033227979507018881832496⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_122_400 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 122) oGrid.kl oGrid.kr 400 400 ⟨false,
  3338777716278288841467520585326672942834572721010287033227979507018881832496⟩ ⟨false, 0⟩ ⟨false,
  5393250955403616280172967528957192272271885466898969430639071030634262804262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_122_800 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 122) oGrid.kl oGrid.kr 400 800 ⟨false,
  5393250955403616280172967528957192272271885466898969430639071030634262804262⟩ ⟨false, 0⟩ ⟨false,
  6160522132033608499224009639921891869074963849477773556834199284586118880902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_122_1200 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 122) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6160522132033608499224009639921891869074963849477773556834199284586118880902⟩ ⟨false, 0⟩ ⟨false,
  6284285976492077718724028206426041933573203407579235957942159526255962599362⟩ ⟨false,
  1942679657984126623986263294394362071233278061405841011615453904259307510⟩ = true := by
  decide +kernel

theorem b_122_1600 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 122) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6284285976492077718724028206426041933573203407579235957942159526255962599362⟩ ⟨false,
  1942679657984126623986263294394362071233278061405841011615453904259307510⟩ ⟨false,
  6101640089290315308476475111422014610676947264586622873096988133011563578700⟩ ⟨false,
  184859688509857786485436557966036099324240590299965254003958229785066160294⟩ = true := by
  decide +kernel

theorem b_122_2000 : bothSeg evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 122) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6101640089290315308476475111422014610676947264586622873096988133011563578700⟩ ⟨false,
  184859688509857786485436557966036099324240590299965254003958229785066160294⟩ ⟨false,
  6048820583432299278635913193172328622043161608938823399398458910692325024610⟩ ⟨false,
  238413808928740666336310678641638575830918367453244456350972006902345746798⟩ = true := by
  decide +kernel

theorem b_122_2400 : bothLoop evalE (oGrid.idx 122) (oGrid.dm 122) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 122) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6048820583432299278635913193172328622043161608938823399398458910692325024610⟩ ⟨false,
  238413808928740666336310678641638575830918367453244456350972006902345746798⟩ = true := by
  decide +kernel

theorem o_row_122 : oGrid.row evalE 122 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_122_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_122_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_122_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_122_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_122_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_122_2000).1
    (bothLoop_sound b_122_2400).1))))))

theorem n_row_122 : nGrid.row evalE 122 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_122_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_122_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_122_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_122_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_122_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_122_2000).2 (bothLoop_sound b_122_2400).2))))))

theorem b_123_0 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 123) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3326357035489293603042913163004410576733408950848651707327363920817059986456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_123_400 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 123) oGrid.kl oGrid.kr 400 400 ⟨false,
  3326357035489293603042913163004410576733408950848651707327363920817059986456⟩ ⟨false, 0⟩ ⟨false,
  5373339161501308509602810476518260661791051992786333621319350102516936488584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_123_800 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 123) oGrid.kl oGrid.kr 400 800 ⟨false,
  5373339161501308509602810476518260661791051992786333621319350102516936488584⟩ ⟨false, 0⟩ ⟨false,
  6137630721083442482430769888094979352836914680764610985520909925148034357708⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_123_1200 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 123) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6137630721083442482430769888094979352836914680764610985520909925148034357708⟩ ⟨false, 0⟩ ⟨false,
  6260469467144109077135762932296634260731496703854843425967412398643284737960⟩ ⟨false,
  2079948879424631562532708656831994600023744191406332004747338764633192236⟩ = true := by
  decide +kernel

theorem b_123_1600 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 123) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6260469467144109077135762932296634260731496703854843425967412398643284737960⟩ ⟨false,
  2079948879424631562532708656831994600023744191406332004747338764633192236⟩ ⟨false,
  6077832252124800956702975739784053971500425951239268684229750818419728071568⟩ ⟨false,
  184988999460224151277173869281886264583969726061158735797264260978502137754⟩ = true := by
  decide +kernel

theorem b_123_2000 : bothSeg evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 123) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6077832252124800956702975739784053971500425951239268684229750818419728071568⟩ ⟨false,
  184988999460224151277173869281886264583969726061158735797264260978502137754⟩ ⟨false,
  6025324578175018012806106841789966620897103260656989419637450276045166404606⟩ ⟨false,
  238232982948350908722562922273663731873679086056920702360426955367120905938⟩ = true := by
  decide +kernel

theorem b_123_2400 : bothLoop evalE (oGrid.idx 123) (oGrid.dm 123) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 123) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6025324578175018012806106841789966620897103260656989419637450276045166404606⟩ ⟨false,
  238232982948350908722562922273663731873679086056920702360426955367120905938⟩ = true := by
  decide +kernel

theorem o_row_123 : oGrid.row evalE 123 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_123_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_123_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_123_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_123_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_123_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_123_2000).1
    (bothLoop_sound b_123_2400).1))))))

theorem n_row_123 : nGrid.row evalE 123 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_123_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_123_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_123_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_123_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_123_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_123_2000).2 (bothLoop_sound b_123_2400).2))))))

theorem b_124_0 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 124) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3313973453200510277597362148011732281864845715650498252680892564908647839668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_124_400 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 124) oGrid.kl oGrid.kr 400 400 ⟨false,
  3313973453200510277597362148011732281864845715650498252680892564908647839668⟩ ⟨false, 0⟩ ⟨false,
  5353483754876475912199209474086258057561335157319207374409904285820475826042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_124_800 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 124) oGrid.kl oGrid.kr 400 800 ⟨false,
  5353483754876475912199209474086258057561335157319207374409904285820475826042⟩ ⟨false, 0⟩ ⟨false,
  6114802113553800456930547523680894425309185488583164407996296757510480228776⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_124_1200 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 124) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6114802113553800456930547523680894425309185488583164407996296757510480228776⟩ ⟨false, 0⟩ ⟨false,
  6236712728396976208532174141281030728295298093592858785850676582072353288758⟩ ⟨false,
  2222887166214690210208146143192481104624259080561676127369570929291440180⟩ = true := by
  decide +kernel

theorem b_124_1600 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 124) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6236712728396976208532174141281030728295298093592858785850676582072353288758⟩ ⟨false,
  2222887166214690210208146143192481104624259080561676127369570929291440180⟩ ⟨false,
  6054090829656966665397002836573398821315410550437261632061363371298754928390⟩ ⟨false,
  185117126045120780318959996768978325498357005981354582475359773709819124608⟩ = true := by
  decide +kernel

theorem b_124_2000 : bothSeg evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 124) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6054090829656966665397002836573398821315410550437261632061363371298754928390⟩ ⟨false,
  185117126045120780318959996768978325498357005981354582475359773709819124608⟩ ⟨false,
  6001892992608475702645184523752277797283321844967472439396082265435395779834⟩ ⟨false,
  238052780386220573635741896300493106580823332352160595379253124501005348184⟩ = true := by
  decide +kernel

theorem b_124_2400 : bothLoop evalE (oGrid.idx 124) (oGrid.dm 124) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 124) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  6001892992608475702645184523752277797283321844967472439396082265435395779834⟩ ⟨false,
  238052780386220573635741896300493106580823332352160595379253124501005348184⟩ = true := by
  decide +kernel

theorem o_row_124 : oGrid.row evalE 124 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_124_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_124_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_124_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_124_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_124_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_124_2000).1
    (bothLoop_sound b_124_2400).1))))))

theorem n_row_124 : nGrid.row evalE 124 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_124_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_124_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_124_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_124_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_124_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_124_2000).2 (bothLoop_sound b_124_2400).2))))))

theorem b_125_0 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 125) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3301626914686963603166041222713661107277112596801062795500934029401900527424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_125_400 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 125) oGrid.kl oGrid.kr 400 400 ⟨false,
  3301626914686963603166041222713661107277112596801062795500934029401900527424⟩ ⟨false, 0⟩ ⟨false,
  5333684691383577559161812718190317254074590632167047302907444510228725679680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_125_800 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 125) oGrid.kl oGrid.kr 400 800 ⟨false,
  5333684691383577559161812718190317254074590632167047302907444510228725679680⟩ ⟨false, 0⟩ ⟨false,
  6092036287384924689293384859974344138289114891762018380453246926083094546566⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_125_1200 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 125) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6092036287384924689293384859974344138289114891762018380453246926083094546566⟩ ⟨false, 0⟩ ⟨false,
  6213015606689958533023381046610498493575055086722566397310800438601999975280⟩ ⟨false,
  2371479566864890905508779899922978969474879815308742483461158774425474804⟩ = true := by
  decide +kernel

theorem b_125_1600 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 125) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6213015606689958533023381046610498493575055086722566397310800438601999975280⟩ ⟨false,
  2371479566864890905508779899922978969474879815308742483461158774425474804⟩ ⟨false,
  6030416045203434877475198744347675727162715609748840385115894308960428750288⟩ ⟨false,
  185244206639291804801517792793602628987310239273730014350475992883505325590⟩ = true := by
  decide +kernel

theorem b_125_2000 : bothSeg evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 125) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6030416045203434877475198744347675727162715609748840385115894308960428750288⟩ ⟨false,
  185244206639291804801517792793602628987310239273730014350475992883505325590⟩ ⟨false,
  5978526084812447083017448333207762024610151626059316532392639378915354699226⟩ ⟨false,
  237873604881863754482839873161249827825517462996812982306132270573374698724⟩ = true := by
  decide +kernel

theorem b_125_2400 : bothLoop evalE (oGrid.idx 125) (oGrid.dm 125) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 125) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5978526084812447083017448333207762024610151626059316532392639378915354699226⟩ ⟨false,
  237873604881863754482839873161249827825517462996812982306132270573374698724⟩ = true := by
  decide +kernel

theorem o_row_125 : oGrid.row evalE 125 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_125_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_125_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_125_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_125_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_125_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_125_2000).1
    (bothLoop_sound b_125_2400).1))))))

theorem n_row_125 : nGrid.row evalE 125 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_125_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_125_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_125_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_125_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_125_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_125_2000).2 (bothLoop_sound b_125_2400).2))))))

theorem b_126_0 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 126) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3289317308581424701487516497120419244364429681246044730116175385300279117918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_126_400 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 126) oGrid.kl oGrid.kr 400 400 ⟨false,
  3289317308581424701487516497120419244364429681246044730116175385300279117918⟩ ⟨false, 0⟩ ⟨false,
  5313941796093787313534440129920381926655843822215146444473285431133875343458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_126_800 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 126) oGrid.kl oGrid.kr 400 800 ⟨false,
  5313941796093787313534440129920381926655843822215146444473285431133875343458⟩ ⟨false, 0⟩ ⟨false,
  6069333022326481416939318337721849543944481233863386540067348503163103789020⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_126_1200 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 126) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6069333022326481416939318337721849543944481233863386540067348503163103789020⟩ ⟨false, 0⟩ ⟨false,
  6189377880726015278721460554383064992347857645678763033494186316089414473570⟩ ⟨false,
  2525716545544937199915800852188513223682992569536221760222502682345698240⟩ = true := by
  decide +kernel

theorem b_126_1600 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 126) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6189377880726015278721460554383064992347857645678763033494186316089414473570⟩ ⟨false,
  2525716545544937199915800852188513223682992569536221760222502682345698240⟩ ⟨false,
  6006807696898836147704587931785854666549214620097216800452862921063445184930⟩ ⟨false,
  185369865018134354175555304381779031433598971571191950160728684424093609630⟩ = true := by
  decide +kernel

theorem b_126_2000 : bothSeg evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 126) oGrid.kl oGrid.kr 400 2000 ⟨false,
  6006807696898836147704587931785854666549214620097216800452862921063445184930⟩ ⟨false,
  185369865018134354175555304381779031433598971571191950160728684424093609630⟩ ⟨false,
  5955223649849135810624885724579331767064596021056877766950973514021653308352⟩ ⟨false,
  237694912216028079351270180625332364243254437779723647693921749811479724900⟩ = true := by
  decide +kernel

theorem b_126_2400 : bothLoop evalE (oGrid.idx 126) (oGrid.dm 126) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 126) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5955223649849135810624885724579331767064596021056877766950973514021653308352⟩ ⟨false,
  237694912216028079351270180625332364243254437779723647693921749811479724900⟩ = true := by
  decide +kernel

theorem o_row_126 : oGrid.row evalE 126 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_126_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_126_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_126_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_126_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_126_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_126_2000).1
    (bothLoop_sound b_126_2400).1))))))

theorem n_row_126 : nGrid.row evalE 126 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_126_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_126_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_126_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_126_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_126_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_126_2000).2 (bothLoop_sound b_126_2400).2))))))

theorem b_127_0 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 127) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3277044520699037310889152553960018161237062470425096268975187822283561487604⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_127_400 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 127) oGrid.kl oGrid.kr 400 400 ⟨false,
  3277044520699037310889152553960018161237062470425096268975187822283561487604⟩ ⟨false, 0⟩ ⟨false,
  5294254928587858813853631624253197290408414014528059977248017417760755864066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_127_800 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 127) oGrid.kl oGrid.kr 400 800 ⟨false,
  5294254928587858813853631624253197290408414014528059977248017417760755864066⟩ ⟨false, 0⟩ ⟨false,
  6046692192380529116582961543795019013852588786804992072622343873404745152862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_127_1200 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 127) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6046692192380529116582961543795019013852588786804992072622343873404745152862⟩ ⟨false, 0⟩ ⟨false,
  6165799402789584008085609673391035752296140879494607882211143192340884651812⟩ ⟨false,
  2685627102087817487412842483254266284387570702435287585864312287804418496⟩ = true := by
  decide +kernel

theorem b_127_1600 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 127) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6165799402789584008085609673391035752296140879494607882211143192340884651812⟩ ⟨false,
  2685627102087817487412842483254266284387570702435287585864312287804418496⟩ ⟨false,
  5983265399625620653333511718220855267323450858760144308503362989159931249036⟩ ⟨false,
  185494199847718339504296169558666585123971632238748989511629422483315301742⟩ = true := by
  decide +kernel

theorem b_127_2000 : bothSeg evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 127) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5983265399625620653333511718220855267323450858760144308503362989159931249036⟩ ⟨false,
  185494199847718339504296169558666585123971632238748989511629422483315301742⟩ ⟨false,
  5931985352501724321740534520099106612202073295554997866610477583024361317524⟩ ⟨false,
  237516841049586138691620865750163443880498952044244634052367415405901103780⟩ = true := by
  decide +kernel

theorem b_127_2400 : bothLoop evalE (oGrid.idx 127) (oGrid.dm 127) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 127) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5931985352501724321740534520099106612202073295554997866610477583024361317524⟩ ⟨false,
  237516841049586138691620865750163443880498952044244634052367415405901103780⟩ = true := by
  decide +kernel

theorem o_row_127 : oGrid.row evalE 127 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_127_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_127_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_127_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_127_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_127_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_127_2000).1
    (bothLoop_sound b_127_2400).1))))))

theorem n_row_127 : nGrid.row evalE 127 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_127_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_127_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_127_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_127_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_127_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_127_2000).2 (bothLoop_sound b_127_2400).2))))))

theorem b_128_0 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 128) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3264808432328414738772174618883146385080155744863028935907058866945949300240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_128_400 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 128) oGrid.kl oGrid.kr 400 400 ⟨false,
  3264808432328414738772174618883146385080155744863028935907058866945949300240⟩ ⟨false, 0⟩ ⟨false,
  5274623946923079126372059936256335990008117095017765724629186103466924916836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_128_800 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 128) oGrid.kl oGrid.kr 400 800 ⟨false,
  5274623946923079126372059936256335990008117095017765724629186103466924916836⟩ ⟨false, 0⟩ ⟨false,
  6024113702456009539217304529065424433395989328156278116635016311393292329426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_128_1200 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 128) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6024113702456009539217304529065424433395989328156278116635016311393292329426⟩ ⟨false, 0⟩ ⟨false,
  6142279971536268114373252552947337999653699931425790044670238192169634076478⟩ ⟨false,
  2851342359699236358992729458458326617774341107013189777178483126426450688⟩ = true := by
  decide +kernel

theorem b_128_1600 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 128) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6142279971536268114373252552947337999653699931425790044670238192169634076478⟩ ⟨false,
  2851342359699236358992729458458326617774341107013189777178483126426450688⟩ ⟨false,
  5959789184448029810850170241268926056141789444864231955793073928472315446426⟩ ⟨false,
  185617376156175504438742592622368074776509136713449635924889013547549324268⟩ = true := by
  decide +kernel

theorem b_128_2000 : bothSeg evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 128) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5959789184448029810850170241268926056141789444864231955793073928472315446426⟩ ⟨false,
  185617376156175504438742592622368074776509136713449635924889013547549324268⟩ ⟨false,
  5908811227579950942258245921095638799845285700382176229972849897851759965466⟩ ⟨false,
  237339495300373964236726240133314176660330820639334157355375298252546081414⟩ = true := by
  decide +kernel

theorem b_128_2400 : bothLoop evalE (oGrid.idx 128) (oGrid.dm 128) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 128) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5908811227579950942258245921095638799845285700382176229972849897851759965466⟩ ⟨false,
  237339495300373964236726240133314176660330820639334157355375298252546081414⟩ = true := by
  decide +kernel

theorem o_row_128 : oGrid.row evalE 128 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_128_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_128_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_128_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_128_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_128_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_128_2000).1
    (bothLoop_sound b_128_2400).1))))))

theorem n_row_128 : nGrid.row evalE 128 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_128_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_128_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_128_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_128_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_128_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_128_2000).2 (bothLoop_sound b_128_2400).2))))))

theorem b_129_0 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 129) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3252608967742427812692749993457604953810163050574692525106177248815221277526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_129_400 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 129) oGrid.kl oGrid.kr 400 400 ⟨false,
  3252608967742427812692749993457604953810163050574692525106177248815221277526⟩ ⟨false, 0⟩ ⟨false,
  5255048696500537235777533818334899407640206648983328336524306943153924921234⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_129_800 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 129) oGrid.kl oGrid.kr 400 800 ⟨false,
  5255048696500537235777533818334899407640206648983328336524306943153924921234⟩ ⟨false, 0⟩ ⟨false,
  6001597338877034006665454009611290097674308075359365040882047884703418958984⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_129_1200 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 129) oGrid.kl oGrid.kr 400 1200 ⟨false,
  6001597338877034006665454009611290097674308075359365040882047884703418958984⟩ ⟨false, 0⟩ ⟨false,
  6118819429439285698180869768515462591525860282131283282683818048215298052106⟩ ⟨false,
  3022777890516738678314447100341281914771565094820996822473555487412038708⟩ = true := by
  decide +kernel

theorem b_129_1600 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 129) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6118819429439285698180869768515462591525860282131283282683818048215298052106⟩ ⟨false,
  3022777890516738678314447100341281914771565094820996822473555487412038708⟩ ⟨false,
  5936379005324850287567588045002687385212111921984265396562987958715109120968⟩ ⟨false,
  185739153712847030664222440249511493700352524764576950314085518857398061152⟩ = true := by
  decide +kernel

theorem b_129_2000 : bothSeg evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 129) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5936379005324850287567588045002687385212111921984265396562987958715109120968⟩ ⟨false,
  185739153712847030664222440249511493700352524764576950314085518857398061152⟩ ⟨false,
  5885701253824618398347560189455796700950580317813510822787420953832904221604⟩ ⟨false,
  237162631520053203926990335333986229240383622405720330617142558884178182406⟩ = true := by
  decide +kernel

theorem b_129_2400 : bothLoop evalE (oGrid.idx 129) (oGrid.dm 129) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 129) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5885701253824618398347560189455796700950580317813510822787420953832904221604⟩ ⟨false,
  237162631520053203926990335333986229240383622405720330617142558884178182406⟩ = true := by
  decide +kernel

theorem o_row_129 : oGrid.row evalE 129 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_129_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_129_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_129_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_129_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_129_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_129_2000).1
    (bothLoop_sound b_129_2400).1))))))

theorem n_row_129 : nGrid.row evalE 129 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_129_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_129_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_129_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_129_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_129_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_129_2000).2 (bothLoop_sound b_129_2400).2))))))

theorem b_130_0 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 130) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3240446064389243340925649669848697428115264255467117594832367133454108742572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_130_400 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 130) oGrid.kl oGrid.kr 400 400 ⟨false,
  3240446064389243340925649669848697428115264255467117594832367133454108742572⟩ ⟨false, 0⟩ ⟨false,
  5235529175699948497723697433905391648034431318065747722891392998980087708080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_130_800 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 130) oGrid.kl oGrid.kr 400 800 ⟨false,
  5235529175699948497723697433905391648034431318065747722891392998980087708080⟩ ⟨false, 0⟩ ⟨false,
  5979143108576224791116564460325762195850946136358963228391746871846635241282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_130_1200 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 130) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5979143108576224791116564460325762195850946136358963228391746871846635241282⟩ ⟨false, 0⟩ ⟨false,
  6095417717155047829790452993178897033369088181647581814956886553438968221130⟩ ⟨false,
  3200001988468828045515833067440514651868146876625343247876531835402166640⟩ = true := by
  decide +kernel

theorem b_130_1600 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 130) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6095417717155047829790452993178897033369088181647581814956886553438968221130⟩ ⟨false,
  3200001988468828045515833067440514651868146876625343247876531835402166640⟩ ⟨false,
  5913034577360187278603977116634488113941165301356556079582477224952935155386⟩ ⟨false,
  185860141003623964638256002933195814972782766254168441987095856933385974118⟩ = true := by
  decide +kernel

theorem b_130_2000 : bothSeg evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 130) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5913034577360187278603977116634488113941165301356556079582477224952935155386⟩ ⟨false,
  185860141003623964638256002933195814972782766254168441987095856933385974118⟩ ⟨false,
  5862655165598050350989534657391056830748939029378751489700186516740235021682⟩ ⟨false,
  236986939031713552925310093401986724705810431697455267608879277988253464892⟩ = true := by
  decide +kernel

theorem b_130_2400 : bothLoop evalE (oGrid.idx 130) (oGrid.dm 130) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 130) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5862655165598050350989534657391056830748939029378751489700186516740235021682⟩ ⟨false,
  236986939031713552925310093401986724705810431697455267608879277988253464892⟩ = true := by
  decide +kernel

theorem o_row_130 : oGrid.row evalE 130 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_130_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_130_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_130_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_130_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_130_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_130_2000).1
    (bothLoop_sound b_130_2400).1))))))

theorem n_row_130 : nGrid.row evalE 130 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_130_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_130_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_130_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_130_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_130_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_130_2000).2 (bothLoop_sound b_130_2400).2))))))

theorem b_131_0 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 131) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3228319571694747635064585576526756240376691496129166662991292571474365955852⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_131_400 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 131) oGrid.kl oGrid.kr 400 400 ⟨false,
  3228319571694747635064585576526756240376691496129166662991292571474365955852⟩ ⟨false, 0⟩ ⟨false,
  5216065105288817213076585956978437120352656290018918111065335905991994305276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_131_800 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 131) oGrid.kl oGrid.kr 400 800 ⟨false,
  5216065105288817213076585956978437120352656290018918111065335905991994305276⟩ ⟨false, 0⟩ ⟨false,
  5956750768055295377076015546148719080443173594198819667720943247237674096614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_131_1200 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 131) oGrid.kl oGrid.kr 400 1200 ⟨false,
  5956750768055295377076015546148719080443173594198819667720943247237674096614⟩ ⟨false, 0⟩ ⟨false,
  6072074603600208903113858082959536046636670604577261402817035647523512535858⟩ ⟨false,
  3383046349344435053848213727772935374649414492261357147833230488489381314⟩ = true := by
  decide +kernel

theorem b_131_1600 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 131) oGrid.kl oGrid.kr 400 1600 ⟨false,
  6072074603600208903113858082959536046636670604577261402817035647523512535858⟩ ⟨false,
  3383046349344435053848213727772935374649414492261357147833230488489381314⟩ ⟨false,
  5889755845207884587920286322382778205276779786185330656724132124582979397154⟩ ⟨false,
  185979510734242069108318446266541753664898740090581526457864041286551576796⟩ = true := by
  decide +kernel

theorem b_131_2000 : bothSeg evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 131) oGrid.kl oGrid.kr 400 2000 ⟨false,
  5889755845207884587920286322382778205276779786185330656724132124582979397154⟩ ⟨false,
  185979510734242069108318446266541753664898740090581526457864041286551576796⟩ ⟨false,
  5839672924514256975605536277448716893621797972793316525283522397152382680454⟩ ⟨false,
  236811265523022468187618858497825557586837364104412280931173527580749440120⟩ = true := by
  decide +kernel

theorem b_131_2400 : bothLoop evalE (oGrid.idx 131) (oGrid.dm 131) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 131) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  5839672924514256975605536277448716893621797972793316525283522397152382680454⟩ ⟨false,
  236811265523022468187618858497825557586837364104412280931173527580749440120⟩ = true := by
  decide +kernel

theorem o_row_131 : oGrid.row evalE 131 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_131_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_131_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_131_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_131_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_131_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_131_2000).1
    (bothLoop_sound b_131_2400).1))))))

theorem n_row_131 : nGrid.row evalE 131 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_131_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_131_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_131_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_131_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_131_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_131_2000).2 (bothLoop_sound b_131_2400).2))))))

end SandierSerfaty.CertData.Box
