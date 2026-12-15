/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 204–215

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_204_0 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 204) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2435243910522042221544213166455951558156863768207640431214720623625299283664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_204_400 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 204) oGrid.kl oGrid.kr 400 400 ⟨false,
  2435243910522042221544213166455951558156863768207640431214720623625299283664⟩ ⟨false, 0⟩ ⟨false,
  3936746120533982517359199198974228189176875336635017853277943487784055819484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_204_800 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 204) oGrid.kl oGrid.kr 400 800 ⟨false,
  3936746120533982517359199198974228189176875336635017853277943487784055819484⟩ ⟨false, 0⟩ ⟨false,
  4480878028408546985807038916085318644012791936212682329434158589010047291906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_204_1200 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 204) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4480878028408546985807038916085318644012791936212682329434158589010047291906⟩ ⟨false, 0⟩ ⟨false,
  4523758486737378388633945692125929876477773478650952169216247063268607112188⟩ ⟨false,
  26685007805458090310377419632286551172874752617617296992966821036088648136⟩ = true := by
  decide +kernel

theorem b_204_1600 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 204) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4523758486737378388633945692125929876477773478650952169216247063268607112188⟩ ⟨false,
  26685007805458090310377419632286551172874752617617296992966821036088648136⟩ ⟨false,
  4359097834749256886848736229586248156047013444858574154020995371006380216844⟩ ⟨false,
  191683240389311819946873840101621193351582543264357579121821901813739187424⟩ = true := by
  decide +kernel

theorem b_204_2000 : bothSeg evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 204) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4359097834749256886848736229586248156047013444858574154020995371006380216844⟩ ⟨false,
  191683240389311819946873840101621193351582543264357579121821901813739187424⟩ ⟨false,
  4327435691779875658422467839210213190228238983242572951225431575369842605060⟩ ⟨false,
  224221021708690622697375258754723849703701316131763918738359785405563528628⟩ = true := by
  decide +kernel

theorem b_204_2400 : bothLoop evalE (oGrid.idx 204) (oGrid.dm 204) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 204) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4327435691779875658422467839210213190228238983242572951225431575369842605060⟩ ⟨false,
  224221021708690622697375258754723849703701316131763918738359785405563528628⟩ = true := by
  decide +kernel

theorem o_row_204 : oGrid.row evalE 204 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_204_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_204_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_204_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_204_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_204_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_204_2000).1
    (bothLoop_sound b_204_2400).1))))))

theorem n_row_204 : nGrid.row evalE 204 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_204_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_204_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_204_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_204_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_204_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_204_2000).2 (bothLoop_sound b_204_2400).2))))))

theorem b_205_0 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 205) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2425561290966143888302472587670328311646214142694060957516526373873282208188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_205_400 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 205) oGrid.kl oGrid.kr 400 400 ⟨false,
  2425561290966143888302472587670328311646214142694060957516526373873282208188⟩ ⟨false, 0⟩ ⟨false,
  3921050364181301002258959558613526033465812028569243403556462099450069943214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_205_800 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 205) oGrid.kl oGrid.kr 400 800 ⟨false,
  3921050364181301002258959558613526033465812028569243403556462099450069943214⟩ ⟨false, 0⟩ ⟨false,
  4462723236384362690291969960658579877023342470103550593521562364590966242940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_205_1200 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 205) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4462723236384362690291969960658579877023342470103550593521562364590966242940⟩ ⟨false, 0⟩ ⟨false,
  4504715058214850329518024383017011981283321159855328511197604575684342221126⟩ ⟨false,
  26995252789576740719324676455674121453328572656966385002937728398163888254⟩ = true := by
  decide +kernel

theorem b_205_1600 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 205) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4504715058214850329518024383017011981283321159855328511197604575684342221126⟩ ⟨false,
  26995252789576740719324676455674121453328572656966385002937728398163888254⟩ ⟨false,
  4340325092210206645304352070921770000108435763879987169029335903865434356238⟩ ⟨false,
  191723901610556932039651905793811914638204943852574597312654717358672309270⟩ = true := by
  decide +kernel

theorem b_205_2000 : bothSeg evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 205) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4340325092210206645304352070921770000108435763879987169029335903865434356238⟩ ⟨false,
  191723901610556932039651905793811914638204943852574597312654717358672309270⟩ ⟨false,
  4308897088612889541871410301623058974997880104967044690099479892249816967128⟩ ⟨false,
  224029480606038593624291007756242325716517039861563161724112584210443784496⟩ = true := by
  decide +kernel

theorem b_205_2400 : bothLoop evalE (oGrid.idx 205) (oGrid.dm 205) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 205) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4308897088612889541871410301623058974997880104967044690099479892249816967128⟩ ⟨false,
  224029480606038593624291007756242325716517039861563161724112584210443784496⟩ = true := by
  decide +kernel

theorem o_row_205 : oGrid.row evalE 205 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_205_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_205_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_205_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_205_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_205_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_205_2000).1
    (bothLoop_sound b_205_2400).1))))))

theorem n_row_205 : nGrid.row evalE 205 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_205_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_205_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_205_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_205_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_205_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_205_2000).2 (bothLoop_sound b_205_2400).2))))))

theorem b_206_0 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 206) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2415908552203118148151080753957334190850428412750457096612977565405245690688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_206_400 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 206) oGrid.kl oGrid.kr 400 400 ⟨false,
  2415908552203118148151080753957334190850428412750457096612977565405245690688⟩ ⟨false, 0⟩ ⟨false,
  3905401206690003949309658888773310756665819474770818592867484231898066495818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_206_800 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 206) oGrid.kl oGrid.kr 400 800 ⟨false,
  3905401206690003949309658888773310756665819474770818592867484231898066495818⟩ ⟨false, 0⟩ ⟨false,
  4444621269831432474233568007892153989616832601402423015170393195441307171958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_206_1200 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 206) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4444621269831432474233568007892153989616832601402423015170393195441307171958⟩ ⟨false, 0⟩ ⟨false,
  4485731793302934835298428429159997667780018671852972717668231350186347617720⟩ ⟨false,
  27300727553477725121839659106142793945936171877854692230147604031622502532⟩ = true := by
  decide +kernel

theorem b_206_1600 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 206) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4485731793302934835298428429159997667780018671852972717668231350186347617720⟩ ⟨false,
  27300727553477725121839659106142793945936171877854692230147604031622502532⟩ ⟨false,
  4321608664562757587985222745508849141316622883253082815502583122977504870570⟩ ⟨false,
  191763576206790066676472649535653064436792078136104829537364203512098940998⟩ = true := by
  decide +kernel

theorem b_206_2000 : bothSeg evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 206) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4321608664562757587985222745508849141316622883253082815502583122977504870570⟩ ⟨false,
  191763576206790066676472649535653064436792078136104829537364203512098940998⟩ ⟨false,
  4290414924590438466728549929998026702555309774505666059307643818009994520522⟩ ⟨false,
  223836675620708854975933168299205430739134579175463747601514423044936571404⟩ = true := by
  decide +kernel

theorem b_206_2400 : bothLoop evalE (oGrid.idx 206) (oGrid.dm 206) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 206) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4290414924590438466728549929998026702555309774505666059307643818009994520522⟩ ⟨false,
  223836675620708854975933168299205430739134579175463747601514423044936571404⟩ = true := by
  decide +kernel

theorem o_row_206 : oGrid.row evalE 206 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_206_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_206_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_206_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_206_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_206_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_206_2000).1
    (bothLoop_sound b_206_2400).1))))))

theorem n_row_206 : nGrid.row evalE 206 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_206_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_206_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_206_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_206_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_206_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_206_2000).2 (bothLoop_sound b_206_2400).2))))))

theorem b_207_0 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 207) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2406285561329100524798061593081263347194052722323921648634286621742032866768⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_207_400 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 207) oGrid.kl oGrid.kr 400 400 ⟨false,
  2406285561329100524798061593081263347194052722323921648634286621742032866768⟩ ⟨false, 0⟩ ⟨false,
  3889798494523549841606827315281473808547740407350816487533396675916979453794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_207_800 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 207) oGrid.kl oGrid.kr 400 800 ⟨false,
  3889798494523549841606827315281473808547740407350816487533396675916979453794⟩ ⟨false, 0⟩ ⟨false,
  4426571961465254033560067532008738520250841164415598663113959103325972630506⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_207_1200 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 207) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4426571961465254033560067532008738520250841164415598663113959103325972630506⟩ ⟨false, 0⟩ ⟨false,
  4466808630289979548346003294263702748415946356246879973719504503106423118440⟩ ⟨false,
  27601320858469439582421554499850864025306306702513748684494248996265707600⟩ = true := by
  decide +kernel

theorem b_207_1600 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 207) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4466808630289979548346003294263702748415946356246879973719504503106423118440⟩ ⟨false,
  27601320858469439582421554499850864025306306702513748684494248996265707600⟩ ⟨false,
  4302948474627993881410473867852965193755786962194204716145503446165098762872⟩ ⟨false,
  191802228550882971515861589877795381249938653460631905120141758958695309828⟩ = true := by
  decide +kernel

theorem b_207_2000 : bothSeg evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 207) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4302948474627993881410473867852965193755786962194204716145503446165098762872⟩ ⟨false,
  191802228550882971515861589877795381249938653460631905120141758958695309828⟩ ⟨false,
  4271989157920367336183203222588128794092581377844993726582503325851308190884⟩ ⟨false,
  223642892980706091045557836598683292763148511001105265998799378726987189792⟩ = true := by
  decide +kernel

theorem b_207_2400 : bothLoop evalE (oGrid.idx 207) (oGrid.dm 207) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 207) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4271989157920367336183203222588128794092581377844993726582503325851308190884⟩ ⟨false,
  223642892980706091045557836598683292763148511001105265998799378726987189792⟩ = true := by
  decide +kernel

theorem o_row_207 : oGrid.row evalE 207 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_207_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_207_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_207_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_207_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_207_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_207_2000).1
    (bothLoop_sound b_207_2400).1))))))

theorem n_row_207 : nGrid.row evalE 207 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_207_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_207_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_207_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_207_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_207_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_207_2000).2 (bothLoop_sound b_207_2400).2))))))

theorem b_208_0 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 208) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2396692273049349152730921760126715821624387453012827790056900023071318743934⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_208_400 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 208) oGrid.kl oGrid.kr 400 400 ⟨false,
  2396692273049349152730921760126715821624387453012827790056900023071318743934⟩ ⟨false, 0⟩ ⟨false,
  3874242200946116717635352546827477297884427835371779688115627216550398355702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_208_800 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 208) oGrid.kl oGrid.kr 400 800 ⟨false,
  3874242200946116717635352546827477297884427835371779688115627216550398355702⟩ ⟨false, 0⟩ ⟨false,
  4408575302659731296118245512519789765532431013501644795932095801888403774658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_208_1200 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 208) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4408575302659731296118245512519789765532431013501644795932095801888403774658⟩ ⟨false, 0⟩ ⟨false,
  4447945652098000696412522681392306575502048800187021946687986120356329427456⟩ ⟨false,
  27896897265658802571327966521558845091557439206284162709661131142959980242⟩ = true := by
  decide +kernel

theorem b_208_1600 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 208) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4447945652098000696412522681392306575502048800187021946687986120356329427456⟩ ⟨false,
  27896897265658802571327966521558845091557439206284162709661131142959980242⟩ ⟨false,
  4284344204323378704760428224389775584897379285410398448627252398186509830176⟩ ⟨false,
  191839978509176259597005516759629042816449137706672147780427221280196031564⟩ = true := by
  decide +kernel

theorem b_208_2000 : bothSeg evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 208) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4284344204323378704760428224389775584897379285410398448627252398186509830176⟩ ⟨false,
  191839978509176259597005516759629042816449137706672147780427221280196031564⟩ ⟨false,
  4253619484146991194838564286433584374133105765570720981576847779208195183928⟩ ⟨false,
  223447887421439580133799770170519461356372145005165638004014629818599009536⟩ = true := by
  decide +kernel

theorem b_208_2400 : bothLoop evalE (oGrid.idx 208) (oGrid.dm 208) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 208) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4253619484146991194838564286433584374133105765570720981576847779208195183928⟩ ⟨false,
  223447887421439580133799770170519461356372145005165638004014629818599009536⟩ = true := by
  decide +kernel

theorem o_row_208 : oGrid.row evalE 208 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_208_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_208_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_208_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_208_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_208_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_208_2000).1
    (bothLoop_sound b_208_2400).1))))))

theorem n_row_208 : nGrid.row evalE 208 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_208_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_208_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_208_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_208_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_208_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_208_2000).2 (bothLoop_sound b_208_2400).2))))))

theorem b_209_0 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 209) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2387128606920038825827626523151459216131386033074929888879088435903183950462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_209_400 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 209) oGrid.kl oGrid.kr 400 400 ⟨false,
  2387128606920038825827626523151459216131386033074929888879088435903183950462⟩ ⟨false, 0⟩ ⟨false,
  3858732131608998110662586710249775486475765044281752250563005266405103905624⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_209_800 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 209) oGrid.kl oGrid.kr 400 800 ⟨false,
  3858732131608998110662586710249775486475765044281752250563005266405103905624⟩ ⟨false, 0⟩ ⟨false,
  4390631087734540643777153061480853486929701314528096803049624253733698866558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_209_1200 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 209) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4390631087734540643777153061480853486929701314528096803049624253733698866558⟩ ⟨false, 0⟩ ⟨false,
  4429142846563583815352497174346246280077735413613714512470276248599314423610⟩ ⟨false,
  28187306453100607823713864719402277925022357249435498433273638090266060570⟩ = true := by
  decide +kernel

theorem b_209_1600 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 209) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4429142846563583815352497174346246280077735413613714512470276248599314423610⟩ ⟨false,
  28187306453100607823713864719402277925022357249435498433273638090266060570⟩ ⟨false,
  4265795998056509206093306411689823704143507247601654488625399006751141189246⟩ ⟨false,
  191876673368829385734047287742081617532888323348260908445465170887003997518⟩ = true := by
  decide +kernel

theorem b_209_2000 : bothSeg evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 209) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4265795998056509206093306411689823704143507247601654488625399006751141189246⟩ ⟨false,
  191876673368829385734047287742081617532888323348260908445465170887003997518⟩ ⟨false,
  4235306059136731306269876094693796210783306721717364051469061679438546030736⟩ ⟨false,
  223251767002983937185774997504045221302257717929888679244418001742576537664⟩ = true := by
  decide +kernel

theorem b_209_2400 : bothLoop evalE (oGrid.idx 209) (oGrid.dm 209) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 209) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4235306059136731306269876094693796210783306721717364051469061679438546030736⟩ ⟨false,
  223251767002983937185774997504045221302257717929888679244418001742576537664⟩ = true := by
  decide +kernel

theorem o_row_209 : oGrid.row evalE 209 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_209_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_209_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_209_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_209_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_209_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_209_2000).1
    (bothLoop_sound b_209_2400).1))))))

theorem n_row_209 : nGrid.row evalE 209 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_209_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_209_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_209_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_209_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_209_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_209_2000).2 (bothLoop_sound b_209_2400).2))))))

theorem b_210_0 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 210) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2377594508222851391911928999442252894947057406494222734585316535056788775774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_210_400 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 210) oGrid.kl oGrid.kr 400 400 ⟨false,
  2377594508222851391911928999442252894947057406494222734585316535056788775774⟩ ⟨false, 0⟩ ⟨false,
  3843268258007620070780002551862174432225351264493667710582622504815578407294⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_210_800 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 210) oGrid.kl oGrid.kr 400 800 ⟨false,
  3843268258007620070780002551862174432225351264493667710582622504815578407294⟩ ⟨false, 0⟩ ⟨false,
  4372739281333818375813168399388583342829730031330468421486560919819634043228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_210_1200 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 210) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4372739281333818375813168399388583342829730031330468421486560919819634043228⟩ ⟨false, 0⟩ ⟨false,
  4410400342120682938064167946290000281472512388060246388924940786438431488822⟩ ⟨false,
  28472393283142753781542000101364713228682475380500770439975306357950477406⟩ = true := by
  decide +kernel

theorem b_210_1600 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 210) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4410400342120682938064167946290000281472512388060246388924940786438431488822⟩ ⟨false,
  28472393283142753781542000101364713228682475380500770439975306357950477406⟩ ⟨false,
  4247303663062046044605537112533269950383773124019350562604929891988973706790⟩ ⟨false,
  191912450191676593937497992833369248505859961019591243420715988570590757512⟩ = true := by
  decide +kernel

theorem b_210_2000 : bothSeg evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 210) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4247303663062046044605537112533269950383773124019350562604929891988973706790⟩ ⟨false,
  191912450191676593937497992833369248505859961019591243420715988570590757512⟩ ⟨false,
  4217048689404994484227718560237314410781643449086273627894997362417034856528⟩ ⟨false,
  223054461238006525267118479912517656833504627858974408126400197528303535894⟩ = true := by
  decide +kernel

theorem b_210_2400 : bothLoop evalE (oGrid.idx 210) (oGrid.dm 210) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 210) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4217048689404994484227718560237314410781643449086273627894997362417034856528⟩ ⟨false,
  223054461238006525267118479912517656833504627858974408126400197528303535894⟩ = true := by
  decide +kernel

theorem o_row_210 : oGrid.row evalE 210 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_210_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_210_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_210_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_210_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_210_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_210_2000).1
    (bothLoop_sound b_210_2400).1))))))

theorem n_row_210 : nGrid.row evalE 210 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_210_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_210_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_210_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_210_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_210_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_210_2000).2 (bothLoop_sound b_210_2400).2))))))

theorem b_211_0 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 211) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2368089898266406779355721402637472726409607757694178961554331074184936320520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_211_400 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 211) oGrid.kl oGrid.kr 400 400 ⟨false,
  2368089898266406779355721402637472726409607757694178961554331074184936320520⟩ ⟨false, 0⟩ ⟨false,
  3827850441924217521740696924069522557351931195977775278661554395944178110552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_211_800 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 211) oGrid.kl oGrid.kr 400 800 ⟨false,
  3827850441924217521740696924069522557351931195977775278661554395944178110552⟩ ⟨false, 0⟩ ⟨false,
  4354899747861785185718718020321322277436877058420586159171988202963586673632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_211_1200 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 211) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4354899747861785185718718020321322277436877058420586159171988202963586673632⟩ ⟨false, 0⟩ ⟨false,
  4391718003895525089316178917781416352021134144465370183322117820994185803028⟩ ⟨false,
  28752132268128273193394935541713437468461617886187333788255956701144143344⟩ = true := by
  decide +kernel

theorem b_211_1600 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 211) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4391718003895525089316178917781416352021134144465370183322117820994185803028⟩ ⟨false,
  28752132268128273193394935541713437468461617886187333788255956701144143344⟩ ⟨false,
  4228866980127726474074262465361779321977747967603055465603817475159296080384⟩ ⟨false,
  191947252410036238041068633488538987653286430445541987780039251271513925912⟩ = true := by
  decide +kernel

theorem b_211_2000 : bothSeg evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 211) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4228866980127726474074262465361779321977747967603055465603817475159296080384⟩ ⟨false,
  191947252410036238041068633488538987653286430445541987780039251271513925912⟩ ⟨false,
  4198847201631019003125071902347474112710318405504575990311768134633015129792⟩ ⟨false,
  222855948220435835308014586749237332219207369980966218751746017826282140244⟩ = true := by
  decide +kernel

theorem b_211_2400 : bothLoop evalE (oGrid.idx 211) (oGrid.dm 211) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 211) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4198847201631019003125071902347474112710318405504575990311768134633015129792⟩ ⟨false,
  222855948220435835308014586749237332219207369980966218751746017826282140244⟩ = true := by
  decide +kernel

theorem o_row_211 : oGrid.row evalE 211 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_211_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_211_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_211_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_211_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_211_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_211_2000).1
    (bothLoop_sound b_211_2400).1))))))

theorem n_row_211 : nGrid.row evalE 211 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_211_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_211_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_211_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_211_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_211_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_211_2000).2 (bothLoop_sound b_211_2400).2))))))

theorem b_212_0 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 212) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2358614642652505254458241306997984005165874778947802295389930754565819897016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_212_400 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 212) oGrid.kl oGrid.kr 400 400 ⟨false,
  2358614642652505254458241306997984005165874778947802295389930754565819897016⟩ ⟨false, 0⟩ ⟨false,
  3812478559478006548819560454010477373265372854686731119969325747271619624980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_212_800 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 212) oGrid.kl oGrid.kr 400 800 ⟨false,
  3812478559478006548819560454010477373265372854686731119969325747271619624980⟩ ⟨false, 0⟩ ⟨false,
  4337112328354975256982768791643906198694647600553093983461517982506820383892⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_212_1200 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 212) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4337112328354975256982768791643906198694647600553093983461517982506820383892⟩ ⟨false, 0⟩ ⟨false,
  4373095912999190706821778015279186811354957081962565642024415003696765364422⟩ ⟨false,
  29026285936818628331154941913887038643653108162606943389725305203189245886⟩ = true := by
  decide +kernel

theorem b_212_1600 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 212) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4373095912999190706821778015279186811354957081962565642024415003696765364422⟩ ⟨false,
  29026285936818628331154941913887038643653108162606943389725305203189245886⟩ ⟨false,
  4210485980882540254891127712203335828040504384000426872627096397826823326102⟩ ⟨false,
  191981097299428951011294998148151260995870371972111956572248205328982930320⟩ = true := by
  decide +kernel

theorem b_212_2000 : bothSeg evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 212) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4210485980882540254891127712203335828040504384000426872627096397826823326102⟩ ⟨false,
  191981097299428951011294998148151260995870371972111956572248205328982930320⟩ ⟨false,
  4180701622892514191042513652676866911580297209498641329300548994312117253758⟩ ⟨false,
  222656384626183216156120819973818335975789889853819637618729692811900139852⟩ = true := by
  decide +kernel

theorem b_212_2400 : bothLoop evalE (oGrid.idx 212) (oGrid.dm 212) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 212) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4180701622892514191042513652676866911580297209498641329300548994312117253758⟩ ⟨false,
  222656384626183216156120819973818335975789889853819637618729692811900139852⟩ = true := by
  decide +kernel

theorem o_row_212 : oGrid.row evalE 212 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_212_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_212_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_212_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_212_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_212_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_212_2000).1
    (bothLoop_sound b_212_2400).1))))))

theorem n_row_212 : nGrid.row evalE 212 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_212_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_212_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_212_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_212_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_212_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_212_2000).2 (bothLoop_sound b_212_2400).2))))))

theorem b_213_0 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 213) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2349168720486599923244002018392381775822958868969290923638779686040830150748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_213_400 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 213) oGrid.kl oGrid.kr 400 400 ⟨false,
  2349168720486599923244002018392381775822958868969290923638779686040830150748⟩ ⟨false, 0⟩ ⟨false,
  3797152515841213118662014476530986296684078572970234924878009904504322323270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_213_800 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 213) oGrid.kl oGrid.kr 400 800 ⟨false,
  3797152515841213118662014476530986296684078572970234924878009904504322323270⟩ ⟨false, 0⟩ ⟨false,
  4319376966593526517071288447290398622434114241287827726534367979430896150804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_213_1200 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 213) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4319376966593526517071288447290398622434114241287827726534367979430896150804⟩ ⟨false, 0⟩ ⟨false,
  4354534155191868680178211974047495001759918276514872958442492783226677991722⟩ ⟨false,
  29294736434257802197697417073156785262628172635342454842455249330625492108⟩ = true := by
  decide +kernel

theorem b_213_1600 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 213) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4354534155191868680178211974047495001759918276514872958442492783226677991722⟩ ⟨false,
  29294736434257802197697417073156785262628172635342454842455249330625492108⟩ ⟨false,
  4192160461026011347339706404904238378258965266501211667405280947680214855870⟩ ⟨false,
  192014328536938319600943511416146293246914053221660268512343144326264091800⟩ = true := by
  decide +kernel

theorem b_213_2000 : bothSeg evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 213) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4192160461026011347339706404904238378258965266501211667405280947680214855870⟩ ⟨false,
  192014328536938319600943511416146293246914053221660268512343144326264091800⟩ ⟨false,
  4162611763336084172072210578725830008978276278253225079854764796999296164418⟩ ⟨false,
  222456127247458093303099145089360241757806609762876721612025807136429237202⟩ = true := by
  decide +kernel

theorem b_213_2400 : bothLoop evalE (oGrid.idx 213) (oGrid.dm 213) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 213) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4162611763336084172072210578725830008978276278253225079854764796999296164418⟩ ⟨false,
  222456127247458093303099145089360241757806609762876721612025807136429237202⟩ = true := by
  decide +kernel

theorem o_row_213 : oGrid.row evalE 213 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_213_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_213_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_213_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_213_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_213_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_213_2000).1
    (bothLoop_sound b_213_2400).1))))))

theorem n_row_213 : nGrid.row evalE 213 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_213_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_213_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_213_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_213_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_213_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_213_2000).2 (bothLoop_sound b_213_2400).2))))))

theorem b_214_0 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 214) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2339752021050081569492518431517509711916179781505480628744167139321006721354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_214_400 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 214) oGrid.kl oGrid.kr 400 400 ⟨false,
  2339752021050081569492518431517509711916179781505480628744167139321006721354⟩ ⟨false, 0⟩ ⟨false,
  3781872176891912495181182202209414345693902757938922034013964354389553011406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_214_800 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 214) oGrid.kl oGrid.kr 400 800 ⟨false,
  3781872176891912495181182202209414345693902757938922034013964354389553011406⟩ ⟨false, 0⟩ ⟨false,
  4301693505360401711150435427672843392766715189367620765634727897046510984754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_214_1200 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 214) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4301693505360401711150435427672843392766715189367620765634727897046510984754⟩ ⟨false, 0⟩ ⟨false,
  4336032612546440547424309989281660085806399454276128394610280336803264131838⟩ ⟨false,
  29557411405532488917942976604931660157567248426110499966945607215723541128⟩ = true := by
  decide +kernel

theorem b_214_1600 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 214) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4336032612546440547424309989281660085806399454276128394610280336803264131838⟩ ⟨false,
  29557411405532488917942976604931660157567248426110499966945607215723541128⟩ ⟨false,
  4173890202878243906511917201972149954259960119901896439654606691111613445192⟩ ⟨false,
  192046686971561651813472118558706396457636425608906591304687049228802934206⟩ = true := by
  decide +kernel

theorem b_214_2000 : bothSeg evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 214) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4173890202878243906511917201972149954259960119901896439654606691111613445192⟩ ⟨false,
  192046686971561651813472118558706396457636425608906591304687049228802934206⟩ ⟨false,
  4144577436125517492511899463017764995118090771809652946965121772801284423628⟩ ⟨false,
  222256720881415570974981289451848947651393804677617525340789651096431621290⟩ = true := by
  decide +kernel

theorem b_214_2400 : bothLoop evalE (oGrid.idx 214) (oGrid.dm 214) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 214) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4144577436125517492511899463017764995118090771809652946965121772801284423628⟩ ⟨false,
  222256720881415570974981289451848947651393804677617525340789651096431621290⟩ = true := by
  decide +kernel

theorem o_row_214 : oGrid.row evalE 214 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_214_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_214_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_214_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_214_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_214_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_214_2000).1
    (bothLoop_sound b_214_2400).1))))))

theorem n_row_214 : nGrid.row evalE 214 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_214_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_214_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_214_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_214_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_214_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_214_2000).2 (bothLoop_sound b_214_2400).2))))))

theorem b_215_0 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 215) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2330364458535934702834227071045515027321763007077401105052427041801258653068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_215_400 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 215) oGrid.kl oGrid.kr 400 400 ⟨false,
  2330364458535934702834227071045515027321763007077401105052427041801258653068⟩ ⟨false, 0⟩ ⟨false,
  3766637437578537412965830583071830402709721389360116331935646981900271453232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_215_800 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 215) oGrid.kl oGrid.kr 400 800 ⟨false,
  3766637437578537412965830583071830402709721389360116331935646981900271453232⟩ ⟨false, 0⟩ ⟨false,
  4284061838377636825414433987766361552969155930014477643317339690094382531558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_215_1200 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 215) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4284061838377636825414433987766361552969155930014477643317339690094382531558⟩ ⟨false, 0⟩ ⟨false,
  4317591281704562179135669297062147716002756851836914052407574524335957478204⟩ ⟨false,
  29814213152128942087954470875525337096054020460218103452864469997594368290⟩ = true := by
  decide +kernel

theorem b_215_1600 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 215) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4317591281704562179135669297062147716002756851836914052407574524335957478204⟩ ⟨false,
  29814213152128942087954470875525337096054020460218103452864469997594368290⟩ ⟨false,
  4155675371661069608428040138623395246873469426671974466257751440799602892216⟩ ⟨false,
  192077975035010443623695639465931201376243291496362009652232923174066883604⟩ = true := by
  decide +kernel

theorem b_215_2000 : bothSeg evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 215) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4155675371661069608428040138623395246873469426671974466257751440799602892216⟩ ⟨false,
  192077975035010443623695639465931201376243291496362009652232923174066883604⟩ ⟨false,
  4126598788202249546554042593526152323318011989124584462980629133418304295182⟩ ⟨false,
  222057365730917575562322075322441288521171212991233286466285590278180107666⟩ = true := by
  decide +kernel

theorem b_215_2400 : bothLoop evalE (oGrid.idx 215) (oGrid.dm 215) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 215) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4126598788202249546554042593526152323318011989124584462980629133418304295182⟩ ⟨false,
  222057365730917575562322075322441288521171212991233286466285590278180107666⟩ = true := by
  decide +kernel

theorem o_row_215 : oGrid.row evalE 215 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_215_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_215_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_215_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_215_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_215_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_215_2000).1
    (bothLoop_sound b_215_2400).1))))))

theorem n_row_215 : nGrid.row evalE 215 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_215_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_215_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_215_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_215_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_215_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_215_2000).2 (bothLoop_sound b_215_2400).2))))))

end SandierSerfaty.CertData.Box
