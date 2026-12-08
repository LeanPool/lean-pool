/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 192–203

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_192_0 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 192) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2553793131134780160328601738878767872504429338542960131215248807207378557764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_192_400 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 192) oGrid.kl oGrid.kr 400 400 ⟨false,
  2553793131134780160328601738878767872504429338542960131215248807207378557764⟩ ⟨false, 0⟩ ⟨false,
  4128769382698919638527168888011792785739743156921407730478283124979363793258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_192_800 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 192) oGrid.kl oGrid.kr 400 800 ⟨false,
  4128769382698919638527168888011792785739743156921407730478283124979363793258⟩ ⟨false, 0⟩ ⟨false,
  4702897053709775125001085797430319006147659005563769634333051439287906807376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_192_1200 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 192) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4702897053709775125001085797430319006147659005563769634333051439287906807376⟩ ⟨false, 0⟩ ⟨false,
  4756950303191255421983934982654767864001045232978116769097417700552622788044⟩ ⟨false,
  22652602549021200666585704101440944323549221291182676745603106862430242724⟩ = true := by
  decide +kernel

theorem b_192_1600 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 192) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4756950303191255421983934982654767864001045232978116769097417700552622788044⟩ ⟨false,
  22652602549021200666585704101440944323549221291182676745603106862430242724⟩ ⟨false,
  4588805495303331418890667198098917784437637514104498363751750337634834518658⟩ ⟨false,
  191124447403623045500177823525531289413685037245147223014867964145603923212⟩ = true := by
  decide +kernel

theorem b_192_2000 : bothSeg evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 192) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4588805495303331418890667198098917784437637514104498363751750337634834518658⟩ ⟨false,
  191124447403623045500177823525531289413685037245147223014867964145603923212⟩ ⟨false,
  4554337397379957834131040939996718267085822774410805968680994912285464373820⟩ ⟨false,
  226445881164569447027733565662279201400295718649952671744845476621237683006⟩ = true := by
  decide +kernel

theorem b_192_2400 : bothLoop evalE (oGrid.idx 192) (oGrid.dm 192) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 192) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4554337397379957834131040939996718267085822774410805968680994912285464373820⟩ ⟨false,
  226445881164569447027733565662279201400295718649952671744845476621237683006⟩ = true := by
  decide +kernel

theorem o_row_192 : oGrid.row evalE 192 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_192_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_192_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_192_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_192_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_192_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_192_2000).1
    (bothLoop_sound b_192_2400).1))))))

theorem n_row_192 : nGrid.row evalE 192 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_192_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_192_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_192_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_192_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_192_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_192_2000).2 (bothLoop_sound b_192_2400).2))))))

theorem b_193_0 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 193) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2543746009480478361090410441574829233838419281055536335571088127957872993126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_193_400 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 193) oGrid.kl oGrid.kr 400 400 ⟨false,
  2543746009480478361090410441574829233838419281055536335571088127957872993126⟩ ⟨false, 0⟩ ⟨false,
  4112505927789606527573136919778633673346496494722267030425060344330027360012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_193_800 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 193) oGrid.kl oGrid.kr 400 800 ⟨false,
  4112505927789606527573136919778633673346496494722267030425060344330027360012⟩ ⟨false, 0⟩ ⟨false,
  4684099513314510458273934897012196552292240187178402857953395305127859609740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_193_1200 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 193) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4684099513314510458273934897012196552292240187178402857953395305127859609740⟩ ⟨false, 0⟩ ⟨false,
  4737189573323683475134151720689055001065197866395640209375454683973439642544⟩ ⟨false,
  23006683890122488847039107948042252459054777509499281393320310088601990714⟩ = true := by
  decide +kernel

theorem b_193_1600 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 193) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4737189573323683475134151720689055001065197866395640209375454683973439642544⟩ ⟨false,
  23006683890122488847039107948042252459054777509499281393320310088601990714⟩ ⟨false,
  4569347907997774226119169954217245519984624867522929179765296233265356356404⟩ ⟨false,
  191176272582767365665768550073310223448329541066480000940881328203521031704⟩ = true := by
  decide +kernel

theorem b_193_2000 : bothSeg evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 193) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4569347907997774226119169954217245519984624867522929179765296233265356356404⟩ ⟨false,
  191176272582767365665768550073310223448329541066480000940881328203521031704⟩ ⟨false,
  4535113858803711329902144545644789754692912351077566443644534101585467712906⟩ ⟨false,
  226265511167132748643343172661526134517234741895900059291575169075787311702⟩ = true := by
  decide +kernel

theorem b_193_2400 : bothLoop evalE (oGrid.idx 193) (oGrid.dm 193) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 193) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4535113858803711329902144545644789754692912351077566443644534101585467712906⟩ ⟨false,
  226265511167132748643343172661526134517234741895900059291575169075787311702⟩ = true := by
  decide +kernel

theorem o_row_193 : oGrid.row evalE 193 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_193_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_193_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_193_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_193_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_193_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_193_2000).1
    (bothLoop_sound b_193_2400).1))))))

theorem n_row_193 : nGrid.row evalE 193 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_193_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_193_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_193_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_193_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_193_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_193_2000).2 (bothLoop_sound b_193_2400).2))))))

theorem b_194_0 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 194) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2533729709551226964746543130721812075937062187768267143063886567743341209558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_194_400 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 194) oGrid.kl oGrid.kr 400 400 ⟨false,
  2533729709551226964746543130721812075937062187768267143063886567743341209558⟩ ⟨false, 0⟩ ⟨false,
  4096290405715045206322609232694068116131518498157471447273039726629639070992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_194_800 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 194) oGrid.kl oGrid.kr 400 800 ⟨false,
  4096290405715045206322609232694068116131518498157471447273039726629639070992⟩ ⟨false, 0⟩ ⟨false,
  4665356179011567652540494184038806702551662371793220269869704184473215563074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_194_1200 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 194) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4665356179011567652540494184038806702551662371793220269869704184473215563074⟩ ⟨false, 0⟩ ⟨false,
  4717488329697840552981211289252205351258424235016765220268882147060128632344⟩ ⟨false,
  23358046010887662689349748472274261520428154060974131913203085308090130546⟩ = true := by
  decide +kernel

theorem b_194_1600 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 194) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4717488329697840552981211289252205351258424235016765220268882147060128632344⟩ ⟨false,
  23358046010887662689349748472274261520428154060974131913203085308090130546⟩ ⟨false,
  4549948066145405065419104624449004865626980793628426778251642120677975392804⟩ ⟨false,
  191227037631345426544470260357655950212583170268571092331138581232883488614⟩ = true := by
  decide +kernel

theorem b_194_2000 : bothSeg evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 194) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4549948066145405065419104624449004865626980793628426778251642120677975392804⟩ ⟨false,
  191227037631345426544470260357655950212583170268571092331138581232883488614⟩ ⟨false,
  4515947948172625069121278383044454658351177177570096364354218623014869914408⟩ ⟨false,
  226084129814387095978192846097855661419161204476049719338549620295907025656⟩ = true := by
  decide +kernel

theorem b_194_2400 : bothLoop evalE (oGrid.idx 194) (oGrid.dm 194) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 194) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4515947948172625069121278383044454658351177177570096364354218623014869914408⟩ ⟨false,
  226084129814387095978192846097855661419161204476049719338549620295907025656⟩ = true := by
  decide +kernel

theorem o_row_194 : oGrid.row evalE 194 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_194_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_194_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_194_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_194_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_194_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_194_2000).1
    (bothLoop_sound b_194_2400).1))))))

theorem n_row_194 : nGrid.row evalE 194 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_194_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_194_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_194_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_194_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_194_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_194_2000).2 (bothLoop_sound b_194_2400).2))))))

theorem b_195_0 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 195) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2523744118828531435717322238014680259642214691344414707780702372871171953822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_195_400 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 195) oGrid.kl oGrid.kr 400 400 ⟨false,
  2523744118828531435717322238014680259642214691344414707780702372871171953822⟩ ⟨false, 0⟩ ⟨false,
  4080122669274033726789804022560510462753672913236502105939362622221543403210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_195_800 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 195) oGrid.kl oGrid.kr 400 800 ⟨false,
  4080122669274033726789804022560510462753672913236502105939362622221543403210⟩ ⟨false, 0⟩ ⟨false,
  4646666908609894167413229993186268876044748912454577652279585099401964997320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_195_1200 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 195) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4646666908609894167413229993186268876044748912454577652279585099401964997320⟩ ⟨false, 0⟩ ⟨false,
  4697846543920498899023523228751981123199715894015554463571024963661632367384⟩ ⟨false,
  23706575685950748254745676154957179280575215937804937271612670602292164946⟩ = true := by
  decide +kernel

theorem b_195_1600 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 195) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4697846543920498899023523228751981123199715894015554463571024963661632367384⟩ ⟨false,
  23706575685950748254745676154957179280575215937804937271612670602292164946⟩ ⟨false,
  4530605735252189906962739966635581678914228731928314125185354559282764032502⟩ ⟨false,
  191276807115288004649377881978952572728863266318536178952272383519275770506⟩ = true := by
  decide +kernel

theorem b_195_2000 : bothSeg evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 195) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4530605735252189906962739966635581678914228731928314125185354559282764032502⟩ ⟨false,
  191276807115288004649377881978952572728863266318536178952272383519275770506⟩ ⟨false,
  4496839458770366176585386309106689221795183529731815317054291751014372696692⟩ ⟨false,
  225901957433299788023656004153698744941366262147864581809550568661046550238⟩ = true := by
  decide +kernel

theorem b_195_2400 : bothLoop evalE (oGrid.idx 195) (oGrid.dm 195) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 195) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4496839458770366176585386309106689221795183529731815317054291751014372696692⟩ ⟨false,
  225901957433299788023656004153698744941366262147864581809550568661046550238⟩ = true := by
  decide +kernel

theorem o_row_195 : oGrid.row evalE 195 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_195_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_195_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_195_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_195_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_195_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_195_2000).1
    (bothLoop_sound b_195_2400).1))))))

theorem n_row_195 : nGrid.row evalE 195 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_195_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_195_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_195_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_195_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_195_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_195_2000).2 (bothLoop_sound b_195_2400).2))))))

theorem b_196_0 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 196) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2513789213638977541376974923195662605577678280330230784924296306731730891580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_196_400 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 196) oGrid.kl oGrid.kr 400 400 ⟨false,
  2513789213638977541376974923195662605577678280330230784924296306731730891580⟩ ⟨false, 0⟩ ⟨false,
  4064002634387394140351899028294137621551669233976298835822896469144148445016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_196_800 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 196) oGrid.kl oGrid.kr 400 800 ⟨false,
  4064002634387394140351899028294137621551669233976298835822896469144148445016⟩ ⟨false, 0⟩ ⟨false,
  4628031587627283907686008023874537378331451860641060520100948663415980050808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_196_1200 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 196) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4628031587627283907686008023874537378331451860641060520100948663415980050808⟩ ⟨false, 0⟩ ⟨false,
  4678264296375977244962541721880916106246355018351033264550029307101140462932⟩ ⟨false,
  24052089255343673009774583385665814187972630904544861124051353215931897272⟩ = true := by
  decide +kernel

theorem b_196_1600 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 196) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4678264296375977244962541721880916106246355018351033264550029307101140462932⟩ ⟨false,
  24052089255343673009774583385665814187972630904544861124051353215931897272⟩ ⟨false,
  4511320937419088848499344290488871923491321769490347694261132455483464072214⟩ ⟨false,
  191325811504073447528179733266381297782448903543183118286513499066191654866⟩ = true := by
  decide +kernel

theorem b_196_2000 : bothSeg evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 196) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4511320937419088848499344290488871923491321769490347694261132455483464072214⟩ ⟨false,
  191325811504073447528179733266381297782448903543183118286513499066191654866⟩ ⟨false,
  4477788437892270563472545905517820021949483870045653684814950463769964146434⟩ ⟨false,
  225718924296425538326436300061454661047255544876234226230490501819332494954⟩ = true := by
  decide +kernel

theorem b_196_2400 : bothLoop evalE (oGrid.idx 196) (oGrid.dm 196) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 196) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4477788437892270563472545905517820021949483870045653684814950463769964146434⟩ ⟨false,
  225718924296425538326436300061454661047255544876234226230490501819332494954⟩ = true := by
  decide +kernel

theorem o_row_196 : oGrid.row evalE 196 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_196_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_196_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_196_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_196_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_196_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_196_2000).1
    (bothLoop_sound b_196_2400).1))))))

theorem n_row_196 : nGrid.row evalE 196 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_196_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_196_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_196_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_196_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_196_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_196_2000).2 (bothLoop_sound b_196_2400).2))))))

theorem b_197_0 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 197) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2503864888002356954066376037784791450090864246570771101323566581633183489538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_197_400 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 197) oGrid.kl oGrid.kr 400 400 ⟨false,
  2503864888002356954066376037784791450090864246570771101323566581633183489538⟩ ⟨false, 0⟩ ⟨false,
  4047930198330902466168340061378993879881235498140046081389721066429590663932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_197_800 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 197) oGrid.kl oGrid.kr 400 800 ⟨false,
  4047930198330902466168340061378993879881235498140046081389721066429590663932⟩ ⟨false, 0⟩ ⟨false,
  4609450137469538817064876560078044336228432594561038677359118827828538153684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_197_1200 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 197) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4609450137469538817064876560078044336228432594561038677359118827828538153684⟩ ⟨false, 0⟩ ⟨false,
  4658741706801465503302138707474944295893004762603721851919671843109213291098⟩ ⟨false,
  24394354119917811029147309868551009947600854607329186087237341668530126564⟩ = true := by
  decide +kernel

theorem b_197_1600 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 197) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4658741706801465503302138707474944295893004762603721851919671843109213291098⟩ ⟨false,
  24394354119917811029147309868551009947600854607329186087237341668530126564⟩ ⟨false,
  4492093570075228793579009858893424809412628195272980705394219552236374234436⟩ ⟨false,
  191373866137352551151521308265622440055763702882953361688500413702499312182⟩ = true := by
  decide +kernel

theorem b_197_2000 : bothSeg evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 197) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4492093570075228793579009858893424809412628195272980705394219552236374234436⟩ ⟨false,
  191373866137352551151521308265622440055763702882953361688500413702499312182⟩ ⟨false,
  4458794796149048842122909276648237213808964794358503772945618338573447186958⟩ ⟨false,
  225535229219041266568293985633869609912293794908217761572669232346362979638⟩ = true := by
  decide +kernel

theorem b_197_2400 : bothLoop evalE (oGrid.idx 197) (oGrid.dm 197) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 197) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4458794796149048842122909276648237213808964794358503772945618338573447186958⟩ ⟨false,
  225535229219041266568293985633869609912293794908217761572669232346362979638⟩ = true := by
  decide +kernel

theorem o_row_197 : oGrid.row evalE 197 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_197_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_197_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_197_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_197_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_197_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_197_2000).1
    (bothLoop_sound b_197_2400).1))))))

theorem n_row_197 : nGrid.row evalE 197 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_197_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_197_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_197_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_197_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_197_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_197_2000).2 (bothLoop_sound b_197_2400).2))))))

theorem b_198_0 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 198) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2493971041827814219253208212138342749873074320327601872351352395007062989026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_198_400 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 198) oGrid.kl oGrid.kr 400 400 ⟨false,
  2493971041827814219253208212138342749873074320327601872351352395007062989026⟩ ⟨false, 0⟩ ⟨false,
  4031905214876888500680002568236365459453823048013994882655611310146986917510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_198_800 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 198) oGrid.kl oGrid.kr 400 800 ⟨false,
  4031905214876888500680002568236365459453823048013994882655611310146986917510⟩ ⟨false, 0⟩ ⟨false,
  4590922400460993068795593160160961853827251049789683341607216705118943397180⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_198_1200 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 198) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4590922400460993068795593160160961853827251049789683341607216705118943397180⟩ ⟨false, 0⟩ ⟨false,
  4639278793752574791236722259450584514997208665335274405337340526286021792120⟩ ⟨false,
  24733212390943413546745258277213041277435887708948686217525969539075895114⟩ = true := by
  decide +kernel

theorem b_198_1600 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 198) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4639278793752574791236722259450584514997208665335274405337340526286021792120⟩ ⟨false,
  24733212390943413546745258277213041277435887708948686217525969539075895114⟩ ⟨false,
  4472923302733984284951896228047791728974531044969387555326580771631109777558⟩ ⟨false,
  191421013879124641660381636350617741555576794204023327076058176992108361532⟩ = true := by
  decide +kernel

theorem b_198_2000 : bothSeg evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 198) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4472923302733984284951896228047791728974531044969387555326580771631109777558⟩ ⟨false,
  191421013879124641660381636350617741555576794204023327076058176992108361532⟩ ⟨false,
  4439858232005154618106692838496496042048271281948330567439879851231803695600⟩ ⟨false,
  225350463392195161391874453079055062108098387758755204629613398746411763108⟩ = true := by
  decide +kernel

theorem b_198_2400 : bothLoop evalE (oGrid.idx 198) (oGrid.dm 198) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 198) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4439858232005154618106692838496496042048271281948330567439879851231803695600⟩ ⟨false,
  225350463392195161391874453079055062108098387758755204629613398746411763108⟩ = true := by
  decide +kernel

theorem o_row_198 : oGrid.row evalE 198 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_198_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_198_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_198_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_198_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_198_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_198_2000).1
    (bothLoop_sound b_198_2400).1))))))

theorem n_row_198 : nGrid.row evalE 198 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_198_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_198_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_198_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_198_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_198_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_198_2000).2 (bothLoop_sound b_198_2400).2))))))

theorem b_199_0 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 199) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2484107644533796831563847016301227103050536988710492416346867530101184576468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_199_400 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 199) oGrid.kl oGrid.kr 400 400 ⟨false,
  2484107644533796831563847016301227103050536988710492416346867530101184576468⟩ ⟨false, 0⟩ ⟨false,
  4015927633939237586256829200403206028029923986003397507503662650135252781236⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_199_800 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 199) oGrid.kl oGrid.kr 400 800 ⟨false,
  4015927633939237586256829200403206028029923986003397507503662650135252781236⟩ ⟨false, 0⟩ ⟨false,
  4572448329019788071161927953194518798598292571406550853038780226696795075220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_199_1200 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 199) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4572448329019788071161927953194518798598292571406550853038780226696795075220⟩ ⟨false, 0⟩ ⟨false,
  4619875724932030465496253942714926256507016347142963579990796018169188964372⟩ ⟨false,
  25068454091207306288678701265563051508909953993911820231639974720992162142⟩ = true := by
  decide +kernel

theorem b_199_1600 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 199) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4619875724932030465496253942714926256507016347142963579990796018169188964372⟩ ⟨false,
  25068454091207306288678701265563051508909953993911820231639974720992162142⟩ ⟨false,
  4453810350173874629290492244480505935773944022477322012344375698217165268056⟩ ⟨false,
  191467000451479219721974885811310443857614572155592602513117363396915623800⟩ = true := by
  decide +kernel

theorem b_199_2000 : bothSeg evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 199) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4453810350173874629290492244480505935773944022477322012344375698217165268056⟩ ⟨false,
  191467000451479219721974885811310443857614572155592602513117363396915623800⟩ ⟨false,
  4420978998637070061212573436634766146998299890374194489117207705594128650008⟩ ⟨false,
  225164631072410955795709247343312950180871246247055963797422232774733202220⟩ = true := by
  decide +kernel

theorem b_199_2400 : bothLoop evalE (oGrid.idx 199) (oGrid.dm 199) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 199) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4420978998637070061212573436634766146998299890374194489117207705594128650008⟩ ⟨false,
  225164631072410955795709247343312950180871246247055963797422232774733202220⟩ = true := by
  decide +kernel

theorem o_row_199 : oGrid.row evalE 199 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_199_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_199_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_199_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_199_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_199_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_199_2000).1
    (bothLoop_sound b_199_2400).1))))))

theorem n_row_199 : nGrid.row evalE 199 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_199_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_199_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_199_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_199_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_199_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_199_2000).2 (bothLoop_sound b_199_2400).2))))))

theorem b_200_0 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 200) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2474274541196278069403329567442595761127753586666388069646890956300529009950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_200_400 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 200) oGrid.kl oGrid.kr 400 400 ⟨false,
  2474274541196278069403329567442595761127753586666388069646890956300529009950⟩ ⟨false, 0⟩ ⟨false,
  3999997272529914887954720451765142841690953514838381236536685636116370633066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_200_800 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 200) oGrid.kl oGrid.kr 400 800 ⟨false,
  3999997272529914887954720451765142841690953514838381236536685636116370633066⟩ ⟨false, 0⟩ ⟨false,
  4554027724228426522847861008308093651776868190125638987712679219844384596918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_200_1200 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 200) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4554027724228426522847861008308093651776868190125638987712679219844384596918⟩ ⟨false, 0⟩ ⟨false,
  4600532400654025328611038982376303776762005907658084719884368354628135142932⟩ ⟨false,
  25399973504601681960492670296130233464008153159671393870914581979469669910⟩ = true := by
  decide +kernel

theorem b_200_1600 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 200) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4600532400654025328611038982376303776762005907658084719884368354628135142932⟩ ⟨false,
  25399973504601681960492670296130233464008153159671393870914581979469669910⟩ ⟨false,
  4434754233874406567097770084798827586116518649582893936940035558378219154982⟩ ⟨false,
  191512067108053922160879252893538445591088642860207984771488411242705941396⟩ = true := by
  decide +kernel

theorem b_200_2000 : bothSeg evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 200) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4434754233874406567097770084798827586116518649582893936940035558378219154982⟩ ⟨false,
  191512067108053922160879252893538445591088642860207984771488411242705941396⟩ ⟨false,
  4402156598984034679034290430428792801491442963854867614386654076042430494856⟩ ⟨false,
  224977873801044707631822506717241520740305026727801829987161590191930195726⟩ = true := by
  decide +kernel

theorem b_200_2400 : bothLoop evalE (oGrid.idx 200) (oGrid.dm 200) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 200) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4402156598984034679034290430428792801491442963854867614386654076042430494856⟩ ⟨false,
  224977873801044707631822506717241520740305026727801829987161590191930195726⟩ = true := by
  decide +kernel

theorem o_row_200 : oGrid.row evalE 200 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_200_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_200_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_200_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_200_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_200_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_200_2000).1
    (bothLoop_sound b_200_2400).1))))))

theorem n_row_200 : nGrid.row evalE 200 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_200_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_200_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_200_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_200_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_200_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_200_2000).2 (bothLoop_sound b_200_2400).2))))))

theorem b_201_0 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 201) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2464471687712736575935842983409447429765300845476673349603456683148099034000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_201_400 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 201) oGrid.kl oGrid.kr 400 400 ⟨false,
  2464471687712736575935842983409447429765300845476673349603456683148099034000⟩ ⟨false, 0⟩ ⟨false,
  3984114033619515005960614387076307265847945067077592018336593139671665156050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_201_800 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 201) oGrid.kl oGrid.kr 400 800 ⟨false,
  3984114033619515005960614387076307265847945067077592018336593139671665156050⟩ ⟨false, 0⟩ ⟨false,
  4535660483282684489308263785707556698866046321260213567849961594864077254162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_201_1200 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 201) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4535660483282684489308263785707556698866046321260213567849961594864077254162⟩ ⟨false, 0⟩ ⟨false,
  4581248960089610605364509640247989903446232258212434232828918207434978751988⟩ ⟨false,
  25727540711692581751595393586496143895566608467553739322428469775477885650⟩ = true := by
  decide +kernel

theorem b_201_1600 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 201) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4581248960089610605364509640247989903446232258212434232828918207434978751988⟩ ⟨false,
  25727540711692581751595393586496143895566608467553739322428469775477885650⟩ ⟨false,
  4415755063642896063980867825314073467915053265967357838334682404357887998788⟩ ⟨false,
  191556223756332259050511540391267777642866453756929712786370879530009656404⟩ = true := by
  decide +kernel

theorem b_201_2000 : bothSeg evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 201) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4415755063642896063980867825314073467915053265967357838334682404357887998788⟩ ⟨false,
  191556223756332259050511540391267777642866453756929712786370879530009656404⟩ ⟨false,
  4383391180386527484690963866620941898770258489547430184814620102194037984054⟩ ⟨false,
  224790004267227126452381801047725860078386117282744948071859743347577988114⟩ = true := by
  decide +kernel

theorem b_201_2400 : bothLoop evalE (oGrid.idx 201) (oGrid.dm 201) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 201) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4383391180386527484690963866620941898770258489547430184814620102194037984054⟩ ⟨false,
  224790004267227126452381801047725860078386117282744948071859743347577988114⟩ = true := by
  decide +kernel

theorem o_row_201 : oGrid.row evalE 201 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_201_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_201_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_201_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_201_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_201_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_201_2000).1
    (bothLoop_sound b_201_2400).1))))))

theorem n_row_201 : nGrid.row evalE 201 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_201_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_201_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_201_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_201_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_201_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_201_2000).2 (bothLoop_sound b_201_2400).2))))))

theorem b_202_0 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 202) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2454699004607640185093104101602726499441996986972332624859655027634897121522⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_202_400 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 202) oGrid.kl oGrid.kr 400 400 ⟨false,
  2454699004607640185093104101602726499441996986972332624859655027634897121522⟩ ⟨false, 0⟩ ⟨false,
  3968277809239166345400358774580415414629536675688305628883161214707886114210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_202_800 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 202) oGrid.kl oGrid.kr 400 800 ⟨false,
  3968277809239166345400358774580415414629536675688305628883161214707886114210⟩ ⟨false, 0⟩ ⟨false,
  4517346502968869066951902524082472697260671363855554880627050846433317334664⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_202_1200 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 202) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4517346502968869066951902524082472697260671363855554880627050846433317334664⟩ ⟨false, 0⟩ ⟨false,
  4562025418569534320147962576026947248679009157883375539660225800039757386620⟩ ⟨false,
  26051023437181024941093032719766168930577318709565111586582297792477409824⟩ = true := by
  decide +kernel

theorem b_202_1600 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 202) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4562025418569534320147962576026947248679009157883375539660225800039757386620⟩ ⟨false,
  26051023437181024941093032719766168930577318709565111586582297792477409824⟩ ⟨false,
  4396812742731090616246127886672436680114809188954667263614269479392929804096⟩ ⟨false,
  191599439089422960599543597647512997605961710011382894820612668296052199834⟩ = true := by
  decide +kernel

theorem b_202_2000 : bothSeg evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 202) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4396812742731090616246127886672436680114809188954667263614269479392929804096⟩ ⟨false,
  191599439089422960599543597647512997605961710011382894820612668296052199834⟩ ⟨false,
  4364682682965440430803805279677865817756365766845702632462195613224784041370⟩ ⟨false,
  224601440526977641771276593419027365939783872389309557866310704505360728702⟩ = true := by
  decide +kernel

theorem b_202_2400 : bothLoop evalE (oGrid.idx 202) (oGrid.dm 202) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 202) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4364682682965440430803805279677865817756365766845702632462195613224784041370⟩ ⟨false,
  224601440526977641771276593419027365939783872389309557866310704505360728702⟩ = true := by
  decide +kernel

theorem o_row_202 : oGrid.row evalE 202 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_202_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_202_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_202_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_202_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_202_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_202_2000).1
    (bothLoop_sound b_202_2400).1))))))

theorem n_row_202 : nGrid.row evalE 202 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_202_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_202_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_202_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_202_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_202_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_202_2000).2 (bothLoop_sound b_202_2400).2))))))

theorem b_203_0 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 203) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2444956438844434828138081331702288309114726367889736183940056961157630638426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_203_400 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 203) oGrid.kl oGrid.kr 400 400 ⟨false,
  2444956438844434828138081331702288309114726367889736183940056961157630638426⟩ ⟨false, 0⟩ ⟨false,
  3952488559544810028136803359082690477395598635376070732852632790443225452282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_203_800 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 203) oGrid.kl oGrid.kr 400 800 ⟨false,
  3952488559544810028136803359082690477395598635376070732852632790443225452282⟩ ⟨false, 0⟩ ⟨false,
  4499085743769711192572327885640298324839258349525004961132121784475945825172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_203_1200 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 203) oGrid.kl oGrid.kr 400 1200 ⟨false,
  4499085743769711192572327885640298324839258349525004961132121784475945825172⟩ ⟨false, 0⟩ ⟨false,
  4542861946505077340487671079043954162817239746034290919792403555845384928218⟩ ⟨false,
  26370215444065464883446859300781914384849398655603359751617243664310038202⟩ = true := by
  decide +kernel

theorem b_203_1600 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 203) oGrid.kl oGrid.kr 400 1600 ⟨false,
  4542861946505077340487671079043954162817239746034290919792403555845384928218⟩ ⟨false,
  26370215444065464883446859300781914384849398655603359751617243664310038202⟩ ⟨false,
  4377926974537795008675952346292749722098355035590672494824952845480152578828⟩ ⟨false,
  191641689958037129093062085038839257322413067789572636509118231974722981640⟩ = true := by
  decide +kernel

theorem b_203_2000 : bothSeg evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 203) oGrid.kl oGrid.kr 400 2000 ⟨false,
  4377926974537795008675952346292749722098355035590672494824952845480152578828⟩ ⟨false,
  191641689958037129093062085038839257322413067789572636509118231974722981640⟩ ⟨false,
  4346030816128201944830805191097409409675106698029382717900702354769763391462⟩ ⟨false,
  224411576809941582313631969615380837025407762441875169168941557747770875128⟩ = true := by
  decide +kernel

theorem b_203_2400 : bothLoop evalE (oGrid.idx 203) (oGrid.dm 203) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 203) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  4346030816128201944830805191097409409675106698029382717900702354769763391462⟩ ⟨false,
  224411576809941582313631969615380837025407762441875169168941557747770875128⟩ = true := by
  decide +kernel

theorem o_row_203 : oGrid.row evalE 203 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_203_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_203_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_203_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_203_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_203_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_203_2000).1
    (bothLoop_sound b_203_2400).1))))))

theorem n_row_203 : nGrid.row evalE 203 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_203_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_203_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_203_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_203_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_203_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_203_2000).2 (bothLoop_sound b_203_2400).2))))))

end SandierSerfaty.CertData.Box
