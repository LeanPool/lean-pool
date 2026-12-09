/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1584–1595

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1584_0 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  71065689372959942688781996825745792557630082328650297356309107239387951526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_400 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 400 ⟨false,
  71065689372959942688781996825745792557630082328650297356309107239387951526⟩ ⟨false, 0⟩ ⟨false,
  131981664692082046603481832276494403214339103476874073759850984152627766964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_800 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 800 ⟨false,
  131981664692082046603481832276494403214339103476874073759850984152627766964⟩ ⟨false, 0⟩ ⟨false,
  221897185438403927436848560234682154264372916778929213008256697703341265810⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_1200 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221897185438403927436848560234682154264372916778929213008256697703341265810⟩ ⟨false, 0⟩ ⟨false,
  356068095241080342288820466695038574208643626453904695508756397614118005436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_1600 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 1600 ⟨false,
  356068095241080342288820466695038574208643626453904695508756397614118005436⟩ ⟨false, 0⟩ ⟨false,
  537974749930672076033144485398021230354365630498195570146372189030446808792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_2000 : bothSeg evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr 400 2000 ⟨false,
  537974749930672076033144485398021230354365630498195570146372189030446808792⟩ ⟨false, 0⟩ ⟨false,
  766475692966318072689039083947638951256065985075468908341860836503053607098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1584_2400 : bothLoop evalE (oGrid.idx 1584) (oGrid.dm 1584) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1584) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  766475692966318072689039083947638951256065985075468908341860836503053607098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1584 : oGrid.row evalE 1584 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1584_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1584_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1584_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1584_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1584_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1584_2000).1
    (bothLoop_sound b_1584_2400).1))))))

theorem n_row_1584 : nGrid.row evalE 1584 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1584_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1584_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1584_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1584_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1584_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1584_2000).2 (bothLoop_sound b_1584_2400).2))))))

theorem b_1585_0 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70697612688261122523678607462146775470313941830913368966679669337013980410⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_400 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 400 ⟨false,
  70697612688261122523678607462146775470313941830913368966679669337013980410⟩ ⟨false, 0⟩ ⟨false,
  131701019910057855061044394130708489254778163603605897920179063550568816384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_800 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 800 ⟨false,
  131701019910057855061044394130708489254778163603605897920179063550568816384⟩ ⟨false, 0⟩ ⟨false,
  221960324093950426730696836229612878773836314974683385376409278238876901858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_1200 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 1200 ⟨false,
  221960324093950426730696836229612878773836314974683385376409278238876901858⟩ ⟨false, 0⟩ ⟨false,
  356436075203539779073993851163055523435565323806473248699114528391608698712⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_1600 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 1600 ⟨false,
  356436075203539779073993851163055523435565323806473248699114528391608698712⟩ ⟨false, 0⟩ ⟨false,
  538611805874054077885186255393856350732173243995348602392476395094966611674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_2000 : bothSeg evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr 400 2000 ⟨false,
  538611805874054077885186255393856350732173243995348602392476395094966611674⟩ ⟨false, 0⟩ ⟨false,
  767352725158802700356881314739181883289402865378163297597488131172265368942⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1585_2400 : bothLoop evalE (oGrid.idx 1585) (oGrid.dm 1585) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1585) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  767352725158802700356881314739181883289402865378163297597488131172265368942⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1585 : oGrid.row evalE 1585 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1585_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1585_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1585_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1585_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1585_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1585_2000).1
    (bothLoop_sound b_1585_2400).1))))))

theorem n_row_1585 : nGrid.row evalE 1585 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1585_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1585_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1585_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1585_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1585_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1585_2000).2 (bothLoop_sound b_1585_2400).2))))))

theorem b_1586_0 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  70326205615819666791369239603706111263187110735144822274073041549604331442⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_400 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 400 ⟨false,
  70326205615819666791369239603706111263187110735144822274073041549604331442⟩ ⟨false, 0⟩ ⟨false,
  131426185745693383777196859451289151216129031044983566349625925507790681896⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_800 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 800 ⟨false,
  131426185745693383777196859451289151216129031044983566349625925507790681896⟩ ⟨false, 0⟩ ⟨false,
  222029208318878421101973501137508916315052925085850405187162451754792222516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_1200 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222029208318878421101973501137508916315052925085850405187162451754792222516⟩ ⟨false, 0⟩ ⟨false,
  356809778200181952983499304845462111900490751889625605450891623482795160290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_1600 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 1600 ⟨false,
  356809778200181952983499304845462111900490751889625605450891623482795160290⟩ ⟨false, 0⟩ ⟨false,
  539254593483214021154520541941405794995497344754903780464586281975490234136⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_2000 : bothSeg evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr 400 2000 ⟨false,
  539254593483214021154520541941405794995497344754903780464586281975490234136⟩ ⟨false, 0⟩ ⟨false,
  768235515700761310225168318709748228167227548285912267125573709590419120394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1586_2400 : bothLoop evalE (oGrid.idx 1586) (oGrid.dm 1586) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1586) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  768235515700761310225168318709748228167227548285912267125573709590419120394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1586 : oGrid.row evalE 1586 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1586_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1586_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1586_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1586_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1586_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1586_2000).1
    (bothLoop_sound b_1586_2400).1))))))

theorem n_row_1586 : nGrid.row evalE 1586 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1586_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1586_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1586_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1586_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1586_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1586_2000).2 (bothLoop_sound b_1586_2400).2))))))

theorem b_1587_0 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69952107435923788244614316319173094807435530650674368915636274159985076932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_400 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 400 ⟨false,
  69952107435923788244614316319173094807435530650674368915636274159985076932⟩ ⟨false, 0⟩ ⟨false,
  131157725329197539231016418943974259012628918659416021067725662966590436076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_800 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 800 ⟨false,
  131157725329197539231016418943974259012628918659416021067725662966590436076⟩ ⟨false, 0⟩ ⟨false,
  222104401273205198062052750943551039616232618474749626410083408810242711468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_1200 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222104401273205198062052750943551039616232618474749626410083408810242711468⟩ ⟨false, 0⟩ ⟨false,
  357189767367805069092669325481490560562854749603116614294269705561393437816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_1600 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 1600 ⟨false,
  357189767367805069092669325481490560562854749603116614294269705561393437816⟩ ⟨false, 0⟩ ⟨false,
  539903675845660603290483500413547346686395196373119172384805548477229729702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_2000 : bothSeg evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr 400 2000 ⟨false,
  539903675845660603290483500413547346686395196373119172384805548477229729702⟩ ⟨false, 0⟩ ⟨false,
  769124627626009929844377882378983042952432876499210999030151024164756449392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1587_2400 : bothLoop evalE (oGrid.idx 1587) (oGrid.dm 1587) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1587) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  769124627626009929844377882378983042952432876499210999030151024164756449392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1587 : oGrid.row evalE 1587 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1587_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1587_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1587_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1587_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1587_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1587_2000).1
    (bothLoop_sound b_1587_2400).1))))))

theorem n_row_1587 : nGrid.row evalE 1587 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1587_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1587_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1587_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1587_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1587_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1587_2000).2 (bothLoop_sound b_1587_2400).2))))))

theorem b_1588_0 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69575956267299323399600578484314264826498034542038601796163194259040442580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_400 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 400 ⟨false,
  69575956267299323399600578484314264826498034542038601796163194259040442580⟩ ⟨false, 0⟩ ⟨false,
  130896208261222949281306368884625546576702547977959482954544920086300408900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_800 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 800 ⟨false,
  130896208261222949281306368884625546576702547977959482954544920086300408900⟩ ⟨false, 0⟩ ⟨false,
  222186472587406585954493663933888533238707450442931426561885925765939090084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_1200 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222186472587406585954493663933888533238707450442931426561885925765939090084⟩ ⟨false, 0⟩ ⟨false,
  357576612313749884165280259096233766357426322946146296721340297826611584700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_1600 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 1600 ⟨false,
  357576612313749884165280259096233766357426322946146296721340297826611584700⟩ ⟨false, 0⟩ ⟨false,
  540559622519539009304212786753777463708984247445707788133737468427397853958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_2000 : bothSeg evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr 400 2000 ⟨false,
  540559622519539009304212786753777463708984247445707788133737468427397853958⟩ ⟨false, 0⟩ ⟨false,
  770020630439073574284522813165000056531147314074653956217843178552866394340⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1588_2400 : bothLoop evalE (oGrid.idx 1588) (oGrid.dm 1588) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1588) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  770020630439073574284522813165000056531147314074653956217843178552866394340⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1588 : oGrid.row evalE 1588 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1588_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1588_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1588_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1588_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1588_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1588_2000).1
    (bothLoop_sound b_1588_2400).1))))))

theorem n_row_1588 : nGrid.row evalE 1588 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1588_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1588_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1588_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1588_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1588_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1588_2000).2 (bothLoop_sound b_1588_2400).2))))))

theorem b_1589_0 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  69198399247075352746194291560048704493157500773394891860336819861833417388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_400 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 400 ⟨false,
  69198399247075352746194291560048704493157500773394891860336819861833417388⟩ ⟨false, 0⟩ ⟨false,
  130642202126372022602993273511318729485157063243418194940245678289670840876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_800 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 800 ⟨false,
  130642202126372022602993273511318729485157063243418194940245678289670840876⟩ ⟨false, 0⟩ ⟨false,
  222275989875922894914813697528526225082976477901005567203394004106355248130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_1200 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222275989875922894914813697528526225082976477901005567203394004106355248130⟩ ⟨false, 0⟩ ⟨false,
  357970880629405449297973311540564872125181228412202146425092286333922346220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_1600 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 1600 ⟨false,
  357970880629405449297973311540564872125181228412202146425092286333922346220⟩ ⟨false, 0⟩ ⟨false,
  541223001047136501439487336272521909171667034291248955381625989847231003972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_2000 : bothSeg evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr 400 2000 ⟨false,
  541223001047136501439487336272521909171667034291248955381625989847231003972⟩ ⟨false, 0⟩ ⟨false,
  770924091628691758368060384719288368138649527952403991409454575966992589394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1589_2400 : bothLoop evalE (oGrid.idx 1589) (oGrid.dm 1589) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1589) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  770924091628691758368060384719288368138649527952403991409454575966992589394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1589 : oGrid.row evalE 1589 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1589_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1589_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1589_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1589_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1589_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1589_2000).1
    (bothLoop_sound b_1589_2400).1))))))

theorem n_row_1589 : nGrid.row evalE 1589 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1589_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1589_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1589_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1589_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1589_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1589_2000).2 (bothLoop_sound b_1589_2400).2))))))

theorem b_1590_0 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68820085476100152871702678652564748196836746099088604421942356954603174126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_400 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 400 ⟨false,
  68820085476100152871702678652564748196836746099088604421942356954603174126⟩ ⟨false, 0⟩ ⟨false,
  130396269140260682001315533964354021884937786955427259354174584811726183676⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_800 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 800 ⟨false,
  130396269140260682001315533964354021884937786955427259354174584811726183676⟩ ⟨false, 0⟩ ⟨false,
  222373515384222532117048734243984884235224543286291631334864657268093588544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_1200 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222373515384222532117048734243984884235224543286291631334864657268093588544⟩ ⟨false, 0⟩ ⟨false,
  358373134537272527284055847790199742098326485175038984717529323397802707782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_1600 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 1600 ⟨false,
  358373134537272527284055847790199742098326485175038984717529323397802707782⟩ ⟨false, 0⟩ ⟨false,
  541894373601945683776827678085648483053034563850913856158444118839230454468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_2000 : bothSeg evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr 400 2000 ⟨false,
  541894373601945683776827678085648483053034563850913856158444118839230454468⟩ ⟨false, 0⟩ ⟨false,
  771835573314881683868146585088238916497270632919720020410832556872994571488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1590_2400 : bothLoop evalE (oGrid.idx 1590) (oGrid.dm 1590) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1590) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  771835573314881683868146585088238916497270632919720020410832556872994571488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1590 : oGrid.row evalE 1590 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1590_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1590_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1590_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1590_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1590_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1590_2000).1
    (bothLoop_sound b_1590_2400).1))))))

theorem n_row_1590 : nGrid.row evalE 1590 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1590_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1590_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1590_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1590_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1590_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1590_2000).2 (bothLoop_sound b_1590_2400).2))))))

theorem b_1591_0 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68441661947721366351729659496980808453970550238385439192775985239533018384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_400 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 400 ⟨false,
  68441661947721366351729659496980808453970550238385439192775985239533018384⟩ ⟨false, 0⟩ ⟨false,
  130158955465200765776710337419739416557246998392989531004255659793019244986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_800 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 800 ⟨false,
  130158955465200765776710337419739416557246998392989531004255659793019244986⟩ ⟨false, 0⟩ ⟨false,
  222479595304484285478734536703228174542928635844682845929363595748959200684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_1200 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222479595304484285478734536703228174542928635844682845929363595748959200684⟩ ⟨false, 0⟩ ⟨false,
  358783920206645678867421153615043919766021815227917620802851565179485528572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_1600 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 1600 ⟨false,
  358783920206645678867421153615043919766021815227917620802851565179485528572⟩ ⟨false, 0⟩ ⟨false,
  542574286304346435941420107309609702244977472987814261470395473662312220344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_2000 : bothSeg evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr 400 2000 ⟨false,
  542574286304346435941420107309609702244977472987814261470395473662312220344⟩ ⟨false, 0⟩ ⟨false,
  772755621564620095842968344889804144724074739000818489303059179850050701518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1591_2400 : bothLoop evalE (oGrid.idx 1591) (oGrid.dm 1591) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1591) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  772755621564620095842968344889804144724074739000818489303059179850050701518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1591 : oGrid.row evalE 1591 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1591_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1591_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1591_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1591_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1591_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1591_2000).1
    (bothLoop_sound b_1591_2400).1))))))

theorem n_row_1591 : nGrid.row evalE 1591 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1591_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1591_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1591_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1591_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1591_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1591_2000).2 (bothLoop_sound b_1591_2400).2))))))

theorem b_1592_0 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  68063777369206245658627445198102464967567999556226275856975702135893305952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_400 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 400 ⟨false,
  68063777369206245658627445198102464967567999556226275856975702135893305952⟩ ⟨false, 0⟩ ⟨false,
  129930809560477376419217586745890078973964428543571119243817031979351052580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_800 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 800 ⟨false,
  129930809560477376419217586745890078973964428543571119243817031979351052580⟩ ⟨false, 0⟩ ⟨false,
  222594778125874555101860008999156939404812633180336427684103030661701182700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_1200 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222594778125874555101860008999156939404812633180336427684103030661701182700⟩ ⟨false, 0⟩ ⟨false,
  359203786103890297163242018777426134411053591329454126012893376310738270874⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_1600 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 1600 ⟨false,
  359203786103890297163242018777426134411053591329454126012893376310738270874⟩ ⟨false, 0⟩ ⟨false,
  543263287571882795191344815890281373360199960157993573635607224549752434860⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_2000 : bothSeg evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr 400 2000 ⟨false,
  543263287571882795191344815890281373360199960157993573635607224549752434860⟩ ⟨false, 0⟩ ⟨false,
  773684784742120087382802919275040531369189784966810502316760059456701791106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1592_2400 : bothLoop evalE (oGrid.idx 1592) (oGrid.dm 1592) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1592) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  773684784742120087382802919275040531369189784966810502316760059456701791106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1592 : oGrid.row evalE 1592 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1592_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1592_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1592_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1592_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1592_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1592_2000).1
    (bothLoop_sound b_1592_2400).1))))))

theorem n_row_1592 : nGrid.row evalE 1592 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1592_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1592_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1592_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1592_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1592_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1592_2000).2 (bothLoop_sound b_1592_2400).2))))))

theorem b_1593_0 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67687081043796655194454588201145152994502798474698449880605150687745987542⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_400 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 400 ⟨false,
  67687081043796655194454588201145152994502798474698449880605150687745987542⟩ ⟨false, 0⟩ ⟨false,
  129712373016851965170518268408152450321831748208876955225104983800041712428⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_800 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 800 ⟨false,
  129712373016851965170518268408152450321831748208876955225104983800041712428⟩ ⟨false, 0⟩ ⟨false,
  222719605469050320986645417734269068711544140071141828834317867479071757318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_1200 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222719605469050320986645417734269068711544140071141828834317867479071757318⟩ ⟨false, 0⟩ ⟨false,
  359633273826945378781397902224998099554682703357322619323429505502482006562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_1600 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 1600 ⟨false,
  359633273826945378781397902224998099554682703357322619323429505502482006562⟩ ⟨false, 0⟩ ⟨false,
  543961918953765575421892081588335950291208825250011099398689162391826322008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_2000 : bothSeg evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr 400 2000 ⟨false,
  543961918953765575421892081588335950291208825250011099398689162391826322008⟩ ⟨false, 0⟩ ⟨false,
  774623604343333641305756816149819862048006280190866617522342862916897202640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1593_2400 : bothLoop evalE (oGrid.idx 1593) (oGrid.dm 1593) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1593) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  774623604343333641305756816149819862048006280190866617522342862916897202640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1593 : oGrid.row evalE 1593 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1593_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1593_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1593_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1593_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1593_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1593_2000).1
    (bothLoop_sound b_1593_2400).1))))))

theorem n_row_1593 : nGrid.row evalE 1593 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1593_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1593_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1593_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1593_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1593_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1593_2000).2 (bothLoop_sound b_1593_2400).2))))))

theorem b_1594_0 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  67312218783474690754447058675059365249657455188480463334677237004590530992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_400 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 400 ⟨false,
  67312218783474690754447058675059365249657455188480463334677237004590530992⟩ ⟨false, 0⟩ ⟨false,
  129504161789108125075825519682925598726523577814192484787904022712015933328⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_800 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 800 ⟨false,
  129504161789108125075825519682925598726523577814192484787904022712015933328⟩ ⟨false, 0⟩ ⟨false,
  222854593318704819639103415971636916891533614051596119524052299780478915576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_1200 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 1200 ⟨false,
  222854593318704819639103415971636916891533614051596119524052299780478915576⟩ ⟨false, 0⟩ ⟨false,
  360072899337869004272701773075002211418262023837384354514099911483221890228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_1600 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 1600 ⟨false,
  360072899337869004272701773075002211418262023837384354514099911483221890228⟩ ⟨false, 0⟩ ⟨false,
  544670696363417695705856548423942507526355616754724099235826378830270459626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_2000 : bothSeg evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr 400 2000 ⟨false,
  544670696363417695705856548423942507526355616754724099235826378830270459626⟩ ⟨false, 0⟩ ⟨false,
  775572596228496881422241819208377874147734376606008127204396853108739535456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1594_2400 : bothLoop evalE (oGrid.idx 1594) (oGrid.dm 1594) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1594) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  775572596228496881422241819208377874147734376606008127204396853108739535456⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1594 : oGrid.row evalE 1594 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1594_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1594_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1594_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1594_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1594_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1594_2000).1
    (bothLoop_sound b_1594_2400).1))))))

theorem n_row_1594 : nGrid.row evalE 1594 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1594_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1594_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1594_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1594_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1594_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1594_2000).2 (bothLoop_sound b_1594_2400).2))))))

theorem b_1595_0 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  66939828886574341463558496385267302579659103634916610753765647374677694016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_400 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 400 ⟨false,
  66939828886574341463558496385267302579659103634916610753765647374677694016⟩ ⟨false, 0⟩ ⟨false,
  129306691317958456616524718567857774865930110342873612975897435534549954790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_800 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 800 ⟨false,
  129306691317958456616524718567857774865930110342873612975897435534549954790⟩ ⟨false, 0⟩ ⟨false,
  223000257145474293662022650223439282851924026881657368562190779596582820132⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_1200 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 1200 ⟨false,
  223000257145474293662022650223439282851924026881657368562190779596582820132⟩ ⟨false, 0⟩ ⟨false,
  360523178084744891986676299618862998498880841353701068227476092908259852344⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_1600 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 1600 ⟨false,
  360523178084744891986676299618862998498880841353701068227476092908259852344⟩ ⟨false, 0⟩ ⟨false,
  545390135200380582458382813862367006959552391282633511705661254711224360782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_2000 : bothSeg evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr 400 2000 ⟨false,
  545390135200380582458382813862367006959552391282633511705661254711224360782⟩ ⟨false, 0⟩ ⟨false,
  776532275744036397456928060837750879294846542929660836661652973741326345746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1595_2400 : bothLoop evalE (oGrid.idx 1595) (oGrid.dm 1595) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1595) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  776532275744036397456928060837750879294846542929660836661652973741326345746⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1595 : oGrid.row evalE 1595 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1595_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1595_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1595_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1595_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1595_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1595_2000).1
    (bothLoop_sound b_1595_2400).1))))))

theorem n_row_1595 : nGrid.row evalE 1595 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1595_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1595_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1595_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1595_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1595_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1595_2000).2 (bothLoop_sound b_1595_2400).2))))))

end SandierSerfaty.CertData.Box
