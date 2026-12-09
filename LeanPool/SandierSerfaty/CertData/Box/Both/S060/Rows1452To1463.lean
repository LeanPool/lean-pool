/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1452–1463

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1452_0 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  37657255036487232954037136294040021435397960044829746607952330470296377258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_400 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 400 ⟨false,
  37657255036487232954037136294040021435397960044829746607952330470296377258⟩ ⟨false, 0⟩ ⟨false,
  99049089999448660438249375121904608042508280731371268285126648009269220518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_800 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 800 ⟨false,
  99049089999448660438249375121904608042508280731371268285126648009269220518⟩ ⟨false, 0⟩ ⟨false,
  159238896170410445341697212839830153417314613787606510382823480310744749106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_1200 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 1200 ⟨false,
  159238896170410445341697212839830153417314613787606510382823480310744749106⟩ ⟨false, 0⟩ ⟨false,
  252983230103918056986554514925257884239568222942113176546167548045618245012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_1600 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 1600 ⟨false,
  252983230103918056986554514925257884239568222942113176546167548045618245012⟩ ⟨false, 0⟩ ⟨false,
  399468248964723726456167772262546240880062214692533795391186686577715139342⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_2000 : bothSeg evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr 400 2000 ⟨false,
  399468248964723726456167772262546240880062214692533795391186686577715139342⟩ ⟨false, 0⟩ ⟨false,
  596548596125767842450482913166928076779359558261303167647338469920670585266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1452_2400 : bothLoop evalE (oGrid.idx 1452) (oGrid.dm 1452) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1452) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  596548596125767842450482913166928076779359558261303167647338469920670585266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1452 : oGrid.row evalE 1452 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1452_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1452_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1452_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1452_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1452_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1452_2000).1
    (bothLoop_sound b_1452_2400).1))))))

theorem n_row_1452 : nGrid.row evalE 1452 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1452_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1452_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1452_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1452_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1452_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1452_2000).2 (bothLoop_sound b_1452_2400).2))))))

theorem b_1453_0 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  38102668524814768731057278033910010950222325025398884107870375609296959390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_400 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 400 ⟨false,
  38102668524814768731057278033910010950222325025398884107870375609296959390⟩ ⟨false, 0⟩ ⟨false,
  99900897623552370162779148920121212610056062404735784078499855602139721988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_800 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 800 ⟨false,
  99900897623552370162779148920121212610056062404735784078499855602139721988⟩ ⟨false, 0⟩ ⟨false,
  160064308735718700410781128060584022466609579329367891918533880964314579014⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_1200 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 1200 ⟨false,
  160064308735718700410781128060584022466609579329367891918533880964314579014⟩ ⟨false, 0⟩ ⟨false,
  254116219078336688321856747331963240675315054518394685067574212603355432396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_1600 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 1600 ⟨false,
  254116219078336688321856747331963240675315054518394685067574212603355432396⟩ ⟨false, 0⟩ ⟨false,
  400868702952828416367255190039562063128132876627638294273003869124427209200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_2000 : bothSeg evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr 400 2000 ⟨false,
  400868702952828416367255190039562063128132876627638294273003869124427209200⟩ ⟨false, 0⟩ ⟨false,
  598185003340025616259969333720623062279574881351112724527197246239831423886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1453_2400 : bothLoop evalE (oGrid.idx 1453) (oGrid.dm 1453) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1453) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  598185003340025616259969333720623062279574881351112724527197246239831423886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1453 : oGrid.row evalE 1453 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1453_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1453_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1453_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1453_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1453_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1453_2000).1
    (bothLoop_sound b_1453_2400).1))))))

theorem n_row_1453 : nGrid.row evalE 1453 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1453_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1453_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1453_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1453_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1453_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1453_2000).2 (bothLoop_sound b_1453_2400).2))))))

theorem b_1454_0 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  38549499906895452433622414750767998037864962409955417550131637954443950756⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_400 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 400 ⟨false,
  38549499906895452433622414750767998037864962409955417550131637954443950756⟩ ⟨false, 0⟩ ⟨false,
  100748718250529126547763529320324243625561118949358978068380337834512966514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_800 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 800 ⟨false,
  100748718250529126547763529320324243625561118949358978068380337834512966514⟩ ⟨false, 0⟩ ⟨false,
  160888322555444681566251556805646550354343523733084425078544681046212287538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_1200 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 1200 ⟨false,
  160888322555444681566251556805646550354343523733084425078544681046212287538⟩ ⟨false, 0⟩ ⟨false,
  255247790658157754458217792154663125002806757528583166711884796810208737468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_1600 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 1600 ⟨false,
  255247790658157754458217792154663125002806757528583166711884796810208737468⟩ ⟨false, 0⟩ ⟨false,
  402267755571582639725146177739094637804225138076876867114987829471163773854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_2000 : bothSeg evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr 400 2000 ⟨false,
  402267755571582639725146177739094637804225138076876867114987829471163773854⟩ ⟨false, 0⟩ ⟨false,
  599820043623184818565698238056874111912211446074898528348631987207516575286⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1454_2400 : bothLoop evalE (oGrid.idx 1454) (oGrid.dm 1454) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1454) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  599820043623184818565698238056874111912211446074898528348631987207516575286⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1454 : oGrid.row evalE 1454 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1454_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1454_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1454_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1454_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1454_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1454_2000).1
    (bothLoop_sound b_1454_2400).1))))))

theorem n_row_1454 : nGrid.row evalE 1454 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1454_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1454_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1454_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1454_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1454_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1454_2000).2 (bothLoop_sound b_1454_2400).2))))))

theorem b_1455_0 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  38997801562581481620724117875177156358363015179168658725922595102326910758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_400 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 400 ⟨false,
  38997801562581481620724117875177156358363015179168658725922595102326910758⟩ ⟨false, 0⟩ ⟨false,
  101592384155146595089877512489213422835197938709326253835617631429040794174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_800 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 800 ⟨false,
  101592384155146595089877512489213422835197938709326253835617631429040794174⟩ ⟨false, 0⟩ ⟨false,
  161710932012502642903282804273079192634198433456042898245297281090290320902⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_1200 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 1200 ⟨false,
  161710932012502642903282804273079192634198433456042898245297281090290320902⟩ ⟨false, 0⟩ ⟨false,
  256377939190064095805077962904863914278130387769256569404072511180618817298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_1600 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 1600 ⟨false,
  256377939190064095805077962904863914278130387769256569404072511180618817298⟩ ⟨false, 0⟩ ⟨false,
  403665401104551393069784326318153053666801283169335541927343459084034306408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_2000 : bothSeg evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr 400 2000 ⟨false,
  403665401104551393069784326318153053666801283169335541927343459084034306408⟩ ⟨false, 0⟩ ⟨false,
  601453711194858000057328615589682181545415822862950062264898988511923893666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1455_2400 : bothLoop evalE (oGrid.idx 1455) (oGrid.dm 1455) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1455) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  601453711194858000057328615589682181545415822862950062264898988511923893666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1455 : oGrid.row evalE 1455 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1455_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1455_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1455_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1455_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1455_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1455_2000).1
    (bothLoop_sound b_1455_2400).1))))))

theorem n_row_1455 : nGrid.row evalE 1455 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1455_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1455_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1455_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1455_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1455_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1455_2000).2 (bothLoop_sound b_1455_2400).2))))))

theorem b_1456_0 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  39447625020567336691790278125291493500367340614208271989617379066390420356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_400 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 400 ⟨false,
  39447625020567336691790278125291493500367340614208271989617379066390420356⟩ ⟨false, 0⟩ ⟨false,
  102431718902250000752545175036254390080845647026227124686110922023980467240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_800 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 800 ⟨false,
  102431718902250000752545175036254390080845647026227124686110922023980467240⟩ ⟨false, 0⟩ ⟨false,
  162532094768638037805911942948334845485348258584612500337735484894915983622⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_1200 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 1200 ⟨false,
  162532094768638037805911942948334845485348258584612500337735484894915983622⟩ ⟨false, 0⟩ ⟨false,
  257506622299684111847799848351169912987332378370091750747317918175019161044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_1600 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 1600 ⟨false,
  257506622299684111847799848351169912987332378370091750747317918175019161044⟩ ⟨false, 0⟩ ⟨false,
  405061597114361299792994907423072982551913679294269205018869617974285665780⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_2000 : bothSeg evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr 400 2000 ⟨false,
  405061597114361299792994907423072982551913679294269205018869617974285665780⟩ ⟨false, 0⟩ ⟨false,
  603085963553802263884803088286331661584527675448839425984286182170017189914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1456_2400 : bothLoop evalE (oGrid.idx 1456) (oGrid.dm 1456) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1456) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  603085963553802263884803088286331661584527675448839425984286182170017189914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1456 : oGrid.row evalE 1456 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1456_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1456_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1456_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1456_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1456_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1456_2000).1
    (bothLoop_sound b_1456_2400).1))))))

theorem n_row_1456 : nGrid.row evalE 1456 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1456_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1456_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1456_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1456_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1456_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1456_2000).2 (bothLoop_sound b_1456_2400).2))))))

theorem b_1457_0 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  39899022628372844989021421131024223761178351188981784116974487135555467324⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_400 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 400 ⟨false,
  39899022628372844989021421131024223761178351188981784116974487135555467324⟩ ⟨false, 0⟩ ⟨false,
  103266540329912309668999394090662875977709229329980290997189110802314908528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_800 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 800 ⟨false,
  103266540329912309668999394090662875977709229329980290997189110802314908528⟩ ⟨false, 0⟩ ⟨false,
  163351789213906883525144625125872837206473581053772431889677564761920584960⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_1200 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 1200 ⟨false,
  163351789213906883525144625125872837206473581053772431889677564761920584960⟩ ⟨false, 0⟩ ⟨false,
  258633818341070861768594957522368336485499964945391617153304508758948612888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_1600 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 1600 ⟨false,
  258633818341070861768594957522368336485499964945391617153304508758948612888⟩ ⟨false, 0⟩ ⟨false,
  406456321892179528224256033289329669442134893068028105712743700919419802480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_2000 : bothSeg evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr 400 2000 ⟨false,
  406456321892179528224256033289329669442134893068028105712743700919419802480⟩ ⟨false, 0⟩ ⟨false,
  604716778927398103900022473205965617717446819959641131717718790783130927434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1457_2400 : bothLoop evalE (oGrid.idx 1457) (oGrid.dm 1457) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1457) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  604716778927398103900022473205965617717446819959641131717718790783130927434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1457 : oGrid.row evalE 1457 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1457_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1457_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1457_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1457_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1457_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1457_2000).1
    (bothLoop_sound b_1457_2400).1))))))

theorem n_row_1457 : nGrid.row evalE 1457 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1457_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1457_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1457_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1457_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1457_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1457_2000).2 (bothLoop_sound b_1457_2400).2))))))

theorem b_1458_0 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  40352044459137524521702588024554164455910189684746706376218953617679166662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_400 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 400 ⟨false,
  40352044459137524521702588024554164455910189684746706376218953617679166662⟩ ⟨false, 0⟩ ⟨false,
  104096684575488852141272910720393340862080979253067116690875240354624660886⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_800 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 800 ⟨false,
  104096684575488852141272910720393340862080979253067116690875240354624660886⟩ ⟨false, 0⟩ ⟨false,
  164169989046062517339780912586605192456507741050811336971055736250532898930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_1200 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 1200 ⟨false,
  164169989046062517339780912586605192456507741050811336971055736250532898930⟩ ⟨false, 0⟩ ⟨false,
  259759500976088557216233299815928218897830421198738840750772986769313075532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_1600 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 1600 ⟨false,
  259759500976088557216233299815928218897830421198738840750772986769313075532⟩ ⟨false, 0⟩ ⟨false,
  407849549037100102097238895796138221033327993650834463154483376301667689752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_2000 : bothSeg evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr 400 2000 ⟨false,
  407849549037100102097238895796138221033327993650834463154483376301667689752⟩ ⟨false, 0⟩ ⟨false,
  606346130851035635281148097453975419586549125477519959787013332494553175602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1458_2400 : bothLoop evalE (oGrid.idx 1458) (oGrid.dm 1458) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1458) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  606346130851035635281148097453975419586549125477519959787013332494553175602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1458 : oGrid.row evalE 1458 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1458_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1458_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1458_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1458_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1458_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1458_2000).1
    (bothLoop_sound b_1458_2400).1))))))

theorem n_row_1458 : nGrid.row evalE 1458 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1458_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1458_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1458_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1458_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1458_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1458_2000).2 (bothLoop_sound b_1458_2400).2))))))

theorem b_1459_0 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  40806740835971955489019859160686550413463423373530864030582440301485124728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_400 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 400 ⟨false,
  40806740835971955489019859160686550413463423373530864030582440301485124728⟩ ⟨false, 0⟩ ⟨false,
  104921971672504448378671098969043686499207502189422592696551061759456671174⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_800 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 800 ⟨false,
  104921971672504448378671098969043686499207502189422592696551061759456671174⟩ ⟨false, 0⟩ ⟨false,
  164986661301962510338245282444130399800673856413615591139889909109287279978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_1200 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 1200 ⟨false,
  164986661301962510338245282444130399800673856413615591139889909109287279978⟩ ⟨false, 0⟩ ⟨false,
  260883637205819213261692229099612043714946956853434670145497092675744763066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_1600 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 1600 ⟨false,
  260883637205819213261692229099612043714946956853434670145497092675744763066⟩ ⟨false, 0⟩ ⟨false,
  409241245487550369434185234849168681098195373153820370450420042946069946792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_2000 : bothSeg evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr 400 2000 ⟨false,
  409241245487550369434185234849168681098195373153820370450420042946069946792⟩ ⟨false, 0⟩ ⟨false,
  607973986199520983576894570455347182330415207042800572747926803559533741366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1459_2400 : bothLoop evalE (oGrid.idx 1459) (oGrid.dm 1459) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1459) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  607973986199520983576894570455347182330415207042800572747926803559533741366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1459 : oGrid.row evalE 1459 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1459_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1459_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1459_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1459_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1459_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1459_2000).1
    (bothLoop_sound b_1459_2400).1))))))

theorem n_row_1459 : nGrid.row evalE 1459 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1459_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1459_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1459_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1459_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1459_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1459_2000).2 (bothLoop_sound b_1459_2400).2))))))

theorem b_1460_0 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  41263157752591759546077603342795864932525259977596683186578983138094034580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_400 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 400 ⟨false,
  41263157752591759546077603342795864932525259977596683186578983138094034580⟩ ⟨false, 0⟩ ⟨false,
  105742237328784248709767757088418175142453981788983725093934566968978267844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_800 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 800 ⟨false,
  105742237328784248709767757088418175142453981788983725093934566968978267844⟩ ⟨false, 0⟩ ⟨false,
  165801780261545288310526566484799734949929212849055373791861952289771050010⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_1200 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 1200 ⟨false,
  165801780261545288310526566484799734949929212849055373791861952289771050010⟩ ⟨false, 0⟩ ⟨false,
  262006201274539007027724305919048988480013223913097485419943783725040532282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_1600 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 1600 ⟨false,
  262006201274539007027724305919048988480013223913097485419943783725040532282⟩ ⟨false, 0⟩ ⟨false,
  410631385425267179336012661315404076506282435109479079898892294193270739110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_2000 : bothSeg evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr 400 2000 ⟨false,
  410631385425267179336012661315404076506282435109479079898892294193270739110⟩ ⟨false, 0⟩ ⟨false,
  609600319091052381658997075682629483035805291242043303621096853020595134446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1460_2400 : bothLoop evalE (oGrid.idx 1460) (oGrid.dm 1460) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1460) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  609600319091052381658997075682629483035805291242043303621096853020595134446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1460 : oGrid.row evalE 1460 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1460_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1460_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1460_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1460_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1460_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1460_2000).1
    (bothLoop_sound b_1460_2400).1))))))

theorem n_row_1460 : nGrid.row evalE 1460 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1460_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1460_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1460_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1460_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1460_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1460_2000).2 (bothLoop_sound b_1460_2400).2))))))

theorem b_1461_0 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  41721346498108996587999905525196352213608335276049811154652528329541884968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_400 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 400 ⟨false,
  41721346498108996587999905525196352213608335276049811154652528329541884968⟩ ⟨false, 0⟩ ⟨false,
  106557308356291755564285917690572303106433859245351331072826285726805943554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_800 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 800 ⟨false,
  106557308356291755564285917690572303106433859245351331072826285726805943554⟩ ⟨false, 0⟩ ⟨false,
  166615308710974266634922743452701827333806718917843150393740027621798675748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_1200 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 1200 ⟨false,
  166615308710974266634922743452701827333806718917843150393740027621798675748⟩ ⟨false, 0⟩ ⟨false,
  263127155932862150875914920322964218513549686694518601798407335230884340694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_1600 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 1600 ⟨false,
  263127155932862150875914920322964218513549686694518601798407335230884340694⟩ ⟨false, 0⟩ ⟨false,
  412019931538440573561628503212312493955211596448235664200504513393587206318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_2000 : bothSeg evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr 400 2000 ⟨false,
  412019931538440573561628503212312493955211596448235664200504513393587206318⟩ ⟨false, 0⟩ ⟨false,
  611225092150363781466626172471112188408763138409860055880230374298869357208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1461_2400 : bothLoop evalE (oGrid.idx 1461) (oGrid.dm 1461) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1461) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  611225092150363781466626172471112188408763138409860055880230374298869357208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1461 : oGrid.row evalE 1461 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1461_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1461_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1461_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1461_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1461_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1461_2000).1
    (bothLoop_sound b_1461_2400).1))))))

theorem n_row_1461 : nGrid.row evalE 1461 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1461_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1461_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1461_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1461_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1461_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1461_2000).2 (bothLoop_sound b_1461_2400).2))))))

theorem b_1462_0 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  42181349098387807358031248928537831762964419223599679877380955385248475768⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_400 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 400 ⟨false,
  42181349098387807358031248928537831762964419223599679877380955385248475768⟩ ⟨false, 0⟩ ⟨false,
  107367014186536708578184639978635426910768133922900376419800414102551847770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_800 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 800 ⟨false,
  107367014186536708578184639978635426910768133922900376419800414102551847770⟩ ⟨false, 0⟩ ⟨false,
  167427212990203912393668837742699320829617779545833225486233006232085572640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_1200 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 1200 ⟨false,
  167427212990203912393668837742699320829617779545833225486233006232085572640⟩ ⟨false, 0⟩ ⟨false,
  264246467485306693384185577447349356638021116519039897948975021337237139590⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_1600 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 1600 ⟨false,
  264246467485306693384185577447349356638021116519039897948975021337237139590⟩ ⟨false, 0⟩ ⟨false,
  413406850069279406129317063796574359731238777593590875431120045424590582764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_2000 : bothSeg evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr 400 2000 ⟨false,
  413406850069279406129317063796574359731238777593590875431120045424590582764⟩ ⟨false, 0⟩ ⟨false,
  612848271556290393775906206348256259248001543956591893473945805651090128544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1462_2400 : bothLoop evalE (oGrid.idx 1462) (oGrid.dm 1462) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1462) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  612848271556290393775906206348256259248001543956591893473945805651090128544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1462 : oGrid.row evalE 1462 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1462_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1462_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1462_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1462_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1462_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1462_2000).1
    (bothLoop_sound b_1462_2400).1))))))

theorem n_row_1462 : nGrid.row evalE 1462 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1462_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1462_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1462_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1462_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1462_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1462_2000).2 (bothLoop_sound b_1462_2400).2))))))

theorem b_1463_0 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  42643209149276715123436193529397670802048253954064654959134729238354460526⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_400 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 400 ⟨false,
  42643209149276715123436193529397670802048253954064654959134729238354460526⟩ ⟨false, 0⟩ ⟨false,
  108171185819570127428765546615141127159615974529854842185533144142396501060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_800 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 800 ⟨false,
  108171185819570127428765546615141127159615974529854842185533144142396501060⟩ ⟨false, 0⟩ ⟨false,
  168237452859393105041534673518986288435884000287344894122289678540374594334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_1200 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 1200 ⟨false,
  168237452859393105041534673518986288435884000287344894122289678540374594334⟩ ⟨false, 0⟩ ⟨false,
  265364095656707619437709068501576500926555383012140577370009630176392668506⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_1600 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 1600 ⟨false,
  265364095656707619437709068501576500926555383012140577370009630176392668506⟩ ⟨false, 0⟩ ⟨false,
  414792100680424262263074566227477208504741636926926656535108077952900704154⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_2000 : bothSeg evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr 400 2000 ⟨false,
  414792100680424262263074566227477208504741636926926656535108077952900704154⟩ ⟨false, 0⟩ ⟨false,
  614469816908181527317701703013893834602615480428997987452908757289393898468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1463_2400 : bothLoop evalE (oGrid.idx 1463) (oGrid.dm 1463) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1463) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  614469816908181527317701703013893834602615480428997987452908757289393898468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1463 : oGrid.row evalE 1463 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1463_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1463_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1463_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1463_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1463_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1463_2000).1
    (bothLoop_sound b_1463_2400).1))))))

theorem n_row_1463 : nGrid.row evalE 1463 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1463_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1463_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1463_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1463_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1463_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1463_2000).2 (bothLoop_sound b_1463_2400).2))))))

end SandierSerfaty.CertData.Box
