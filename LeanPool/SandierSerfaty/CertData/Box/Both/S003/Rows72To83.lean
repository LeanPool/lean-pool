/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 72–83

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_72_0 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4009434265128873083717251185433293914956923844902507364734070800869631548380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_72_400 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 400 ⟨false,
  4009434265128873083717251185433293914956923844902507364734070800869631548380⟩ ⟨false, 0⟩ ⟨false,
  6463792481328106660541732525908387223435145857518035745679256083306963547448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_72_800 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 800 ⟨false,
  6463792481328106660541732525908387223435145857518035745679256083306963547448⟩ ⟨false, 0⟩ ⟨false,
  7388223135082794963154596501701063631292025807974174566729630225959394283836⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_72_1200 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7388223135082794963154596501701063631292025807974174566729630225959394283836⟩ ⟨false, 0⟩ ⟨false,
  7556301703486832305532044013146108455768285160628898568162495458936058135318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_72_1600 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7556301703486832305532044013146108455768285160628898568162495458936058135318⟩ ⟨false, 0⟩ ⟨false,
  7380046873734353333128020537482625922650869513923714622632123000699137125844⟩ ⟨false,
  176681020821298432435384909024094165307343455420200507193470502947092383336⟩ = true := by
  decide +kernel

theorem b_72_2000 : bothSeg evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7380046873734353333128020537482625922650869513923714622632123000699137125844⟩ ⟨false,
  176681020821298432435384909024094165307343455420200507193470502947092383336⟩ ⟨false,
  7308839744905593003591126043029451914517877412225625333866365595672689627956⟩ ⟨false,
  248548709600621650633391141137620797508110139920428598660570726097573186902⟩ = true := by
  decide +kernel

theorem b_72_2400 : bothLoop evalE (oGrid.idx 72) (oGrid.dm 72) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 72) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7308839744905593003591126043029451914517877412225625333866365595672689627956⟩ ⟨false,
  248548709600621650633391141137620797508110139920428598660570726097573186902⟩ = true := by
  decide +kernel

theorem o_row_72 : oGrid.row evalE 72 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_72_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_72_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_72_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_72_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_72_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_72_2000).1
    (bothLoop_sound b_72_2400).1))))))

theorem n_row_72 : nGrid.row evalE 72 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_72_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_72_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_72_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_72_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_72_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_72_2000).2 (bothLoop_sound b_72_2400).2))))))

theorem b_73_0 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3995023610890127300818787200825815950972576590060871007161526942956587671766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_73_400 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 400 ⟨false,
  3995023610890127300818787200825815950972576590060871007161526942956587671766⟩ ⟨false, 0⟩ ⟨false,
  6440884133653210606497894272536328393503180699310726070360792078935841387300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_73_800 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 800 ⟨false,
  6440884133653210606497894272536328393503180699310726070360792078935841387300⟩ ⟨false, 0⟩ ⟨false,
  7362014790633527828034427372439106077385423828026096556314945456216211618802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_73_1200 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7362014790633527828034427372439106077385423828026096556314945456216211618802⟩ ⟨false, 0⟩ ⟨false,
  7529202868411821134335949803005047903416255221143363683325402200639520509580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_73_1600 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7529202868411821134335949803005047903416255221143363683325402200639520509580⟩ ⟨false, 0⟩ ⟨false,
  7352729509325583085968173675878727618745596367218663420627319398972758658484⟩ ⟨false,
  176879639908825940912697948187115825854652285866292593159163165649515978666⟩ = true := by
  decide +kernel

theorem b_73_2000 : bothSeg evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7352729509325583085968173675878727618745596367218663420627319398972758658484⟩ ⟨false,
  176879639908825940912697948187115825854652285866292593159163165649515978666⟩ ⟨false,
  7281946746982743879648452130330264695108375047811330494525467095651570951164⟩ ⟨false,
  248324285912574071662123921248565241504943011502201290519212760986245444702⟩ = true := by
  decide +kernel

theorem b_73_2400 : bothLoop evalE (oGrid.idx 73) (oGrid.dm 73) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 73) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7281946746982743879648452130330264695108375047811330494525467095651570951164⟩ ⟨false,
  248324285912574071662123921248565241504943011502201290519212760986245444702⟩ = true := by
  decide +kernel

theorem o_row_73 : oGrid.row evalE 73 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_73_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_73_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_73_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_73_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_73_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_73_2000).1
    (bothLoop_sound b_73_2400).1))))))

theorem n_row_73 : nGrid.row evalE 73 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_73_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_73_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_73_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_73_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_73_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_73_2000).2 (bothLoop_sound b_73_2400).2))))))

theorem b_74_0 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3980655513269273184429528346542088552035493177426050270697770001130561040108⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_74_400 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 400 ⟨false,
  3980655513269273184429528346542088552035493177426050270697770001130561040108⟩ ⟨false, 0⟩ ⟨false,
  6418039286652701340322760196789377132217853007427119554943096561002096525426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_74_800 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 800 ⟨false,
  6418039286652701340322760196789377132217853007427119554943096561002096525426⟩ ⟨false, 0⟩ ⟨false,
  7335876315982591013528344997017824136942300611267399585250842915923048392714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_74_1200 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7335876315982591013528344997017824136942300611267399585250842915923048392714⟩ ⟨false, 0⟩ ⟨false,
  7502175418389150728913125154874009491300022219891829737569036596029868481128⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_74_1600 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7502175418389150728913125154874009491300022219891829737569036596029868481128⟩ ⟨false, 0⟩ ⟨false,
  7325485902277019702442725084239361066693122218996025296094672416341459315416⟩ ⟨false,
  177076266695009592715349494148639405477030772848116822318284948914682263910⟩ = true := by
  decide +kernel

theorem b_74_2000 : bothSeg evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7325485902277019702442725084239361066693122218996025296094672416341459315416⟩ ⟨false,
  177076266695009592715349494148639405477030772848116822318284948914682263910⟩ ⟨false,
  7255125157753501463267299938611901698513692457615879038004910161978800549318⟩ ⟨false,
  248100407895824581500389202335834983922398899534240673556361654812035111822⟩ = true := by
  decide +kernel

theorem b_74_2400 : bothLoop evalE (oGrid.idx 74) (oGrid.dm 74) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 74) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7255125157753501463267299938611901698513692457615879038004910161978800549318⟩ ⟨false,
  248100407895824581500389202335834983922398899534240673556361654812035111822⟩ = true := by
  decide +kernel

theorem o_row_74 : oGrid.row evalE 74 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_74_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_74_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_74_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_74_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_74_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_74_2000).1
    (bothLoop_sound b_74_2400).1))))))

theorem n_row_74 : nGrid.row evalE 74 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_74_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_74_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_74_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_74_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_74_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_74_2000).2 (bothLoop_sound b_74_2400).2))))))

theorem b_75_0 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3966329796771499129268058254211785667813600026365104604926618878178817229532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_75_400 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 400 ⟨false,
  3966329796771499129268058254211785667813600026365104604926618878178817229532⟩ ⟨false, 0⟩ ⟨false,
  6395257752211004777870979210207139178317277967412042592701631975061087071092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_75_800 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 800 ⟨false,
  6395257752211004777870979210207139178317277967412042592701631975061087071092⟩ ⟨false, 0⟩ ⟨false,
  7309807569097534021409029569274786322783485001724993873562916027552654035432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_75_1200 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7309807569097534021409029569274786322783485001724993873562916027552654035432⟩ ⟨false, 0⟩ ⟨false,
  7475219145147455494925881514476171766684647720234415251434318420630231627614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_75_1600 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7475219145147455494925881514476171766684647720234415251434318420630231627614⟩ ⟨false, 0⟩ ⟨false,
  7298316086580837858095853912676833338654097436133419424742086507996985904996⟩ ⟨false,
  177271513379359500642794660015374341680120560874392846104712510471815711514⟩ = true := by
  decide +kernel

theorem b_75_2000 : bothSeg evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7298316086580837858095853912676833338654097436133419424742086507996985904996⟩ ⟨false,
  177271513379359500642794660015374341680120560874392846104712510471815711514⟩ ⟨false,
  7228374999603705176649641818369065175028608722466617678140253045182111404424⟩ ⟨false,
  247877293344070629259243103642347786960454036377498515259385257745896370482⟩ = true := by
  decide +kernel

theorem b_75_2400 : bothLoop evalE (oGrid.idx 75) (oGrid.dm 75) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 75) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7228374999603705176649641818369065175028608722466617678140253045182111404424⟩ ⟨false,
  247877293344070629259243103642347786960454036377498515259385257745896370482⟩ = true := by
  decide +kernel

theorem o_row_75 : oGrid.row evalE 75 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_75_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_75_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_75_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_75_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_75_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_75_2000).1
    (bothLoop_sound b_75_2400).1))))))

theorem n_row_75 : nGrid.row evalE 75 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_75_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_75_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_75_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_75_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_75_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_75_2000).2 (bothLoop_sound b_75_2400).2))))))

theorem b_76_0 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3952046364931425039150525924315261621278758463093810696567545027629936537054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_76_400 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 400 ⟨false,
  3952046364931425039150525924315261621278758463093810696567545027629936537054⟩ ⟨false, 0⟩ ⟨false,
  6372539369104392280190701013078829511109127838605321482568839659533453122914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_76_800 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 800 ⟨false,
  6372539369104392280190701013078829511109127838605321482568839659533453122914⟩ ⟨false, 0⟩ ⟨false,
  7283808321066050071121873634835709468077124019186400081030369891652802562236⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_76_1200 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7283808321066050071121873634835709468077124019186400081030369891652802562236⟩ ⟨false, 0⟩ ⟨false,
  7448333796132774807502569752494409175569814030238576969168700874844473919888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_76_1600 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7448333796132774807502569752494409175569814030238576969168700874844473919888⟩ ⟨false, 0⟩ ⟨false,
  7271219657766051170632317465830655463466680308472512494542049273723862004236⟩ ⟨false,
  177465763620416930925258058280904429597395301154698817393357894073481595788⟩ = true := by
  decide +kernel

theorem b_76_2000 : bothSeg evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7271219657766051170632317465830655463466680308472512494542049273723862004236⟩ ⟨false,
  177465763620416930925258058280904429597395301154698817393357894073481595788⟩ ⟨false,
  7201695853038767506230594681815215383444356995294810693168277305599464794936⟩ ⟨false,
  247655794160545804999379801746625052636515390223189770654498532779135894648⟩ = true := by
  decide +kernel

theorem b_76_2400 : bothLoop evalE (oGrid.idx 76) (oGrid.dm 76) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 76) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7201695853038767506230594681815215383444356995294810693168277305599464794936⟩ ⟨false,
  247655794160545804999379801746625052636515390223189770654498532779135894648⟩ = true := by
  decide +kernel

theorem o_row_76 : oGrid.row evalE 76 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_76_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_76_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_76_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_76_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_76_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_76_2000).1
    (bothLoop_sound b_76_2400).1))))))

theorem n_row_76 : nGrid.row evalE 76 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_76_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_76_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_76_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_76_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_76_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_76_2000).2 (bothLoop_sound b_76_2400).2))))))

theorem b_77_0 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3937805022725525757345589926945354725713033430184868745708239214988161808898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_77_400 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 400 ⟨false,
  3937805022725525757345589926945354725713033430184868745708239214988161808898⟩ ⟨false, 0⟩ ⟨false,
  6349883861103352097121776024553980759568279265781387065719012176627680879314⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_77_800 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 800 ⟨false,
  6349883861103352097121776024553980759568279265781387065719012176627680879314⟩ ⟨false, 0⟩ ⟨false,
  7257878320465390223234399811152702829564350922112350915097922976655933409700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_77_1200 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7257878320465390223234399811152702829564350922112350915097922976655933409700⟩ ⟨false, 0⟩ ⟨false,
  7421519029358945712883510078379723591660983048176502839942370108510282408258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_77_1600 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7421519029358945712883510078379723591660983048176502839942370108510282408258⟩ ⟨false, 0⟩ ⟨false,
  7244196151750164153092712641029534913210247536673877997359837201830698574262⟩ ⟨false,
  177658722717499310191050128670289866566069509489948081224753087074605642076⟩ = true := by
  decide +kernel

theorem b_77_2000 : bothSeg evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7244196151750164153092712641029534913210247536673877997359837201830698574262⟩ ⟨false,
  177658722717499310191050128670289866566069509489948081224753087074605642076⟩ ⟨false,
  7175087286215295289143156619993626928517955421825107873845005053760886533698⟩ ⟨false,
  247435110446670536952259110217374774588346036615973283748238557048930549262⟩ = true := by
  decide +kernel

theorem b_77_2400 : bothLoop evalE (oGrid.idx 77) (oGrid.dm 77) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 77) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7175087286215295289143156619993626928517955421825107873845005053760886533698⟩ ⟨false,
  247435110446670536952259110217374774588346036615973283748238557048930549262⟩ = true := by
  decide +kernel

theorem o_row_77 : oGrid.row evalE 77 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_77_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_77_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_77_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_77_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_77_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_77_2000).1
    (bothLoop_sound b_77_2400).1))))))

theorem n_row_77 : nGrid.row evalE 77 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_77_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_77_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_77_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_77_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_77_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_77_2000).2 (bothLoop_sound b_77_2400).2))))))

theorem b_78_0 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3923605726832824271870584726877531510268860393931726065164317195636566812162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_78_400 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 400 ⟨false,
  3923605726832824271870584726877531510268860393931726065164317195636566812162⟩ ⟨false, 0⟩ ⟨false,
  6327291204772441262066450235714773619717497561529613254027710516016572705812⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_78_800 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 800 ⟨false,
  6327291204772441262066450235714773619717497561529613254027710516016572705812⟩ ⟨false, 0⟩ ⟨false,
  7232017593597575195383953020806203542794857495673081876399296143945770412232⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_78_1200 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7232017593597575195383953020806203542794857495673081876399296143945770412232⟩ ⟨false, 0⟩ ⟨false,
  7394774863943133198555450650333729047522605449294283967839350253280581600022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_78_1600 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7394774863943133198555450650333729047522605449294283967839350253280581600022⟩ ⟨false, 0⟩ ⟨false,
  7217246239405550458595599654663811522309813935866621010509050817049367761050⟩ ⟨false,
  177849342164448288924925712395341165473241721713531923743755920954483181496⟩ = true := by
  decide +kernel

theorem b_78_2000 : bothSeg evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7217246239405550458595599654663811522309813935866621010509050817049367761050⟩ ⟨false,
  177849342164448288924925712395341165473241721713531923743755920954483181496⟩ ⟨false,
  7148549977552386044240481962332026101583841823934381040961854926145074466680⟩ ⟨false,
  247214654896095987773596018876861190316900369761320779274981960703760126170⟩ = true := by
  decide +kernel

theorem b_78_2400 : bothLoop evalE (oGrid.idx 78) (oGrid.dm 78) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 78) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7148549977552386044240481962332026101583841823934381040961854926145074466680⟩ ⟨false,
  247214654896095987773596018876861190316900369761320779274981960703760126170⟩ = true := by
  decide +kernel

theorem o_row_78 : oGrid.row evalE 78 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_78_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_78_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_78_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_78_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_78_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_78_2000).1
    (bothLoop_sound b_78_2400).1))))))

theorem n_row_78 : nGrid.row evalE 78 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_78_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_78_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_78_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_78_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_78_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_78_2000).2 (bothLoop_sound b_78_2400).2))))))

theorem b_79_0 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3909448371834298708757680453632152385284648955446377564427032728999783541264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_79_400 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 400 ⟨false,
  3909448371834298708757680453632152385284648955446377564427032728999783541264⟩ ⟨false, 0⟩ ⟨false,
  6304761248514067130562590426558830711156343039612286668365438769528243563700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_79_800 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 800 ⟨false,
  6304761248514067130562590426558830711156343039612286668365438769528243563700⟩ ⟨false, 0⟩ ⟨false,
  7206225928754439144845054422718388175417007354426019425228740838520913845946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_79_1200 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7206225928754439144845054422718388175417007354426019425228740838520913845946⟩ ⟨false, 0⟩ ⟨false,
  7368100987852508180195533591828427670063467913229502484900539773636551233334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_79_1600 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7368100987852508180195533591828427670063467913229502484900539773636551233334⟩ ⟨false, 0⟩ ⟨false,
  7190369002198295747679535394117607311940859137125618814922970737260084078456⟩ ⟨false,
  178038319740839123941287513524605891904171748084229809888449394403295487494⟩ = true := by
  decide +kernel

theorem b_79_2000 : bothSeg evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7190369002198295747679535394117607311940859137125618814922970737260084078456⟩ ⟨false,
  178038319740839123941287513524605891904171748084229809888449394403295487494⟩ ⟨false,
  7122082970721276383995581824910344498982209460888453942198453434891299809332⟩ ⟨false,
  246994704084049872402623348990234278271784097592587726356305438187737760190⟩ = true := by
  decide +kernel

theorem b_79_2400 : bothLoop evalE (oGrid.idx 79) (oGrid.dm 79) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 79) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7122082970721276383995581824910344498982209460888453942198453434891299809332⟩ ⟨false,
  246994704084049872402623348990234278271784097592587726356305438187737760190⟩ = true := by
  decide +kernel

theorem o_row_79 : oGrid.row evalE 79 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_79_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_79_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_79_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_79_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_79_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_79_2000).1
    (bothLoop_sound b_79_2400).1))))))

theorem n_row_79 : nGrid.row evalE 79 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_79_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_79_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_79_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_79_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_79_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_79_2000).2 (bothLoop_sound b_79_2400).2))))))

theorem b_80_0 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3895332855693074370155164113234526739934140532190200316662587440531343787796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_80_400 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 400 ⟨false,
  3895332855693074370155164113234526739934140532190200316662587440531343787796⟩ ⟨false, 0⟩ ⟨false,
  6282293912818559116506044901642355745247697266317327208922863691022125613340⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_80_800 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 800 ⟨false,
  6282293912818559116506044901642355745247697266317327208922863691022125613340⟩ ⟨false, 0⟩ ⟨false,
  7180503256711413992365948905275382942623071802657923330734554104411615861648⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_80_1200 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7180503256711413992365948905275382942623071802657923330734554104411615861648⟩ ⟨false, 0⟩ ⟨false,
  7341497293328895863180350007664070983255808025620782464348561959569873610846⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_80_1600 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7341497293328895863180350007664070983255808025620782464348561959569873610846⟩ ⟨false, 0⟩ ⟨false,
  7163564672215402686612148441598451565407994106825653503304107688704938609978⟩ ⟨false,
  178226478341121501193529299370535550662538838474768105680843964374749136214⟩ = true := by
  decide +kernel

theorem b_80_2000 : bothSeg evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7163564672215402686612148441598451565407994106825653503304107688704938609978⟩ ⟨false,
  178226478341121501193529299370535550662538838474768105680843964374749136214⟩ ⟨false,
  7095686518204108062571231536386302313652568343538012800615355656702075854522⟩ ⟨false,
  246776520208179283372528783774396049371508133222723046531573964367836256406⟩ = true := by
  decide +kernel

theorem b_80_2400 : bothLoop evalE (oGrid.idx 80) (oGrid.dm 80) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 80) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7095686518204108062571231536386302313652568343538012800615355656702075854522⟩ ⟨false,
  246776520208179283372528783774396049371508133222723046531573964367836256406⟩ = true := by
  decide +kernel

theorem o_row_80 : oGrid.row evalE 80 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_80_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_80_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_80_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_80_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_80_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_80_2000).1
    (bothLoop_sound b_80_2400).1))))))

theorem n_row_80 : nGrid.row evalE 80 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_80_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_80_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_80_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_80_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_80_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_80_2000).2 (bothLoop_sound b_80_2400).2))))))

theorem b_81_0 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3881259044933368581065823539015412006970559685191216388175133335259945433320⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_81_400 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 400 ⟨false,
  3881259044933368581065823539015412006970559685191216388175133335259945433320⟩ ⟨false, 0⟩ ⟨false,
  6259888939865577520276704705583387660599157752091923446342293288143436789532⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_81_800 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 800 ⟨false,
  6259888939865577520276704705583387660599157752091923446342293288143436789532⟩ ⟨false, 0⟩ ⟨false,
  7154849376809649100849394311575248898343513096989915513319944000947709817366⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_81_1200 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7154849376809649100849394311575248898343513096989915513319944000947709817366⟩ ⟨false, 0⟩ ⟨false,
  7314963495084570437930455326076584970353964742759698624327772262699405309898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_81_1600 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7314963495084570437930455326076584970353964742759698624327772262699405309898⟩ ⟨false, 0⟩ ⟨false,
  7136832907157651123625565037567752674619063450321849595405905228927739776526⟩ ⟨false,
  178413469135435316689670612008821329803047233739992119582258337638573957184⟩ = true := by
  decide +kernel

theorem b_81_2000 : bothSeg evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7136832907157651123625565037567752674619063450321849595405905228927739776526⟩ ⟨false,
  178413469135435316689670612008821329803047233739992119582258337638573957184⟩ ⟨false,
  7069360275016148293549553133403148638621822369080928441597689362079363879396⟩ ⟨false,
  246559316766172404488163680013209051243132973383430664808038532248578165362⟩ = true := by
  decide +kernel

theorem b_81_2400 : bothLoop evalE (oGrid.idx 81) (oGrid.dm 81) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 81) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7069360275016148293549553133403148638621822369080928441597689362079363879396⟩ ⟨false,
  246559316766172404488163680013209051243132973383430664808038532248578165362⟩ = true := by
  decide +kernel

theorem o_row_81 : oGrid.row evalE 81 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_81_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_81_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_81_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_81_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_81_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_81_2000).1
    (bothLoop_sound b_81_2400).1))))))

theorem n_row_81 : nGrid.row evalE 81 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_81_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_81_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_81_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_81_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_81_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_81_2000).2 (bothLoop_sound b_81_2400).2))))))

theorem b_82_0 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3867226842084193117933894072204750005397548151174152546960581949953289041504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_82_400 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 400 ⟨false,
  3867226842084193117933894072204750005397548151174152546960581949953289041504⟩ ⟨false, 0⟩ ⟨false,
  6237546243106582392149320594642038670147725748342552711212884664000924932690⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_82_800 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 800 ⟨false,
  6237546243106582392149320594642038670147725748342552711212884664000924932690⟩ ⟨false, 0⟩ ⟨false,
  7129264134210644454935669588769079118157454339088900994180692607555830009144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_82_1200 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7129264134210644454935669588769079118157454339088900994180692607555830009144⟩ ⟨false, 0⟩ ⟨false,
  7288499359264233368727280410096793606882394641338494981088537146084006079980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_82_1600 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7288499359264233368727280410096793606882394641338494981088537146084006079980⟩ ⟨false, 0⟩ ⟨false,
  7110173795889577578650253612694958117641595799582869872964440917032851558506⟩ ⟨false,
  178598787415817651973625584479368263819613815173950305147972976481747822712⟩ = true := by
  decide +kernel

theorem b_82_2000 : bothSeg evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7110173795889577578650253612694958117641595799582869872964440917032851558506⟩ ⟨false,
  178598787415817651973625584479368263819613815173950305147972976481747822712⟩ ⟨false,
  7043104329149751204404040630274929273048227213256510893600467116915080236572⟩ ⟨false,
  246343035212745216942068387528271567059387874810791110056653989117448968088⟩ = true := by
  decide +kernel

theorem b_82_2400 : bothLoop evalE (oGrid.idx 82) (oGrid.dm 82) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 82) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7043104329149751204404040630274929273048227213256510893600467116915080236572⟩ ⟨false,
  246343035212745216942068387528271567059387874810791110056653989117448968088⟩ = true := by
  decide +kernel

theorem o_row_82 : oGrid.row evalE 82 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_82_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_82_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_82_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_82_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_82_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_82_2000).1
    (bothLoop_sound b_82_2400).1))))))

theorem n_row_82 : nGrid.row evalE 82 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_82_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_82_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_82_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_82_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_82_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_82_2000).2 (bothLoop_sound b_82_2400).2))))))

theorem b_83_0 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3853236066102345822101992710125397762681513377506110388271473572489154338560⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_83_400 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 400 ⟨false,
  3853236066102345822101992710125397762681513377506110388271473572489154338560⟩ ⟨false, 0⟩ ⟨false,
  6215265567951178514836842562538130160609898040511827560858209693640752530024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_83_800 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 800 ⟨false,
  6215265567951178514836842562538130160609898040511827560858209693640752530024⟩ ⟨false, 0⟩ ⟨false,
  7103747295229081918204928770697265339518186671586403027134509222976192756570⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_83_1200 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7103747295229081918204928770697265339518186671586403027134509222976192756570⟩ ⟨false, 0⟩ ⟨false,
  7262104590983078370450929918627585801122268668546014757787933562991463487028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_83_1600 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7262104590983078370450929918627585801122268668546014757787933562991463487028⟩ ⟨false, 0⟩ ⟨false,
  7083587055904579797541917733773486240867748618798928045618834728331795618824⟩ ⟨false,
  178781978608147130723810629042530237156865671503233208187138315891532577344⟩ = true := by
  decide +kernel

theorem b_83_2000 : bothSeg evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7083587055904579797541917733773486240867748618798928045618834728331795618824⟩ ⟨false,
  178781978608147130723810629042530237156865671503233208187138315891532577344⟩ ⟨false,
  7016918396901628348480638840034506175402274723462081735263027173703943508086⟩ ⟨false,
  246126737883305246697313745402471008663514074805800716096489923458294451546⟩ = true := by
  decide +kernel

theorem b_83_2400 : bothLoop evalE (oGrid.idx 83) (oGrid.dm 83) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 83) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7016918396901628348480638840034506175402274723462081735263027173703943508086⟩ ⟨false,
  246126737883305246697313745402471008663514074805800716096489923458294451546⟩ = true := by
  decide +kernel

theorem o_row_83 : oGrid.row evalE 83 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_83_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_83_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_83_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_83_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_83_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_83_2000).1
    (bothLoop_sound b_83_2400).1))))))

theorem n_row_83 : nGrid.row evalE 83 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_83_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_83_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_83_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_83_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_83_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_83_2000).2 (bothLoop_sound b_83_2400).2))))))

end SandierSerfaty.CertData.Box
