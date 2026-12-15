/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 408–419

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_408_0 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 408) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  982321880259671542787376455563247023003890345752458355233525025579646475672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_408_400 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 408) oGrid.kl oGrid.kr 400 400 ⟨false,
  982321880259671542787376455563247023003890345752458355233525025579646475672⟩ ⟨false, 0⟩ ⟨false,
  1563129348064792001673757171254179853147362301215356692280921327531233571130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_408_800 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 408) oGrid.kl oGrid.kr 400 800 ⟨false,
  1563129348064792001673757171254179853147362301215356692280921327531233571130⟩ ⟨false, 0⟩ ⟨false,
  1727062243244963727089051450099296528614775507425791134094947491473625305574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_408_1200 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 408) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1727062243244963727089051450099296528614775507425791134094947491473625305574⟩ ⟨false, 0⟩ ⟨false,
  1667637402112853791339581393909183861730429455940552275987904988349359855224⟩ ⟨false,
  62289582367490995375948922719588708170829468294972581657460371914391416458⟩ = true := by
  decide +kernel

theorem b_408_1600 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 408) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1667637402112853791339581393909183861730429455940552275987904988349359855224⟩ ⟨false,
  62289582367490995375948922719588708170829468294972581657460371914391416458⟩ ⟨false,
  1545093247040100298510204821641979136755466658360306912627451004950319420932⟩ ⟨false,
  184833737440244488205325494986793433145792265875217945017914355313431850750⟩ = true := by
  decide +kernel

theorem b_408_2000 : bothSeg evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 408) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1545093247040100298510204821641979136755466658360306912627451004950319420932⟩ ⟨false,
  184833737440244488205325494986793433145792265875217945017914355313431850750⟩ ⟨false,
  1546164301068882200155029405100922218008525068894017906652634566168592507534⟩ ⟨false,
  191770586993357561525790858452093769841757794298652760490995694328448439944⟩ = true := by
  decide +kernel

theorem b_408_2400 : bothLoop evalE (oGrid.idx 408) (oGrid.dm 408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 408) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1546164301068882200155029405100922218008525068894017906652634566168592507534⟩ ⟨false,
  191770586993357561525790858452093769841757794298652760490995694328448439944⟩ = true := by
  decide +kernel

theorem o_row_408 : oGrid.row evalE 408 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_408_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_408_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_408_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_408_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_408_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_408_2000).1
    (bothLoop_sound b_408_2400).1))))))

theorem n_row_408 : nGrid.row evalE 408 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_408_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_408_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_408_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_408_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_408_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_408_2000).2 (bothLoop_sound b_408_2400).2))))))

theorem b_409_0 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 409) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  977365278892850052731055577938451853103830555825333449474305044312027437554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_409_400 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 409) oGrid.kl oGrid.kr 400 400 ⟨false,
  977365278892850052731055577938451853103830555825333449474305044312027437554⟩ ⟨false, 0⟩ ⟨false,
  1554982063531874521939406081082233724529248068116934949156463292962426465188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_409_800 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 409) oGrid.kl oGrid.kr 400 800 ⟨false,
  1554982063531874521939406081082233724529248068116934949156463292962426465188⟩ ⟨false, 0⟩ ⟨false,
  1717606326889606565962185444003099294447223400796872843312034669316455013418⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_409_1200 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 409) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1717606326889606565962185444003099294447223400796872843312034669316455013418⟩ ⟨false, 0⟩ ⟨false,
  1657581744800656648873424820321663951554310952566807706895229215471492497762⟩ ⟨false,
  62795079924003957944322780242879784167606948312164390805703119045808129254⟩ = true := by
  decide +kernel

theorem b_409_1600 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 409) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1657581744800656648873424820321663951554310952566807706895229215471492497762⟩ ⟨false,
  62795079924003957944322780242879784167606948312164390805703119045808129254⟩ ⟨false,
  1535634294800701115275948529038760839939404225153386732064106619366909440990⟩ ⟨false,
  184742529923959491541799071525782895782513675725585365636825715150391186026⟩ = true := by
  decide +kernel

theorem b_409_2000 : bothSeg evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 409) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1535634294800701115275948529038760839939404225153386732064106619366909440990⟩ ⟨false,
  184742529923959491541799071525782895782513675725585365636825715150391186026⟩ ⟨false,
  1536724606240655604316338547279578256298409970915174272973634920751237146226⟩ ⟨false,
  191677115723086460603702701060180734619390863199153116235360992532375126902⟩ = true := by
  decide +kernel

theorem b_409_2400 : bothLoop evalE (oGrid.idx 409) (oGrid.dm 409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 409) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1536724606240655604316338547279578256298409970915174272973634920751237146226⟩ ⟨false,
  191677115723086460603702701060180734619390863199153116235360992532375126902⟩ = true := by
  decide +kernel

theorem o_row_409 : oGrid.row evalE 409 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_409_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_409_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_409_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_409_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_409_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_409_2000).1
    (bothLoop_sound b_409_2400).1))))))

theorem n_row_409 : nGrid.row evalE 409 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_409_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_409_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_409_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_409_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_409_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_409_2000).2 (bothLoop_sound b_409_2400).2))))))

theorem b_410_0 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 410) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  972426180479066762190035180166083551414512291627734375504888918583886534958⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_410_400 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 410) oGrid.kl oGrid.kr 400 400 ⟨false,
  972426180479066762190035180166083551414512291627734375504888918583886534958⟩ ⟨false, 0⟩ ⟨false,
  1546863415755238975094532887361192928894223743990324399636472713056654420682⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_410_800 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 410) oGrid.kl oGrid.kr 400 800 ⟨false,
  1546863415755238975094532887361192928894223743990324399636472713056654420682⟩ ⟨false, 0⟩ ⟨false,
  1708183966094308993087980901214688171803921503314085481302531487986245898762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_410_1200 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 410) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1708183966094308993087980901214688171803921503314085481302531487986245898762⟩ ⟨false, 0⟩ ⟨false,
  1647562555709005815736763183352689147826716348469950821755718799650227601638⟩ ⟨false,
  63299343809105312966942045716161377722288290813670982323084794897019757402⟩ = true := by
  decide +kernel

theorem b_410_1600 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 410) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1647562555709005815736763183352689147826716348469950821755718799650227601638⟩ ⟨false,
  63299343809105312966942045716161377722288290813670982323084794897019757402⟩ ⟨false,
  1526211454253949378762526182819744977710577943299169547842241313861172496222⟩ ⟨false,
  184650445264161749941179046249105547838426695984452256236562280686074862818⟩ = true := by
  decide +kernel

theorem b_410_2000 : bothSeg evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 410) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1526211454253949378762526182819744977710577943299169547842241313861172496222⟩ ⟨false,
  184650445264161749941179046249105547838426695984452256236562280686074862818⟩ ⟨false,
  1527321450710863384944316037894324756405223942925786966679626689734911494826⟩ ⟨false,
  191582499041102708133342483985781878095314139857771617379059723076304182350⟩ = true := by
  decide +kernel

theorem b_410_2400 : bothLoop evalE (oGrid.idx 410) (oGrid.dm 410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 410) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1527321450710863384944316037894324756405223942925786966679626689734911494826⟩ ⟨false,
  191582499041102708133342483985781878095314139857771617379059723076304182350⟩ = true := by
  decide +kernel

theorem o_row_410 : oGrid.row evalE 410 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_410_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_410_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_410_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_410_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_410_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_410_2000).1
    (bothLoop_sound b_410_2400).1))))))

theorem n_row_410 : nGrid.row evalE 410 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_410_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_410_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_410_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_410_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_410_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_410_2000).2 (bothLoop_sound b_410_2400).2))))))

theorem b_411_0 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 411) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  967504539700447852436417391074006258188069684080692758494976898627248312024⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_411_400 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 411) oGrid.kl oGrid.kr 400 400 ⟨false,
  967504539700447852436417391074006258188069684080692758494976898627248312024⟩ ⟨false, 0⟩ ⟨false,
  1538773301325292389988079915580693228423792112463185879070662767913562607244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_411_800 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 411) oGrid.kl oGrid.kr 400 800 ⟨false,
  1538773301325292389988079915580693228423792112463185879070662767913562607244⟩ ⟨false, 0⟩ ⟨false,
  1698794966499803619236874235633857693704410847619200250906435176706467126764⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_411_1200 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 411) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1698794966499803619236874235633857693704410847619200250906435176706467126764⟩ ⟨false, 0⟩ ⟨false,
  1637579910439032725986007321680204171434041335648296083018198526526095281404⟩ ⟨false,
  63802551953045492552474107961404530093733997263254282721512424856689040306⟩ = true := by
  decide +kernel

theorem b_411_1600 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 411) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1637579910439032725986007321680204171434041335648296083018198526526095281404⟩ ⟨false,
  63802551953045492552474107961404530093733997263254282721512424856689040306⟩ ⟨false,
  1516824469124934498498478297453689648665171964480410605557115110865217582166⟩ ⟨false,
  184557993267143720040003132187919052862603368431139760182595840517566739544⟩ = true := by
  decide +kernel

theorem b_411_2000 : bothSeg evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 411) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1516824469124934498498478297453689648665171964480410605557115110865217582166⟩ ⟨false,
  184557993267143720040003132187919052862603368431139760182595840517566739544⟩ ⟨false,
  1517954636932446007599352605347166479080642032594779196919640686912666544360⟩ ⟨false,
  191486696494675811789795655619193463740493319422859122975839318814848639152⟩ = true := by
  decide +kernel

theorem b_411_2400 : bothLoop evalE (oGrid.idx 411) (oGrid.dm 411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 411) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1517954636932446007599352605347166479080642032594779196919640686912666544360⟩ ⟨false,
  191486696494675811789795655619193463740493319422859122975839318814848639152⟩ = true := by
  decide +kernel

theorem o_row_411 : oGrid.row evalE 411 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_411_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_411_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_411_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_411_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_411_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_411_2000).1
    (bothLoop_sound b_411_2400).1))))))

theorem n_row_411 : nGrid.row evalE 411 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_411_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_411_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_411_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_411_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_411_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_411_2000).2 (bothLoop_sound b_411_2400).2))))))

theorem b_412_0 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 412) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  962600310125588423915206546144510955782705942406059642115238516095695105698⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_412_400 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 412) oGrid.kl oGrid.kr 400 400 ⟨false,
  962600310125588423915206546144510955782705942406059642115238516095695105698⟩ ⟨false, 0⟩ ⟨false,
  1530711678122225281867852265348089206558415036842616245735936095562400458000⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_412_800 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 412) oGrid.kl oGrid.kr 400 800 ⟨false,
  1530711678122225281867852265348089206558415036842616245735936095562400458000⟩ ⟨false, 0⟩ ⟨false,
  1689439364788148836080696928528387442709734272694222420906869318040505133422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_412_1200 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 412) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1689439364788148836080696928528387442709734272694222420906869318040505133422⟩ ⟨false, 0⟩ ⟨false,
  1627633928025957073877735879419412482023120709613320374206552696104271385084⟩ ⟨false,
  64304934879354474612364533325536704414285023587726747793768685459522960064⟩ = true := by
  decide +kernel

theorem b_412_1600 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 412) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1627633928025957073877735879419412482023120709613320374206552696104271385084⟩ ⟨false,
  64304934879354474612364533325536704414285023587726747793768685459522960064⟩ ⟨false,
  1507473328244537964155436260954888515280214026372571101895860707938769470736⟩ ⟨false,
  184465534660773584334664151790060671157191706828476020104460673625024874412⟩ = true := by
  decide +kernel

theorem b_412_2000 : bothSeg evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 412) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1507473328244537964155436260954888515280214026372571101895860707938769470736⟩ ⟨false,
  184465534660773584334664151790060671157191706828476020104460673625024874412⟩ ⟨false,
  1508624175936011749274632022373087313512509100289592797547523378165382779752⟩ ⟨false,
  191390430529072626901107826476318805038145957240309313837244975008805063870⟩ = true := by
  decide +kernel

theorem b_412_2400 : bothLoop evalE (oGrid.idx 412) (oGrid.dm 412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 412) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1508624175936011749274632022373087313512509100289592797547523378165382779752⟩ ⟨false,
  191390430529072626901107826476318805038145957240309313837244975008805063870⟩ = true := by
  decide +kernel

theorem o_row_412 : oGrid.row evalE 412 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_412_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_412_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_412_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_412_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_412_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_412_2000).1
    (bothLoop_sound b_412_2400).1))))))

theorem n_row_412 : nGrid.row evalE 412 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_412_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_412_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_412_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_412_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_412_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_412_2000).2 (bothLoop_sound b_412_2400).2))))))

theorem b_413_0 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 413) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  957713447237217873952334342722120459361400456454044795445904381204842561458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_413_400 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 413) oGrid.kl oGrid.kr 400 400 ⟨false,
  957713447237217873952334342722120459361400456454044795445904381204842561458⟩ ⟨false, 0⟩ ⟨false,
  1522678453849001704961193882198382298770384247841127247211673079891199805986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_413_800 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 413) oGrid.kl oGrid.kr 400 800 ⟨false,
  1522678453849001704961193882198382298770384247841127247211673079891199805986⟩ ⟨false, 0⟩ ⟨false,
  1680117059371363231138761882295764984009038708356205047486029855217210136944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_413_1200 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 413) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1680117059371363231138761882295764984009038708356205047486029855217210136944⟩ ⟨false, 0⟩ ⟨false,
  1617724608961640743165365573897697579924816656209684402892532871063093103814⟩ ⟨false,
  64805894014278263345393358382311619823341161850451243884337950928093179638⟩ = true := by
  decide +kernel

theorem b_413_1600 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 413) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1617724608961640743165365573897697579924816656209684402892532871063093103814⟩ ⟨false,
  64805894014278263345393358382311619823341161850451243884337950928093179638⟩ ⟨false,
  1498157913597713979972294381952977298786213594602743791896676399566448563838⟩ ⟨false,
  184372589378205026538464550327031900961944223457391854880194422424737719614⟩ = true := by
  decide +kernel

theorem b_413_2000 : bothSeg evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 413) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1498157913597713979972294381952977298786213594602743791896676399566448563838⟩ ⟨false,
  184372589378205026538464550327031900961944223457391854880194422424737719614⟩ ⟨false,
  1499330020998123461319649566000300148644030956710863944458075216114385565808⟩ ⟨false,
  191293435569489204086930338382791017294127844555444992879094996122066286034⟩ = true := by
  decide +kernel

theorem b_413_2400 : bothLoop evalE (oGrid.idx 413) (oGrid.dm 413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 413) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1499330020998123461319649566000300148644030956710863944458075216114385565808⟩ ⟨false,
  191293435569489204086930338382791017294127844555444992879094996122066286034⟩ = true := by
  decide +kernel

theorem o_row_413 : oGrid.row evalE 413 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_413_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_413_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_413_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_413_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_413_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_413_2000).1
    (bothLoop_sound b_413_2400).1))))))

theorem n_row_413 : nGrid.row evalE 413 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_413_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_413_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_413_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_413_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_413_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_413_2000).2 (bothLoop_sound b_413_2400).2))))))

theorem b_414_0 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 414) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  952843903976893042607857409255442778120253127099554518084484229013097732724⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_414_400 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 414) oGrid.kl oGrid.kr 400 400 ⟨false,
  952843903976893042607857409255442778120253127099554518084484229013097732724⟩ ⟨false, 0⟩ ⟨false,
  1514673570345412359553125602875536506190465546909067199739079694426154102126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_414_800 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 414) oGrid.kl oGrid.kr 400 800 ⟨false,
  1514673570345412359553125602875536506190465546909067199739079694426154102126⟩ ⟨false, 0⟩ ⟨false,
  1670827915595492642945251119934005167067271320105636678632622480993597996310⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_414_1200 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 414) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1670827915595492642945251119934005167067271320105636678632622480993597996310⟩ ⟨false, 0⟩ ⟨false,
  1607852123035320740368039851060172547205770521549620694904259246019550331332⟩ ⟨false,
  65305001478567044238532889627836360796413452103019261283015690344339253652⟩ = true := by
  decide +kernel

theorem b_414_1600 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 414) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1607852123035320740368039851060172547205770521549620694904259246019550331332⟩ ⟨false,
  65305001478567044238532889627836360796413452103019261283015690344339253652⟩ ⟨false,
  1488878219876350821388826589695681065132305729121337705507357871222112474914⟩ ⟨false,
  184278904637536963217746150992327842869878244531302250679917065141777110070⟩ = true := by
  decide +kernel

theorem b_414_2000 : bothSeg evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 414) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1488878219876350821388826589695681065132305729121337705507357871222112474914⟩ ⟨false,
  184278904637536963217746150992327842869878244531302250679917065141777110070⟩ ⟨false,
  1490072220578440444253334516551990742201393802015151446675325081210500856648⟩ ⟨false,
  191194622838201199951314663929791435342058658094225934982515230655853526116⟩ = true := by
  decide +kernel

theorem b_414_2400 : bothLoop evalE (oGrid.idx 414) (oGrid.dm 414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 414) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1490072220578440444253334516551990742201393802015151446675325081210500856648⟩ ⟨false,
  191194622838201199951314663929791435342058658094225934982515230655853526116⟩ = true := by
  decide +kernel

theorem o_row_414 : oGrid.row evalE 414 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_414_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_414_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_414_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_414_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_414_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_414_2000).1
    (bothLoop_sound b_414_2400).1))))))

theorem n_row_414 : nGrid.row evalE 414 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_414_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_414_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_414_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_414_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_414_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_414_2000).2 (bothLoop_sound b_414_2400).2))))))

theorem b_415_0 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 415) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  947991635099390980748717908555121336427309624365223751868921622172758822638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_415_400 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 415) oGrid.kl oGrid.kr 400 400 ⟨false,
  947991635099390980748717908555121336427309624365223751868921622172758822638⟩ ⟨false, 0⟩ ⟨false,
  1506696950934055282299325246078177527326561807234537253519062373398060806926⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_415_800 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 415) oGrid.kl oGrid.kr 400 800 ⟨false,
  1506696950934055282299325246078177527326561807234537253519062373398060806926⟩ ⟨false, 0⟩ ⟨false,
  1661571876184615003208513079052130089006430907952856652638673447371275200070⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_415_1200 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 415) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1661571876184615003208513079052130089006430907952856652638673447371275200070⟩ ⟨false, 0⟩ ⟨false,
  1598016320803656202515272639471622020835421530905980028208654762517347455848⟩ ⟨false,
  65803079412488041617417134033364260358311844159842376335547166864129789656⟩ = true := by
  decide +kernel

theorem b_415_1600 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 415) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1598016320803656202515272639471622020835421530905980028208654762517347455848⟩ ⟨false,
  65803079412488041617417134033364260358311844159842376335547166864129789656⟩ ⟨false,
  1479633945019056459129394387201667788832362825546048013374515943577090873076⟩ ⟨false,
  184185455197087785003295386303318492361370549519774391169685985804386372428⟩ = true := by
  decide +kernel

theorem b_415_2000 : bothSeg evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 415) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1479633945019056459129394387201667788832362825546048013374515943577090873076⟩ ⟨false,
  184185455197087785003295386303318492361370549519774391169685985804386372428⟩ ⟨false,
  1480850518596212596527821083605356575694053634832705614406227223126422021228⟩ ⟨false,
  191095513638476651195661936956713474973505144459564318861286463414295434712⟩ = true := by
  decide +kernel

theorem b_415_2400 : bothLoop evalE (oGrid.idx 415) (oGrid.dm 415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 415) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1480850518596212596527821083605356575694053634832705614406227223126422021228⟩ ⟨false,
  191095513638476651195661936956713474973505144459564318861286463414295434712⟩ = true := by
  decide +kernel

theorem o_row_415 : oGrid.row evalE 415 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_415_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_415_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_415_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_415_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_415_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_415_2000).1
    (bothLoop_sound b_415_2400).1))))))

theorem n_row_415 : nGrid.row evalE 415 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_415_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_415_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_415_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_415_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_415_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_415_2000).2 (bothLoop_sound b_415_2400).2))))))

theorem b_416_0 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 416) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  943156593901505022066069166639764020925674128754582476082022368159467084440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_416_400 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 416) oGrid.kl oGrid.kr 400 400 ⟨false,
  943156593901505022066069166639764020925674128754582476082022368159467084440⟩ ⟨false, 0⟩ ⟨false,
  1498748525556217834839540188491795665768627781645547213331767084216572704502⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_416_800 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 416) oGrid.kl oGrid.kr 400 800 ⟨false,
  1498748525556217834839540188491795665768627781645547213331767084216572704502⟩ ⟨false, 0⟩ ⟨false,
  1652348924521709326159228671861943035136481550505258443535824297638686231938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_416_1200 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 416) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1652348924521709326159228671861943035136481550505258443535824297638686231938⟩ ⟨false, 0⟩ ⟨false,
  1588217605930417329171785681788333830615421304269529444289458006360167367542⟩ ⟨false,
  66298838328684722246250732313289158457716197109247330856789674902665720186⟩ = true := by
  decide +kernel

theorem b_416_1600 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 416) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1588217605930417329171785681788333830615421304269529444289458006360167367542⟩ ⟨false,
  66298838328684722246250732313289158457716197109247330856789674902665720186⟩ ⟨false,
  1470425452516160887829766272922379135194967853068548526493283721483050043238⟩ ⟨false,
  184090991742941163588270141179243853878169648310228248652963959779783044490⟩ = true := by
  decide +kernel

theorem b_416_2000 : bothSeg evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 416) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1470425452516160887829766272922379135194967853068548526493283721483050043238⟩ ⟨false,
  184090991742941163588270141179243853878169648310228248652963959779783044490⟩ ⟨false,
  1471665344305079911053240366876239397221751947267164399804465253249981483568⟩ ⟨false,
  190995348031250758782544667382623286255418755457902258445500450850650071962⟩ = true := by
  decide +kernel

theorem b_416_2400 : bothLoop evalE (oGrid.idx 416) (oGrid.dm 416) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 416) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1471665344305079911053240366876239397221751947267164399804465253249981483568⟩ ⟨false,
  190995348031250758782544667382623286255418755457902258445500450850650071962⟩ = true := by
  decide +kernel

theorem o_row_416 : oGrid.row evalE 416 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_416_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_416_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_416_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_416_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_416_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_416_2000).1
    (bothLoop_sound b_416_2400).1))))))

theorem n_row_416 : nGrid.row evalE 416 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_416_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_416_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_416_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_416_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_416_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_416_2000).2 (bothLoop_sound b_416_2400).2))))))

theorem b_417_0 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 417) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  938338735607564218595529480322614414612587842606373011610399390074130648464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_417_400 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 417) oGrid.kl oGrid.kr 400 400 ⟨false,
  938338735607564218595529480322614414612587842606373011610399390074130648464⟩ ⟨false, 0⟩ ⟨false,
  1490828233129530931712222709670821987629451977359137312869426689836543132962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_417_800 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 417) oGrid.kl oGrid.kr 400 800 ⟨false,
  1490828233129530931712222709670821987629451977359137312869426689836543132962⟩ ⟨false, 0⟩ ⟨false,
  1643158896736336597451357141059427168631430008542594033823545100863567556092⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_417_1200 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 417) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1643158896736336597451357141059427168631430008542594033823545100863567556092⟩ ⟨false, 0⟩ ⟨false,
  1578455686949440269252245190026198666985883722538165721495894704255484763688⟩ ⟨false,
  66792645804348816978573569838166708437883466520005716417640294089015184162⟩ = true := by
  decide +kernel

theorem b_417_1600 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 417) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1578455686949440269252245190026198666985883722538165721495894704255484763688⟩ ⟨false,
  66792645804348816978573569838166708437883466520005716417640294089015184162⟩ ⟨false,
  1461252300199020481309717303696796786079688511463673399355762808950028782282⟩ ⟨false,
  183996032554768604921101456167568589344078677594498038557772189394471165568⟩ = true := by
  decide +kernel

theorem b_417_2000 : bothSeg evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 417) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1461252300199020481309717303696796786079688511463673399355762808950028782282⟩ ⟨false,
  183996032554768604921101456167568589344078677594498038557772189394471165568⟩ ⟨false,
  1462516301861720377022771497522909053749136091476250909229033774818087348422⟩ ⟨false,
  190893413166669914121869448973687488175296641240474199588260302450392909542⟩ = true := by
  decide +kernel

theorem b_417_2400 : bothLoop evalE (oGrid.idx 417) (oGrid.dm 417) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 417) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1462516301861720377022771497522909053749136091476250909229033774818087348422⟩ ⟨false,
  190893413166669914121869448973687488175296641240474199588260302450392909542⟩ = true := by
  decide +kernel

theorem o_row_417 : oGrid.row evalE 417 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_417_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_417_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_417_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_417_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_417_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_417_2000).1
    (bothLoop_sound b_417_2400).1))))))

theorem n_row_417 : nGrid.row evalE 417 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_417_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_417_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_417_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_417_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_417_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_417_2000).2 (bothLoop_sound b_417_2400).2))))))

theorem b_418_0 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 418) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  933538015349807040276176717200048490801682825979511757901635702797615826052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_418_400 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 418) oGrid.kl oGrid.kr 400 400 ⟨false,
  933538015349807040276176717200048490801682825979511757901635702797615826052⟩ ⟨false, 0⟩ ⟨false,
  1482935993810071872693037832544298123336419006243393716876256200729190433454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_418_800 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 418) oGrid.kl oGrid.kr 400 800 ⟨false,
  1482935993810071872693037832544298123336419006243393716876256200729190433454⟩ ⟨false, 0⟩ ⟨false,
  1634001757743719736634447216236824716907329239359964218558955304333219724316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_418_1200 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 418) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1634001757743719736634447216236824716907329239359964218558955304333219724316⟩ ⟨false, 0⟩ ⟨false,
  1568730702854394417510280533621058582903121069903803312310878186341910789780⟩ ⟨false,
  67284362128807753327383494054318607313003824043419662312257337246600208918⟩ = true := by
  decide +kernel

theorem b_418_1600 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 418) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1568730702854394417510280533621058582903121069903803312310878186341910789780⟩ ⟨false,
  67284362128807753327383494054318607313003824043419662312257337246600208918⟩ ⟨false,
  1452114478035019032864320035183686593104827735637778273243253991636908371590⟩ ⟨false,
  183900586948183137973343992491690597111297158309444701379881531951602627108⟩ = true := by
  decide +kernel

theorem b_418_2000 : bothSeg evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 418) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1452114478035019032864320035183686593104827735637778273243253991636908371590⟩ ⟨false,
  183900586948183137973343992491690597111297158309444701379881531951602627108⟩ ⟨false,
  1453403412169594461053873444954207148423891381172653186739839391891377157104⟩ ⟨false,
  190789931103481622595794100343128049837910446949945335920984218905308251994⟩ = true := by
  decide +kernel

theorem b_418_2400 : bothLoop evalE (oGrid.idx 418) (oGrid.dm 418) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 418) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1453403412169594461053873444954207148423891381172653186739839391891377157104⟩ ⟨false,
  190789931103481622595794100343128049837910446949945335920984218905308251994⟩ = true := by
  decide +kernel

theorem o_row_418 : oGrid.row evalE 418 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_418_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_418_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_418_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_418_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_418_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_418_2000).1
    (bothLoop_sound b_418_2400).1))))))

theorem n_row_418 : nGrid.row evalE 418 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_418_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_418_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_418_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_418_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_418_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_418_2000).2 (bothLoop_sound b_418_2400).2))))))

theorem b_419_0 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 419) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  928754386808588908719317452986104648384504854794269551482640658682329589800⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_419_400 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 419) oGrid.kl oGrid.kr 400 400 ⟨false,
  928754386808588908719317452986104648384504854794269551482640658682329589800⟩ ⟨false, 0⟩ ⟨false,
  1475071738755861427676226334434664109420678015623371402338868736946704352156⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_419_800 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 419) oGrid.kl oGrid.kr 400 800 ⟨false,
  1475071738755861427676226334434664109420678015623371402338868736946704352156⟩ ⟨false, 0⟩ ⟨false,
  1624877450567414381926751167309934700179981119025356579898064589336431704794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_419_1200 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 419) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1624877450567414381926751167309934700179981119025356579898064589336431704794⟩ ⟨false, 0⟩ ⟨false,
  1559042792939797738021146349092720283078979298947376126589511211558851284738⟩ ⟨false,
  67774362263835287891892890166477473971110568543807296179796133825056359532⟩ = true := by
  decide +kernel

theorem b_419_1600 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 419) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1559042792939797738021146349092720283078979298947376126589511211558851284738⟩ ⟨false,
  67774362263835287891892890166477473971110568543807296179796133825056359532⟩ ⟨false,
  1443011845484069424005581468255766826130085634267702130854116145823690823266⟩ ⟨false,
  183805309719563601907457771003430930920004233223481291915191199560216821004⟩ = true := by
  decide +kernel

theorem b_419_2000 : bothSeg evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 419) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1443011845484069424005581468255766826130085634267702130854116145823690823266⟩ ⟨false,
  183805309719563601907457771003430930920004233223481291915191199560216821004⟩ ⟨false,
  1444326592236598644525987342254570192668637976800325891380898480184487082364⟩ ⟨false,
  190686527001378673402101517477644110298145777370877497682521946580622921354⟩ = true := by
  decide +kernel

theorem b_419_2400 : bothLoop evalE (oGrid.idx 419) (oGrid.dm 419) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 419) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1444326592236598644525987342254570192668637976800325891380898480184487082364⟩ ⟨false,
  190686527001378673402101517477644110298145777370877497682521946580622921354⟩ = true := by
  decide +kernel

theorem o_row_419 : oGrid.row evalE 419 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_419_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_419_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_419_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_419_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_419_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_419_2000).1
    (bothLoop_sound b_419_2400).1))))))

theorem n_row_419 : nGrid.row evalE 419 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_419_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_419_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_419_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_419_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_419_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_419_2000).2 (bothLoop_sound b_419_2400).2))))))

end SandierSerfaty.CertData.Box
