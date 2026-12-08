/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 60–71

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_60_0 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4185719687428826335163354560499728116120946183985542168529249334840511133438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_60_400 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 400 ⟨false,
  4185719687428826335163354560499728116120946183985542168529249334840511133438⟩ ⟨false, 0⟩ ⟨false,
  6743693936324074716681916500562532899837330641131705071991293367947897543408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_60_800 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 800 ⟨false,
  6743693936324074716681916500562532899837330641131705071991293367947897543408⟩ ⟨false, 0⟩ ⟨false,
  7708220724780407296145910147349726115194167115395292814637604343459892771380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_60_1200 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7708220724780407296145910147349726115194167115395292814637604343459892771380⟩ ⟨false, 0⟩ ⟨false,
  7887111726789354503204167150826431965146010981285779549697616596494710755714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_60_1600 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7887111726789354503204167150826431965146010981285779549697616596494710755714⟩ ⟨false, 0⟩ ⟨false,
  7713657745201666960010506663766681349108746915202657787048854068286168405996⟩ ⟨false,
  174179551688535960046748927825056978140651635009698083060163463025178465606⟩ = true := by
  decide +kernel

theorem b_60_2000 : bothSeg evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7713657745201666960010506663766681349108746915202657787048854068286168405996⟩ ⟨false,
  174179551688535960046748927825056978140651635009698083060163463025178465606⟩ ⟨false,
  7637174830232293199921745163680010407018815588684606413369065887267820422718⟩ ⟨false,
  251306286493281099179876073506950121946224806855118352900177343366439803728⟩ = true := by
  decide +kernel

theorem b_60_2400 : bothLoop evalE (oGrid.idx 60) (oGrid.dm 60) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 60) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7637174830232293199921745163680010407018815588684606413369065887267820422718⟩ ⟨false,
  251306286493281099179876073506950121946224806855118352900177343366439803728⟩ = true := by
  decide +kernel

theorem o_row_60 : oGrid.row evalE 60 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_60_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_60_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_60_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_60_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_60_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_60_2000).1
    (bothLoop_sound b_60_2400).1))))))

theorem n_row_60 : nGrid.row evalE 60 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_60_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_60_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_60_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_60_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_60_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_60_2000).2 (bothLoop_sound b_60_2400).2))))))

theorem b_61_0 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4170789852181739390210896340098028420402847026963945263238757080186197486552⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_61_400 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 400 ⟨false,
  4170789852181739390210896340098028420402847026963945263238757080186197486552⟩ ⟨false, 0⟩ ⟨false,
  6720012778248640091786671304964748922729343230334802991257567984757137278434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_61_800 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 800 ⟨false,
  6720012778248640091786671304964748922729343230334802991257567984757137278434⟩ ⟨false, 0⟩ ⟨false,
  7681163278738486449046681999014000482192589857279193645498541543461143609124⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_61_1200 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7681163278738486449046681999014000482192589857279193645498541543461143609124⟩ ⟨false, 0⟩ ⟨false,
  7859144003499682564327888140511184562108289732549511323537035282210858834666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_61_1600 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7859144003499682564327888140511184562108289732549511323537035282210858834666⟩ ⟨false, 0⟩ ⟨false,
  7685444317735417159770397269600635702262928562122269210584916353609459817922⟩ ⟨false,
  174396589952652870414062802227409271637538976997988835004485104280061643614⟩ = true := by
  decide +kernel

theorem b_61_2000 : bothSeg evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7685444317735417159770397269600635702262928562122269210584916353609459817922⟩ ⟨false,
  174396589952652870414062802227409271637538976997988835004485104280061643614⟩ ⟨false,
  7609413935704549197645872885703747382349058793051586411464316682982322047490⟩ ⟨false,
  251072215143992477550593084532294593253902291361411849252227747941583153172⟩ = true := by
  decide +kernel

theorem b_61_2400 : bothLoop evalE (oGrid.idx 61) (oGrid.dm 61) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 61) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7609413935704549197645872885703747382349058793051586411464316682982322047490⟩ ⟨false,
  251072215143992477550593084532294593253902291361411849252227747941583153172⟩ = true := by
  decide +kernel

theorem o_row_61 : oGrid.row evalE 61 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_61_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_61_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_61_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_61_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_61_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_61_2000).1
    (bothLoop_sound b_61_2400).1))))))

theorem n_row_61 : nGrid.row evalE 61 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_61_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_61_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_61_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_61_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_61_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_61_2000).2 (bothLoop_sound b_61_2400).2))))))

theorem b_62_0 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4155903929416396575697584600063772942496030762597412926246895486329219688794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_62_400 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 400 ⟨false,
  4155903929416396575697584600063772942496030762597412926246895486329219688794⟩ ⟨false, 0⟩ ⟨false,
  6696396867851780520778824742955986050199624698727909367801006592245055828900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_62_800 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 800 ⟨false,
  6696396867851780520778824742955986050199624698727909367801006592245055828900⟩ ⟨false, 0⟩ ⟨false,
  7654177431938821429982069773006395900710561199567646510040277172556093462914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_62_1200 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7654177431938821429982069773006395900710561199567646510040277172556093462914⟩ ⟨false, 0⟩ ⟨false,
  7831249588080611270077197687040023611312974251705470075000307882413547022800⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_62_1600 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7831249588080611270077197687040023611312974251705470075000307882413547022800⟩ ⟨false, 0⟩ ⟨false,
  7657306281508027496847116330314692374893303691396725225906736027428842139930⟩ ⟨false,
  174612404400305644751033847653551332189470776303410376595863509141641874308⟩ = true := by
  decide +kernel

theorem b_62_2000 : bothSeg evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7657306281508027496847116330314692374893303691396725225906736027428842139930⟩ ⟨false,
  174612404400305644751033847653551332189470776303410376595863509141641874308⟩ ⟨false,
  7581726115136860594430969372826063799165905092952732313546469002372595656420⟩ ⟨false,
  250839154940271771584925530584072558033265405710718459406663914213685045814⟩ = true := by
  decide +kernel

theorem b_62_2400 : bothLoop evalE (oGrid.idx 62) (oGrid.dm 62) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 62) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7581726115136860594430969372826063799165905092952732313546469002372595656420⟩ ⟨false,
  250839154940271771584925530584072558033265405710718459406663914213685045814⟩ = true := by
  decide +kernel

theorem o_row_62 : oGrid.row evalE 62 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_62_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_62_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_62_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_62_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_62_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_62_2000).1
    (bothLoop_sound b_62_2400).1))))))

theorem n_row_62 : nGrid.row evalE 62 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_62_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_62_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_62_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_62_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_62_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_62_2000).2 (bothLoop_sound b_62_2400).2))))))

theorem b_63_0 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4141061848794211499235390069692061414771286826681757676684717630371070086206⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_63_400 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 400 ⟨false,
  4141061848794211499235390069692061414771286826681757676684717630371070086206⟩ ⟨false, 0⟩ ⟨false,
  6672846048935266909589736349693032537204959232387996358552299701201980589894⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_63_800 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 800 ⟨false,
  6672846048935266909589736349693032537204959232387996358552299701201980589894⟩ ⟨false, 0⟩ ⟨false,
  7627263026339676606595546500586073700966938707049462716527085562070042341484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_63_1200 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7627263026339676606595546500586073700966938707049462716527085562070042341484⟩ ⟨false, 0⟩ ⟨false,
  7803428294312550287077097787367946954765203240918272488786277122916356632562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_63_1600 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7803428294312550287077097787367946954765203240918272488786277122916356632562⟩ ⟨false, 0⟩ ⟨false,
  7629243721213714022881104302482614456727880346203642900415077525120222083386⟩ ⟨false,
  174826009815823759397680067685728053878526101789817587105628951394448103438⟩ = true := by
  decide +kernel

theorem b_63_2000 : bothSeg evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7629243721213714022881104302482614456727880346203642900415077525120222083386⟩ ⟨false,
  174826009815823759397680067685728053878526101789817587105628951394448103438⟩ ⟨false,
  7554111425377108340328150795743952916180789758972141752929977635276856434038⟩ ⟨false,
  250606319812711014994581711185012104298106190042415761434457777952937292030⟩ = true := by
  decide +kernel

theorem b_63_2400 : bothLoop evalE (oGrid.idx 63) (oGrid.dm 63) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 63) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7554111425377108340328150795743952916180789758972141752929977635276856434038⟩ ⟨false,
  250606319812711014994581711185012104298106190042415761434457777952937292030⟩ = true := by
  decide +kernel

theorem o_row_63 : oGrid.row evalE 63 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_63_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_63_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_63_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_63_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_63_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_63_2000).1
    (bothLoop_sound b_63_2400).1))))))

theorem n_row_63 : nGrid.row evalE 63 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_63_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_63_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_63_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_63_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_63_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_63_2000).2 (bothLoop_sound b_63_2400).2))))))

theorem b_64_0 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4126263416744891881192709651820098781502695100263702970521639923608227813186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_64_400 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 400 ⟨false,
  4126263416744891881192709651820098781502695100263702970521639923608227813186⟩ ⟨false, 0⟩ ⟨false,
  6649360141775288934709816445064126587708758370272259423151863625783519086964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_64_800 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 800 ⟨false,
  6649360141775288934709816445064126587708758370272259423151863625783519086964⟩ ⟨false, 0⟩ ⟨false,
  7600419863679632694125024123531490255281912343220537031726293807973877243140⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_64_1200 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7600419863679632694125024123531490255281912343220537031726293807973877243140⟩ ⟨false, 0⟩ ⟨false,
  7775679958688961218988033098595474732567245039958603681187011680121580250022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_64_1600 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7775679958688961218988033098595474732567245039958603681187011680121580250022⟩ ⟨false, 0⟩ ⟨false,
  7601256308630434423376640642761882527646245606885780526913465328659734532926⟩ ⟨false,
  175038001044607677337849373159985201923210252286615565374899853333861893912⟩ = true := by
  decide +kernel

theorem b_64_2000 : bothSeg evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7601256308630434423376640642761882527646245606885780526913465328659734532926⟩ ⟨false,
  175038001044607677337849373159985201923210252286615565374899853333861893912⟩ ⟨false,
  7526569535939519737497902499464808888657461917342339190127055061943603268108⟩ ⟨false,
  250374129969559165006094821068220553265105942827167930581446223107027569404⟩ = true := by
  decide +kernel

theorem b_64_2400 : bothLoop evalE (oGrid.idx 64) (oGrid.dm 64) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 64) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7526569535939519737497902499464808888657461917342339190127055061943603268108⟩ ⟨false,
  250374129969559165006094821068220553265105942827167930581446223107027569404⟩ = true := by
  decide +kernel

theorem o_row_64 : oGrid.row evalE 64 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_64_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_64_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_64_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_64_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_64_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_64_2000).1
    (bothLoop_sound b_64_2400).1))))))

theorem n_row_64 : nGrid.row evalE 64 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_64_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_64_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_64_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_64_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_64_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_64_2000).2 (bothLoop_sound b_64_2400).2))))))

theorem b_65_0 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4111508533387145892509384697392470762436794191055353828293694694809889011776⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_65_400 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 400 ⟨false,
  4111508533387145892509384697392470762436794191055353828293694694809889011776⟩ ⟨false, 0⟩ ⟨false,
  6625938981126280601412787014829316763034583822891247013575054381614842647510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_65_800 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 800 ⟨false,
  6625938981126280601412787014829316763034583822891247013575054381614842647510⟩ ⟨false, 0⟩ ⟨false,
  7573647818156141392026071940401129975061288348781923446619538435793522730910⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_65_1200 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7573647818156141392026071940401129975061288348781923446619538435793522730910⟩ ⟨false, 0⟩ ⟨false,
  7748004416069584585062187563786427198764302813807089274999886672969147715354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_65_1600 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7748004416069584585062187563786427198764302813807089274999886672969147715354⟩ ⟨false, 0⟩ ⟨false,
  7573343872394283738274035095046491772071766642530610029733423525539261067816⟩ ⟨false,
  175248978199396887139604999010751261850956260473131174995793081643413801928⟩ = true := by
  decide +kernel

theorem b_65_2000 : bothSeg evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7573343872394283738274035095046491772071766642530610029733423525539261067816⟩ ⟨false,
  175248978199396887139604999010751261850956260473131174995793081643413801928⟩ ⟨false,
  7499100266097961728703018587728884916269018861660936091662661086225185267188⟩ ⟨false,
  250143371449305567045961668466804950310785309293840972444441494655039797570⟩ = true := by
  decide +kernel

theorem b_65_2400 : bothLoop evalE (oGrid.idx 65) (oGrid.dm 65) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 65) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7499100266097961728703018587728884916269018861660936091662661086225185267188⟩ ⟨false,
  250143371449305567045961668466804950310785309293840972444441494655039797570⟩ = true := by
  decide +kernel

theorem o_row_65 : oGrid.row evalE 65 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_65_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_65_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_65_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_65_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_65_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_65_2000).1
    (bothLoop_sound b_65_2400).1))))))

theorem n_row_65 : nGrid.row evalE 65 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_65_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_65_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_65_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_65_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_65_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_65_2000).2 (bothLoop_sound b_65_2400).2))))))

theorem b_66_0 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4096797108468268415898590721265548054615089192633585920889352845288163647016⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_66_400 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 400 ⟨false,
  4096797108468268415898590721265548054615089192633585920889352845288163647016⟩ ⟨false, 0⟩ ⟨false,
  6602582558445573623197865016982858077297289308541927324114853998922735600454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_66_800 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 800 ⟨false,
  6602582558445573623197865016982858077297289308541927324114853998922735600454⟩ ⟨false, 0⟩ ⟨false,
  7546946859665462504528797973365133066658954107396617375200119890488184815424⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_66_1200 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7546946859665462504528797973365133066658954107396617375200119890488184815424⟩ ⟨false, 0⟩ ⟨false,
  7720401662098749143730503392384889040896324692273074773885195147567115653938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_66_1600 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7720401662098749143730503392384889040896324692273074773885195147567115653938⟩ ⟨false, 0⟩ ⟨false,
  7545506562862454366018416870821638191876994129052175256163493860227476430516⟩ ⟨false,
  175458397342488699895244149253305347004328814561017752318763257979254775642⟩ = true := by
  decide +kernel

theorem b_66_2000 : bothSeg evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7545506562862454366018416870821638191876994129052175256163493860227476430516⟩ ⟨false,
  175458397342488699895244149253305347004328814561017752318763257979254775642⟩ ⟨false,
  7471703799578270987525080314241150273199650931156778954176599542426000969066⟩ ⟨false,
  249913279186327088315264997921505728367885656548258978566667999890623232830⟩ = true := by
  decide +kernel

theorem b_66_2400 : bothLoop evalE (oGrid.idx 66) (oGrid.dm 66) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 66) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7471703799578270987525080314241150273199650931156778954176599542426000969066⟩ ⟨false,
  249913279186327088315264997921505728367885656548258978566667999890623232830⟩ = true := by
  decide +kernel

theorem o_row_66 : oGrid.row evalE 66 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_66_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_66_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_66_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_66_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_66_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_66_2000).1
    (bothLoop_sound b_66_2400).1))))))

theorem n_row_66 : nGrid.row evalE 66 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_66_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_66_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_66_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_66_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_66_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_66_2000).2 (bothLoop_sound b_66_2400).2))))))

theorem b_67_0 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4082129017508282425583778513106450846683722121927108160009075132248926675042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_67_400 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 400 ⟨false,
  4082129017508282425583778513106450846683722121927108160009075132248926675042⟩ ⟨false, 0⟩ ⟨false,
  6579290535822808756049073778694473147423582507589482439806732667133184269332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_67_800 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 800 ⟨false,
  6579290535822808756049073778694473147423582507589482439806732667133184269332⟩ ⟨false, 0⟩ ⟨false,
  7520316644822574930292463651774450657906044911193336392315570208439236833346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_67_1200 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7520316644822574930292463651774450657906044911193336392315570208439236833346⟩ ⟨false, 0⟩ ⟨false,
  7692871305768467534232182612500153206153875027506674327587419093790354365034⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_67_1600 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7692871305768467534232182612500153206153875027506674327587419093790354365034⟩ ⟨false, 0⟩ ⟨false,
  7517743878335192743593188581258307673844286844640379095419382443435337004414⟩ ⟨false,
  175665972292950564978450776033358121690038486665608187301474070289456804784⟩ = true := by
  decide +kernel

theorem b_67_2000 : bothSeg evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7517743878335192743593188581258307673844286844640379095419382443435337004414⟩ ⟨false,
  175665972292950564978450776033358121690038486665608187301474070289456804784⟩ ⟨false,
  7444379594961632090620080723213342420239835093659898245638066751205864025530⟩ ⟨false,
  249683818298125362297270114260245964043710544069033086539642704601265861858⟩ = true := by
  decide +kernel

theorem b_67_2400 : bothLoop evalE (oGrid.idx 67) (oGrid.dm 67) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 67) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7444379594961632090620080723213342420239835093659898245638066751205864025530⟩ ⟨false,
  249683818298125362297270114260245964043710544069033086539642704601265861858⟩ = true := by
  decide +kernel

theorem o_row_67 : oGrid.row evalE 67 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_67_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_67_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_67_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_67_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_67_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_67_2000).1
    (bothLoop_sound b_67_2400).1))))))

theorem n_row_67 : nGrid.row evalE 67 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_67_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_67_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_67_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_67_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_67_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_67_2000).2 (bothLoop_sound b_67_2400).2))))))

theorem b_68_0 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4067504098759973185917211858124770882537810007702726214995941730869367234216⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_68_400 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 400 ⟨false,
  4067504098759973185917211858124770882537810007702726214995941730869367234216⟩ ⟨false, 0⟩ ⟨false,
  6556062848951699174207726308149033778024451655384355276914510112724251711602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_68_800 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 800 ⟨false,
  6556062848951699174207726308149033778024451655384355276914510112724251711602⟩ ⟨false, 0⟩ ⟨false,
  7493757134615376394115946852582859331361611792936594176288406270971500119184⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_68_1200 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7493757134615376394115946852582859331361611792936594176288406270971500119184⟩ ⟨false, 0⟩ ⟨false,
  7665413340044382800983480661301097366151333371643372786258392643581494588228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_68_1600 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7665413340044382800983480661301097366151333371643372786258392643581494588228⟩ ⟨false, 0⟩ ⟨false,
  7490055878306028251582296285107101409364346091008052934052933289563926033400⟩ ⟨false,
  175871758862032556919945768927696479643928973225727769385817746688575746806⟩ = true := by
  decide +kernel

theorem b_68_2000 : bothSeg evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7490055878306028251582296285107101409364346091008052934052933289563926033400⟩ ⟨false,
  175871758862032556919945768927696479643928973225727769385817746688575746806⟩ ⟨false,
  7417127742958077700132981500239523315614915913083255799817165412476835168030⟩ ⟨false,
  249454789647236021175244083230113317188387093108978062736305171896162565822⟩ = true := by
  decide +kernel

theorem b_68_2400 : bothLoop evalE (oGrid.idx 68) (oGrid.dm 68) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 68) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7417127742958077700132981500239523315614915913083255799817165412476835168030⟩ ⟨false,
  249454789647236021175244083230113317188387093108978062736305171896162565822⟩ = true := by
  decide +kernel

theorem o_row_68 : oGrid.row evalE 68 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_68_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_68_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_68_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_68_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_68_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_68_2000).1
    (bothLoop_sound b_68_2400).1))))))

theorem n_row_68 : nGrid.row evalE 68 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_68_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_68_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_68_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_68_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_68_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_68_2000).2 (bothLoop_sound b_68_2400).2))))))

theorem b_69_0 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4052922374404324569108016721284321623372195217919983475335792716224239349094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_69_400 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 400 ⟨false,
  4052922374404324569108016721284321623372195217919983475335792716224239349094⟩ ⟨false, 0⟩ ⟨false,
  6532899415051800122215459192563935154967053947847371598239992374942604961578⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_69_800 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 800 ⟨false,
  6532899415051800122215459192563935154967053947847371598239992374942604961578⟩ ⟨false, 0⟩ ⟨false,
  7467268247618929091533865146331201954848415086731974411793198246323037240482⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_69_1200 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7467268247618929091533865146331201954848415086731974411793198246323037240482⟩ ⟨false, 0⟩ ⟨false,
  7638027637241045574913898198998058376034794708327682363279578585679639653868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_69_1600 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7638027637241045574913898198998058376034794708327682363279578585679639653868⟩ ⟨false, 0⟩ ⟨false,
  7462442360530616959160868385991741769784686176529790577008527169653362935576⟩ ⟨false,
  176076232284548144214738450688716514879275733646313144727186089326427274854⟩ = true := by
  decide +kernel

theorem b_69_2000 : bothSeg evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7462442360530616959160868385991741769784686176529790577008527169653362935576⟩ ⟨false,
  176076232284548144214738450688716514879275733646313144727186089326427274854⟩ ⟨false,
  7389948006691827865015982918086817395606279322174261277896024485790483809426⟩ ⟨false,
  249226929809852892203912100895178464759556019626866734202767899823492376902⟩ = true := by
  decide +kernel

theorem b_69_2400 : bothLoop evalE (oGrid.idx 69) (oGrid.dm 69) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 69) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7389948006691827865015982918086817395606279322174261277896024485790483809426⟩ ⟨false,
  249226929809852892203912100895178464759556019626866734202767899823492376902⟩ = true := by
  decide +kernel

theorem o_row_69 : oGrid.row evalE 69 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_69_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_69_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_69_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_69_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_69_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_69_2000).1
    (bothLoop_sound b_69_2400).1))))))

theorem n_row_69 : nGrid.row evalE 69 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_69_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_69_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_69_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_69_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_69_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_69_2000).2 (bothLoop_sound b_69_2400).2))))))

theorem b_70_0 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4038383522770034655158029370190372895303887349901159969829979718098219025352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_70_400 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 400 ⟨false,
  4038383522770034655158029370190372895303887349901159969829979718098219025352⟩ ⟨false, 0⟩ ⟨false,
  6509799907830361569918391988784418583377973802381394659513290078661829249436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_70_800 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 800 ⟨false,
  6509799907830361569918391988784418583377973802381394659513290078661829249436⟩ ⟨false, 0⟩ ⟨false,
  7440849636505986844388976468568077605942784708234262540466589065407660524282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_70_1200 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7440849636505986844388976468568077605942784708234262540466589065407660524282⟩ ⟨false, 0⟩ ⟨false,
  7610713839143375038504985626681494158579808335570135094054861097897759656364⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_70_1600 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7610713839143375038504985626681494158579808335570135094054861097897759656364⟩ ⟨false, 0⟩ ⟨false,
  7434903038461743500511365810785177266198756017782590417840986195333094049092⟩ ⟨false,
  176279364653807044324852701494309603603728473265614900169675747681307565998⟩ = true := by
  decide +kernel

theorem b_70_2000 : bothSeg evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7434903038461743500511365810785177266198756017782590417840986195333094049092⟩ ⟨false,
  176279364653807044324852701494309603603728473265614900169675747681307565998⟩ ⟨false,
  7362840105613156911881555630861785550778167451841778370295390666565879312684⟩ ⟨false,
  249000026627763261591338130463166241121362210667408748249659297396606353528⟩ = true := by
  decide +kernel

theorem b_70_2400 : bothLoop evalE (oGrid.idx 70) (oGrid.dm 70) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 70) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7362840105613156911881555630861785550778167451841778370295390666565879312684⟩ ⟨false,
  249000026627763261591338130463166241121362210667408748249659297396606353528⟩ = true := by
  decide +kernel

theorem o_row_70 : oGrid.row evalE 70 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_70_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_70_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_70_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_70_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_70_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_70_2000).1
    (bothLoop_sound b_70_2400).1))))))

theorem n_row_70 : nGrid.row evalE 70 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_70_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_70_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_70_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_70_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_70_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_70_2000).2 (bothLoop_sound b_70_2400).2))))))

theorem b_71_0 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4023887503197125015418999855559285640629038768824602621155812022214645115882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_71_400 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 400 ⟨false,
  4023887503197125015418999855559285640629038768824602621155812022214645115882⟩ ⟨false, 0⟩ ⟨false,
  6486764311840706819019262996168667832091640542762080246644165905783056944256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_71_800 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 800 ⟨false,
  6486764311840706819019262996168667832091640542762080246644165905783056944256⟩ ⟨false, 0⟩ ⟨false,
  7414501306304780090868191961924142710041640505321477178588839443085272114738⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_71_1200 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 1200 ⟨false,
  7414501306304780090868191961924142710041640505321477178588839443085272114738⟩ ⟨false, 0⟩ ⟨false,
  7583471904642164973479627819954043880732745311755410167848167763148199592956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_71_1600 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 1600 ⟨false,
  7583471904642164973479627819954043880732745311755410167848167763148199592956⟩ ⟨false, 0⟩ ⟨false,
  7407437921401163032124871530011157525144830482549532010711340736458985762510⟩ ⟨false,
  176481004519226634179286982990490264544327238995149036520201976701483764912⟩ = true := by
  decide +kernel

theorem b_71_2000 : bothSeg evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr 400 2000 ⟨false,
  7407437921401163032124871530011157525144830482549532010711340736458985762510⟩ ⟨false,
  176481004519226634179286982990490264544327238995149036520201976701483764912⟩ ⟨false,
  7335804062556042182671991061876960797891996629376841165200009414081610826140⟩ ⟨false,
  248773974737189967023036298667088207300581631820578695767129025869346703698⟩ = true := by
  decide +kernel

theorem b_71_2400 : bothLoop evalE (oGrid.idx 71) (oGrid.dm 71) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 71) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  7335804062556042182671991061876960797891996629376841165200009414081610826140⟩ ⟨false,
  248773974737189967023036298667088207300581631820578695767129025869346703698⟩ = true := by
  decide +kernel

theorem o_row_71 : oGrid.row evalE 71 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_71_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_71_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_71_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_71_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_71_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_71_2000).1
    (bothLoop_sound b_71_2400).1))))))

theorem n_row_71 : nGrid.row evalE 71 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_71_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_71_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_71_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_71_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_71_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_71_2000).2 (bothLoop_sound b_71_2400).2))))))

end SandierSerfaty.CertData.Box
