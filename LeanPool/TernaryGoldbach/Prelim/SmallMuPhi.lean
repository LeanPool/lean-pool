/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk00
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk01
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk02
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk03
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk04
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk05
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk06
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk07
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk08
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk09
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk10
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk11
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk12
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk13
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk14
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk15
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk16
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk17
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk18
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk19
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk20
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk21
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk22
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk23
public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Chunk24

/-!
# Analytic bounds obtained by composing the kernel-checked segments
-/

@[expose] public section

open Finset

namespace TernaryGoldbach.Prelim.SmallMuPhi

theorem c_0 : Lt 0 = 0 := by simp [Lt]

theorem c_1 : Lt 1000 = 4290506541316088690 :=
  (walkS_spec 1000 0 4290506541316088690 (by simpa only [c_0] using w_0)).symm
theorem c_2 : Lt 2000 = 4639608775027046773 :=
  (walkS_spec 1000 1000 4639608775027046773 (by simpa only [c_1] using w_1)).symm
theorem c_3 : Lt 3000 = 4841401367758095653 :=
  (walkS_spec 1000 2000 4841401367758095653 (by simpa only [c_2] using w_2)).symm
theorem c_4 : Lt 4000 = 4987016589152311447 :=
  (walkS_spec 1000 3000 4987016589152311447 (by simpa only [c_3] using w_3)).symm
theorem c_5 : Lt 5000 = 5098301051803967027 :=
  (walkS_spec 1000 4000 5098301051803967027 (by simpa only [c_4] using w_4)).symm
theorem c_6 : Lt 6000 = 5189281828313639202 :=
  (walkS_spec 1000 5000 5189281828313639202 (by simpa only [c_5] using w_5)).symm
theorem c_7 : Lt 7000 = 5265744141781868910 :=
  (walkS_spec 1000 6000 5265744141781868910 (by simpa only [c_6] using w_6)).symm
theorem c_8 : Lt 8000 = 5333265472548250985 :=
  (walkS_spec 1000 7000 5333265472548250985 (by simpa only [c_7] using w_7)).symm
theorem c_9 : Lt 9000 = 5392238033382364349 :=
  (walkS_spec 1000 8000 5392238033382364349 (by simpa only [c_8] using w_8)).symm
theorem c_10 : Lt 10000 = 5445041050478589276 :=
  (walkS_spec 1000 9000 5445041050478589276 (by simpa only [c_9] using w_9)).symm
theorem c_11 : Lt 11000 = 5492539020344018444 :=
  (walkS_spec 1000 10000 5492539020344018444 (by simpa only [c_10] using w_10)).symm
theorem c_12 : Lt 12000 = 5535683387219304391 :=
  (walkS_spec 1000 11000 5535683387219304391 (by simpa only [c_11] using w_11)).symm
theorem c_13 : Lt 13000 = 5575622090668539691 :=
  (walkS_spec 1000 12000 5575622090668539691 (by simpa only [c_12] using w_12)).symm
theorem c_14 : Lt 14000 = 5612948604051624264 :=
  (walkS_spec 1000 13000 5612948604051624264 (by simpa only [c_13] using w_13)).symm
theorem c_15 : Lt 15000 = 5647438175875884944 :=
  (walkS_spec 1000 14000 5647438175875884944 (by simpa only [c_14] using w_14)).symm
theorem c_16 : Lt 16000 = 5679672119114485244 :=
  (walkS_spec 1000 15000 5679672119114485244 (by simpa only [c_15] using w_15)).symm
theorem c_17 : Lt 17000 = 5710216096653661175 :=
  (walkS_spec 1000 16000 5710216096653661175 (by simpa only [c_16] using w_16)).symm
theorem c_18 : Lt 18000 = 5738592982690245403 :=
  (walkS_spec 1000 17000 5738592982690245403 (by simpa only [c_17] using w_17)).symm
theorem c_19 : Lt 19000 = 5765571756087070825 :=
  (walkS_spec 1000 18000 5765571756087070825 (by simpa only [c_18] using w_18)).symm
theorem c_20 : Lt 20000 = 5791155102095729101 :=
  (walkS_spec 1000 19000 5791155102095729101 (by simpa only [c_19] using w_19)).symm
theorem c_21 : Lt 21000 = 5815638732749345379 :=
  (walkS_spec 1000 20000 5815638732749345379 (by simpa only [c_20] using w_20)).symm
theorem c_22 : Lt 22000 = 5839102124491832347 :=
  (walkS_spec 1000 21000 5839102124491832347 (by simpa only [c_21] using w_21)).symm
theorem c_23 : Lt 23000 = 5861236985644610922 :=
  (walkS_spec 1000 22000 5861236985644610922 (by simpa only [c_22] using w_22)).symm
theorem c_24 : Lt 24000 = 5882656775069292781 :=
  (walkS_spec 1000 23000 5882656775069292781 (by simpa only [c_23] using w_23)).symm
theorem c_25 : Lt 25000 = 5903016526692635321 :=
  (walkS_spec 1000 24000 5903016526692635321 (by simpa only [c_24] using w_24)).symm
theorem c_26 : Lt 26000 = 5922836062194439568 :=
  (walkS_spec 1000 25000 5922836062194439568 (by simpa only [c_25] using w_25)).symm
theorem c_27 : Lt 27000 = 5941456254532505240 :=
  (walkS_spec 1000 26000 5941456254532505240 (by simpa only [c_26] using w_26)).symm
theorem c_28 : Lt 28000 = 5959558567650452718 :=
  (walkS_spec 1000 27000 5959558567650452718 (by simpa only [c_27] using w_27)).symm
theorem c_29 : Lt 29000 = 5977145970120794001 :=
  (walkS_spec 1000 28000 5977145970120794001 (by simpa only [c_28] using w_28)).symm
theorem c_30 : Lt 30000 = 5994232938706865460 :=
  (walkS_spec 1000 29000 5994232938706865460 (by simpa only [c_29] using w_29)).symm
theorem c_31 : Lt 31000 = 6010579634112590458 :=
  (walkS_spec 1000 30000 6010579634112590458 (by simpa only [c_30] using w_30)).symm
theorem c_32 : Lt 32000 = 6026239888406583395 :=
  (walkS_spec 1000 31000 6026239888406583395 (by simpa only [c_31] using w_31)).symm
theorem c_33 : Lt 33000 = 6041532789035198747 :=
  (walkS_spec 1000 32000 6041532789035198747 (by simpa only [c_32] using w_32)).symm
theorem c_34 : Lt 34000 = 6056626555382961449 :=
  (walkS_spec 1000 33000 6056626555382961449 (by simpa only [c_33] using w_33)).symm
theorem c_35 : Lt 35000 = 6071089891007726376 :=
  (walkS_spec 1000 34000 6071089891007726376 (by simpa only [c_34] using w_34)).symm
theorem c_36 : Lt 36000 = 6085112080338549379 :=
  (walkS_spec 1000 35000 6085112080338549379 (by simpa only [c_35] using w_35)).symm
theorem c_37 : Lt 37000 = 6098752067671157773 :=
  (walkS_spec 1000 36000 6098752067671157773 (by simpa only [c_36] using w_36)).symm
theorem c_38 : Lt 38000 = 6112024217455047803 :=
  (walkS_spec 1000 37000 6112024217455047803 (by simpa only [c_37] using w_37)).symm
theorem c_39 : Lt 39000 = 6125020528886857110 :=
  (walkS_spec 1000 38000 6125020528886857110 (by simpa only [c_38] using w_38)).symm
theorem c_40 : Lt 40000 = 6137687800269161755 :=
  (walkS_spec 1000 39000 6137687800269161755 (by simpa only [c_39] using w_39)).symm
theorem c_41 : Lt 41000 = 6150084269582216558 :=
  (walkS_spec 1000 40000 6150084269582216558 (by simpa only [c_40] using w_40)).symm
theorem c_42 : Lt 42000 = 6162185786677230815 :=
  (walkS_spec 1000 41000 6162185786677230815 (by simpa only [c_41] using w_41)).symm
theorem c_43 : Lt 43000 = 6174050768885621072 :=
  (walkS_spec 1000 42000 6174050768885621072 (by simpa only [c_42] using w_42)).symm
theorem c_44 : Lt 44000 = 6185574718704977747 :=
  (walkS_spec 1000 43000 6185574718704977747 (by simpa only [c_43] using w_43)).symm
theorem c_45 : Lt 45000 = 6196852969737838131 :=
  (walkS_spec 1000 44000 6196852969737838131 (by simpa only [c_44] using w_44)).symm
theorem c_46 : Lt 46000 = 6207885150237268578 :=
  (walkS_spec 1000 45000 6207885150237268578 (by simpa only [c_45] using w_45)).symm
theorem c_47 : Lt 47000 = 6218640094764858792 :=
  (walkS_spec 1000 46000 6218640094764858792 (by simpa only [c_46] using w_46)).symm
theorem c_48 : Lt 48000 = 6229183066675562833 :=
  (walkS_spec 1000 47000 6229183066675562833 (by simpa only [c_47] using w_47)).symm
theorem c_49 : Lt 49000 = 6239478978853675699 :=
  (walkS_spec 1000 48000 6239478978853675699 (by simpa only [c_48] using w_48)).symm
theorem c_50 : Lt 50000 = 6249512832373330015 :=
  (walkS_spec 1000 49000 6249512832373330015 (by simpa only [c_49] using w_49)).symm
theorem c_51 : Lt 51000 = 6259478677510107524 :=
  (walkS_spec 1000 50000 6259478677510107524 (by simpa only [c_50] using w_50)).symm
theorem c_52 : Lt 52000 = 6269156441836850239 :=
  (walkS_spec 1000 51000 6269156441836850239 (by simpa only [c_51] using w_51)).symm
theorem c_53 : Lt 53000 = 6278672018359388781 :=
  (walkS_spec 1000 52000 6278672018359388781 (by simpa only [c_52] using w_52)).symm
theorem c_54 : Lt 54000 = 6288012920199803430 :=
  (walkS_spec 1000 53000 6288012920199803430 (by simpa only [c_53] using w_53)).symm
theorem c_55 : Lt 55000 = 6297168401211892141 :=
  (walkS_spec 1000 54000 6297168401211892141 (by simpa only [c_54] using w_54)).symm
theorem c_56 : Lt 56000 = 6306143018676849473 :=
  (walkS_spec 1000 55000 6306143018676849473 (by simpa only [c_55] using w_55)).symm
theorem c_57 : Lt 57000 = 6314932087822780987 :=
  (walkS_spec 1000 56000 6314932087822780987 (by simpa only [c_56] using w_56)).symm
theorem c_58 : Lt 58000 = 6323709056464560750 :=
  (walkS_spec 1000 57000 6323709056464560750 (by simpa only [c_57] using w_57)).symm
theorem c_59 : Lt 59000 = 6332037750828486859 :=
  (walkS_spec 1000 58000 6332037750828486859 (by simpa only [c_58] using w_58)).symm
theorem c_60 : Lt 60000 = 6340485974806064888 :=
  (walkS_spec 1000 59000 6340485974806064888 (by simpa only [c_59] using w_59)).symm
theorem c_61 : Lt 61000 = 6348829067407334979 :=
  (walkS_spec 1000 60000 6348829067407334979 (by simpa only [c_60] using w_60)).symm
theorem c_62 : Lt 62000 = 6357005936277029289 :=
  (walkS_spec 1000 61000 6357005936277029289 (by simpa only [c_61] using w_61)).symm
theorem c_63 : Lt 63000 = 6365057853254757333 :=
  (walkS_spec 1000 62000 6365057853254757333 (by simpa only [c_62] using w_62)).symm
theorem c_64 : Lt 64000 = 6372977338632451915 :=
  (walkS_spec 1000 63000 6372977338632451915 (by simpa only [c_63] using w_63)).symm
theorem c_65 : Lt 65000 = 6380735462685738051 :=
  (walkS_spec 1000 64000 6380735462685738051 (by simpa only [c_64] using w_64)).symm
theorem c_66 : Lt 66000 = 6388393663559164492 :=
  (walkS_spec 1000 65000 6388393663559164492 (by simpa only [c_65] using w_65)).symm
theorem c_67 : Lt 67000 = 6395831780632133491 :=
  (walkS_spec 1000 66000 6395831780632133491 (by simpa only [c_66] using w_66)).symm
theorem c_68 : Lt 68000 = 6403235545904530578 :=
  (walkS_spec 1000 67000 6403235545904530578 (by simpa only [c_67] using w_67)).symm
theorem c_69 : Lt 69000 = 6410525838016258636 :=
  (walkS_spec 1000 68000 6410525838016258636 (by simpa only [c_68] using w_68)).symm
theorem c_70 : Lt 70000 = 6417742063988916291 :=
  (walkS_spec 1000 69000 6417742063988916291 (by simpa only [c_69] using w_69)).symm
theorem c_71 : Lt 71000 = 6424879186666546602 :=
  (walkS_spec 1000 70000 6424879186666546602 (by simpa only [c_70] using w_70)).symm
theorem c_72 : Lt 72000 = 6431867814092512085 :=
  (walkS_spec 1000 71000 6431867814092512085 (by simpa only [c_71] using w_71)).symm
theorem c_73 : Lt 73000 = 6438749327307107183 :=
  (walkS_spec 1000 72000 6438749327307107183 (by simpa only [c_72] using w_72)).symm
theorem c_74 : Lt 74000 = 6445466504056148119 :=
  (walkS_spec 1000 73000 6445466504056148119 (by simpa only [c_73] using w_73)).symm
theorem c_75 : Lt 75000 = 6452224576218461304 :=
  (walkS_spec 1000 74000 6452224576218461304 (by simpa only [c_74] using w_74)).symm
theorem c_76 : Lt 76000 = 6458824552463683005 :=
  (walkS_spec 1000 75000 6458824552463683005 (by simpa only [c_75] using w_75)).symm
theorem c_77 : Lt 77000 = 6465300609816709405 :=
  (walkS_spec 1000 76000 6465300609816709405 (by simpa only [c_76] using w_76)).symm
theorem c_78 : Lt 78000 = 6471841139871762510 :=
  (walkS_spec 1000 77000 6471841139871762510 (by simpa only [c_77] using w_77)).symm
theorem c_79 : Lt 79000 = 6478156356896934691 :=
  (walkS_spec 1000 78000 6478156356896934691 (by simpa only [c_78] using w_78)).symm
theorem c_80 : Lt 80000 = 6484417592571512157 :=
  (walkS_spec 1000 79000 6484417592571512157 (by simpa only [c_79] using w_79)).symm
theorem c_81 : Lt 81000 = 6490603861401649041 :=
  (walkS_spec 1000 80000 6490603861401649041 (by simpa only [c_80] using w_80)).symm
theorem c_82 : Lt 82000 = 6496712110764215543 :=
  (walkS_spec 1000 81000 6496712110764215543 (by simpa only [c_81] using w_81)).symm
theorem c_83 : Lt 83000 = 6502824663412353262 :=
  (walkS_spec 1000 82000 6502824663412353262 (by simpa only [c_82] using w_82)).symm
theorem c_84 : Lt 84000 = 6508819310397126214 :=
  (walkS_spec 1000 83000 6508819310397126214 (by simpa only [c_83] using w_83)).symm
theorem c_85 : Lt 85000 = 6514767353155126609 :=
  (walkS_spec 1000 84000 6514767353155126609 (by simpa only [c_84] using w_84)).symm
theorem c_86 : Lt 86000 = 6520532005328876337 :=
  (walkS_spec 1000 85000 6520532005328876337 (by simpa only [c_85] using w_85)).symm
theorem c_87 : Lt 87000 = 6526337122000886657 :=
  (walkS_spec 1000 86000 6526337122000886657 (by simpa only [c_86] using w_86)).symm
theorem c_88 : Lt 88000 = 6532056021152032188 :=
  (walkS_spec 1000 87000 6532056021152032188 (by simpa only [c_87] using w_87)).symm
theorem c_89 : Lt 89000 = 6537753991917232659 :=
  (walkS_spec 1000 88000 6537753991917232659 (by simpa only [c_88] using w_88)).symm
theorem c_90 : Lt 90000 = 6543300288098367874 :=
  (walkS_spec 1000 89000 6543300288098367874 (by simpa only [c_89] using w_89)).symm
theorem c_91 : Lt 91000 = 6548840125776438597 :=
  (walkS_spec 1000 90000 6548840125776438597 (by simpa only [c_90] using w_90)).symm
theorem c_92 : Lt 92000 = 6554342880406220611 :=
  (walkS_spec 1000 91000 6554342880406220611 (by simpa only [c_91] using w_91)).symm
theorem c_93 : Lt 93000 = 6559769985549341371 :=
  (walkS_spec 1000 92000 6559769985549341371 (by simpa only [c_92] using w_92)).symm
theorem c_94 : Lt 94000 = 6565107079631088609 :=
  (walkS_spec 1000 93000 6565107079631088609 (by simpa only [c_93] using w_93)).symm
theorem c_95 : Lt 95000 = 6570360604802795689 :=
  (walkS_spec 1000 94000 6570360604802795689 (by simpa only [c_94] using w_94)).symm
theorem c_96 : Lt 96000 = 6575578320490708140 :=
  (walkS_spec 1000 95000 6575578320490708140 (by simpa only [c_95] using w_95)).symm
theorem c_97 : Lt 97000 = 6580773909469147188 :=
  (walkS_spec 1000 96000 6580773909469147188 (by simpa only [c_96] using w_96)).symm
theorem c_98 : Lt 98000 = 6585879451323040724 :=
  (walkS_spec 1000 97000 6585879451323040724 (by simpa only [c_97] using w_97)).symm
theorem c_99 : Lt 99000 = 6590935110322018480 :=
  (walkS_spec 1000 98000 6590935110322018480 (by simpa only [c_98] using w_98)).symm
theorem c_100 : Lt 100000 = 6596000883407292217 :=
  (walkS_spec 1000 99000 6596000883407292217 (by simpa only [c_99] using w_99)).symm
theorem c_101 : Lt 101000 = 6600981890988093287 :=
  (walkS_spec 1000 100000 6600981890988093287 (by simpa only [c_100] using w_100)).symm
theorem c_102 : Lt 102000 = 6605989527056240475 :=
  (walkS_spec 1000 101000 6605989527056240475 (by simpa only [c_101] using w_101)).symm
theorem c_103 : Lt 103000 = 6610837732568966564 :=
  (walkS_spec 1000 102000 6610837732568966564 (by simpa only [c_102] using w_102)).symm
theorem c_104 : Lt 104000 = 6615601895072018913 :=
  (walkS_spec 1000 103000 6615601895072018913 (by simpa only [c_103] using w_103)).symm
theorem c_105 : Lt 105000 = 6620441721485812363 :=
  (walkS_spec 1000 104000 6620441721485812363 (by simpa only [c_104] using w_104)).symm
theorem c_106 : Lt 106000 = 6625179854929626329 :=
  (walkS_spec 1000 105000 6625179854929626329 (by simpa only [c_105] using w_105)).symm
theorem c_107 : Lt 107000 = 6629897803982890150 :=
  (walkS_spec 1000 106000 6629897803982890150 (by simpa only [c_106] using w_106)).symm
theorem c_108 : Lt 108000 = 6634567152388323521 :=
  (walkS_spec 1000 107000 6634567152388323521 (by simpa only [c_107] using w_107)).symm
theorem c_109 : Lt 109000 = 6639192575806384998 :=
  (walkS_spec 1000 108000 6639192575806384998 (by simpa only [c_108] using w_108)).symm
theorem c_110 : Lt 110000 = 6643745631151585649 :=
  (walkS_spec 1000 109000 6643745631151585649 (by simpa only [c_109] using w_109)).symm
theorem c_111 : Lt 111000 = 6648232954118903762 :=
  (walkS_spec 1000 110000 6648232954118903762 (by simpa only [c_110] using w_110)).symm
theorem c_112 : Lt 112000 = 6652738693332884054 :=
  (walkS_spec 1000 111000 6652738693332884054 (by simpa only [c_111] using w_111)).symm
theorem c_113 : Lt 113000 = 6657145696182332173 :=
  (walkS_spec 1000 112000 6657145696182332173 (by simpa only [c_112] using w_112)).symm
theorem c_114 : Lt 114000 = 6661586584718710094 :=
  (walkS_spec 1000 113000 6661586584718710094 (by simpa only [c_113] using w_113)).symm
theorem c_115 : Lt 115000 = 6665970046730170624 :=
  (walkS_spec 1000 114000 6665970046730170624 (by simpa only [c_114] using w_114)).symm
theorem c_116 : Lt 116000 = 6670248047441342741 :=
  (walkS_spec 1000 115000 6670248047441342741 (by simpa only [c_115] using w_115)).symm
theorem c_117 : Lt 117000 = 6674541235583940925 :=
  (walkS_spec 1000 116000 6674541235583940925 (by simpa only [c_116] using w_116)).symm
theorem c_118 : Lt 118000 = 6678820064222002188 :=
  (walkS_spec 1000 117000 6678820064222002188 (by simpa only [c_117] using w_117)).symm
theorem c_119 : Lt 119000 = 6683018893906618267 :=
  (walkS_spec 1000 118000 6683018893906618267 (by simpa only [c_118] using w_118)).symm
theorem c_120 : Lt 120000 = 6687206554484702760 :=
  (walkS_spec 1000 119000 6687206554484702760 (by simpa only [c_119] using w_119)).symm
theorem c_121 : Lt 121000 = 6691341463704370266 :=
  (walkS_spec 1000 120000 6691341463704370266 (by simpa only [c_120] using w_120)).symm
theorem c_122 : Lt 122000 = 6695414452891015997 :=
  (walkS_spec 1000 121000 6695414452891015997 (by simpa only [c_121] using w_121)).symm
theorem c_123 : Lt 123000 = 6699486504654875044 :=
  (walkS_spec 1000 122000 6699486504654875044 (by simpa only [c_122] using w_122)).symm
theorem c_124 : Lt 124000 = 6703566135293605854 :=
  (walkS_spec 1000 123000 6703566135293605854 (by simpa only [c_123] using w_123)).symm
theorem c_125 : Lt 125000 = 6707609846256649616 :=
  (walkS_spec 1000 124000 6707609846256649616 (by simpa only [c_124] using w_124)).symm
theorem c_126 : Lt 126000 = 6711552151962069658 :=
  (walkS_spec 1000 125000 6711552151962069658 (by simpa only [c_125] using w_125)).symm
theorem c_127 : Lt 127000 = 6715539164519801917 :=
  (walkS_spec 1000 126000 6715539164519801917 (by simpa only [c_126] using w_126)).symm
theorem c_128 : Lt 128000 = 6719482415920170262 :=
  (walkS_spec 1000 127000 6719482415920170262 (by simpa only [c_127] using w_127)).symm
theorem c_129 : Lt 129000 = 6723372341205862139 :=
  (walkS_spec 1000 128000 6723372341205862139 (by simpa only [c_128] using w_128)).symm
theorem c_130 : Lt 130000 = 6727269073361332994 :=
  (walkS_spec 1000 129000 6727269073361332994 (by simpa only [c_129] using w_129)).symm
theorem c_131 : Lt 131000 = 6731072587089282558 :=
  (walkS_spec 1000 130000 6731072587089282558 (by simpa only [c_130] using w_130)).symm
theorem c_132 : Lt 132000 = 6734875660393277758 :=
  (walkS_spec 1000 131000 6734875660393277758 (by simpa only [c_131] using w_131)).symm
theorem c_133 : Lt 133000 = 6738638775247437262 :=
  (walkS_spec 1000 132000 6738638775247437262 (by simpa only [c_132] using w_132)).symm
theorem c_134 : Lt 134000 = 6742390657824783779 :=
  (walkS_spec 1000 133000 6742390657824783779 (by simpa only [c_133] using w_133)).symm
theorem c_135 : Lt 135000 = 6746060703792373515 :=
  (walkS_spec 1000 134000 6746060703792373515 (by simpa only [c_134] using w_134)).symm
theorem c_136 : Lt 136000 = 6749757422632792613 :=
  (walkS_spec 1000 135000 6749757422632792613 (by simpa only [c_135] using w_135)).symm
theorem c_137 : Lt 137000 = 6753453381091269697 :=
  (walkS_spec 1000 136000 6753453381091269697 (by simpa only [c_136] using w_136)).symm
theorem c_138 : Lt 138000 = 6757093904261128892 :=
  (walkS_spec 1000 137000 6757093904261128892 (by simpa only [c_137] using w_137)).symm
theorem c_139 : Lt 139000 = 6760747087559032429 :=
  (walkS_spec 1000 138000 6760747087559032429 (by simpa only [c_138] using w_138)).symm
theorem c_140 : Lt 140000 = 6764289375758062501 :=
  (walkS_spec 1000 139000 6764289375758062501 (by simpa only [c_139] using w_139)).symm
theorem c_141 : Lt 141000 = 6767876150983055743 :=
  (walkS_spec 1000 140000 6767876150983055743 (by simpa only [c_140] using w_140)).symm
theorem c_142 : Lt 142000 = 6771405179907296656 :=
  (walkS_spec 1000 141000 6771405179907296656 (by simpa only [c_141] using w_141)).symm
theorem c_143 : Lt 143000 = 6774933504372483218 :=
  (walkS_spec 1000 142000 6774933504372483218 (by simpa only [c_142] using w_142)).symm
theorem c_144 : Lt 144000 = 6778382565504218659 :=
  (walkS_spec 1000 143000 6778382565504218659 (by simpa only [c_143] using w_143)).symm
theorem c_145 : Lt 145000 = 6781827103346562807 :=
  (walkS_spec 1000 144000 6781827103346562807 (by simpa only [c_144] using w_144)).symm
theorem c_146 : Lt 146000 = 6785282442498161141 :=
  (walkS_spec 1000 145000 6785282442498161141 (by simpa only [c_145] using w_145)).symm
theorem c_147 : Lt 147000 = 6788694386611773813 :=
  (walkS_spec 1000 146000 6788694386611773813 (by simpa only [c_146] using w_146)).symm
theorem c_148 : Lt 148000 = 6792127848307623369 :=
  (walkS_spec 1000 147000 6792127848307623369 (by simpa only [c_147] using w_147)).symm
theorem c_149 : Lt 149000 = 6795472087827430446 :=
  (walkS_spec 1000 148000 6795472087827430446 (by simpa only [c_148] using w_148)).symm
theorem c_150 : Lt 150000 = 6798779173123473292 :=
  (walkS_spec 1000 149000 6798779173123473292 (by simpa only [c_149] using w_149)).symm

/-- **`6.798779 ≤ ∑_{q ≤ 150000, q odd} μ²(q)/φ(q) ≤ 6.79878`** (kernel-checked). -/
theorem sum_bounds : 6.798779 ≤ S 150000 ∧ S 150000 ≤ 6.79878 := by
  have h := S_approx 150000
  rw [c_150] at h
  push_cast at h
  constructor <;> linarith [h.1, h.2]

end TernaryGoldbach.Prelim.SmallMuPhi
