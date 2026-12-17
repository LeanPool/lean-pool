/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Match
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Bridge
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck00
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck01
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck02
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck03
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck04
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck05
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck06
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck07
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck08
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck09
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck10
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck11
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck12
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck13
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck14
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck15
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck16
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck17
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck18
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck19
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShortCheck20

/-! # Short-support estimates through order 528 -/

public section

namespace Lieb.Tableau
namespace Machine

open YoungDiagram LiebAll.Cycles.Bands

private def Verified (i : ℕ) (z : Cell) (t : Targets) := ∃ c, (data i).test c z t = true

variable {n h : ℕ} {p : Nat.Partition n}

theorem estimates_small (hn : n ≤ 219) (hd : (data (select n h)).Spec p)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Estimates p (cellFor n h) (targets n) := by
  obtain ⟨c,ht⟩ := small_match (h := h) Verified hn
    ⟨148923793491, test0⟩ ⟨154440692142, test1⟩ ⟨154185364146, test2⟩
    ⟨153934434059, test3⟩ ⟨167743264557, test4⟩ ⟨185957747562, test5⟩
    ⟨193948333253, test6⟩ ⟨191216890688, test7⟩ ⟨154260440678, test8⟩
    ⟨186361194108, test9⟩ ⟨182666040960, test10⟩ ⟨182174495019, test11⟩
    ⟨220811866585, test12⟩ ⟨199398654901, test13⟩ ⟨216966326867, test14⟩
    ⟨196220751007, test15⟩ ⟨210145818146, test16⟩ ⟨165872925669, test17⟩
    ⟨191670340398, test18⟩ ⟨213950730877, test19⟩ ⟨201012755427, test20⟩
    ⟨187671733439, test21⟩ ⟨213176160132, test22⟩ ⟨229540012030, test23⟩
  exact hd.estimates ht hrow

theorem estimates_mid (hn : 220 ≤ n) (hd : (data (select n h)).Spec p)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    Estimates p (midFor n h).cell (midFor n h).target := by
  obtain ⟨c,ht⟩ := mid_match (h := h) Verified hn
    ⟨184129610108, test24⟩ ⟨201829507899, test25⟩ ⟨207440248160, test26⟩
    ⟨221345029227, test27⟩ ⟨223050927368, test28⟩ ⟨172388985499, test29⟩
    ⟨177798027855, test30⟩ ⟨180231981931, test31⟩ ⟨201253504473, test32⟩
    ⟨221838557000, test33⟩ ⟨228468096167, test34⟩ ⟨208335480987, test35⟩
    ⟨200127351209, test36⟩ ⟨190476202027, test37⟩ ⟨194489737856, test38⟩
    ⟨221070249286, test39⟩ ⟨272333719759, test40⟩ ⟨283142005344, test41⟩
    ⟨188838943638, test42⟩ ⟨206284718990, test43⟩ ⟨212104004197, test44⟩
    ⟨270913157204, test45⟩ ⟨205745894375, test46⟩ ⟨207384583390, test47⟩
    ⟨181130985438, test48⟩ ⟨183040627105, test49⟩ ⟨225882896707, test50⟩
    ⟨245518235424, test51⟩ ⟨251498088160, test52⟩ ⟨293261008345, test53⟩
    ⟨202468186450, test54⟩ ⟨218011032884, test55⟩ ⟨241113620345, test56⟩
    ⟨250118826558, test57⟩ ⟨279808252224, test58⟩ ⟨386271335681, test59⟩
    ⟨202775265336, test60⟩ ⟨190223224185, test61⟩ ⟨202053961211, test62⟩
    ⟨220999213666, test63⟩ ⟨244651941550, test64⟩ ⟨306820411070, test65⟩
    ⟨363354436764, test66⟩ ⟨398780143955, test67⟩ ⟨209332805077, test68⟩
    ⟨189353140809, test69⟩ ⟨204955774086, test70⟩ ⟨249808109545, test71⟩
    ⟨267991907988, test72⟩ ⟨399431277379, test73⟩ ⟨408036558033, test74⟩
    ⟨411035830686, test75⟩ ⟨204955774086, test76⟩ ⟨191923103980, test77⟩
    ⟨230505801633, test78⟩ ⟨257056060537, test79⟩ ⟨323090009029, test80⟩
    ⟨396686435528, test81⟩ ⟨514597050021, test82⟩ ⟨423053573673, test83⟩
    ⟨210936874670, test84⟩ ⟨211104980649, test85⟩ ⟨230989856107, test86⟩
    ⟨277672966401, test87⟩ ⟨320354747588, test88⟩ ⟨398634419470, test89⟩
    ⟨544606472834, test90⟩ ⟨646147832711, test91⟩ ⟨206782656396, test92⟩
    ⟨211802391731, test93⟩ ⟨227071724576, test94⟩ ⟨275294824151, test95⟩
    ⟨323255425822, test96⟩ ⟨517890001834, test97⟩ ⟨708967857096, test98⟩
    ⟨637882227084, test99⟩ ⟨212280565127, test100⟩
  exact hd.estimates ht hrow

end Machine

end Lieb.Tableau
