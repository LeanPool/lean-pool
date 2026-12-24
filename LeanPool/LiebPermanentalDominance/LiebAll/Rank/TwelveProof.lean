/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelvePayment
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelvePrices

/-! # The width-twelve certificate -/
public section
namespace LiebAll.Rank
open Lieb.Durfee Twelve

private def batch : List (List ℕ × Plan) :=
  plan0 ++ plan1 ++ plan2 ++ plan3 ++ plan4 ++ plan5 ++
  plan6 ++ plan7 ++ plan8 ++ plan9 ++ plan10 ++ plan11 ++
  plan12 ++ plan13 ++ plan14 ++ plan15 ++ plan16 ++ plan17 ++
  plan18 ++ plan19 ++ plan20 ++ plan21 ++ plan22 ++ plan23 ++
  plan24 ++ plan25 ++ plan26 ++ plan27 ++ plan28 ++ plan29 ++
  plan30 ++ plan31 ++ plan32 ++ plan33 ++ plan34 ++ plan35 ++
  plan36 ++ plan37 ++ plan38 ++ plan39 ++ plan40 ++ plan41 ++
  plan42 ++ plan43 ++ plan44 ++ plan45 ++ plan46 ++ plan47 ++
  plan48 ++ plan49 ++ plan50

private theorem batch_types : batch.map Prod.fst = remaining := by decide +kernel

private theorem batch_valid : batch.all (fun a => verify a.1 a.2) = true := by
  simp only [batch,List.all_append,
    plan0_ok,plan1_ok,plan2_ok,plan3_ok,plan4_ok,plan5_ok,plan6_ok,
    plan7_ok,plan8_ok,plan9_ok,plan10_ok,plan11_ok,plan12_ok,plan13_ok,
    plan14_ok,plan15_ok,plan16_ok,plan17_ok,plan18_ok,plan19_ok,plan20_ok,
    plan21_ok,plan22_ok,plan23_ok,plan24_ok,plan25_ok,plan26_ok,plan27_ok,
    plan28_ok,plan29_ok,plan30_ok,plan31_ok,plan32_ok,plan33_ok,plan34_ok,
    plan35_ok,plan36_ok,plan37_ok,plan38_ok,plan39_ok,plan40_ok,plan41_ok,
    plan42_ok,plan43_ok,plan44_ok,plan45_ok,plan46_ok,plan47_ok,plan48_ok,
    plan49_ok,plan50_ok,Bool.and_true]

theorem twelve_sector_bound : SectorBound 12 10 12 := by
  apply payment_result
  intro L hL
  rw [← batch_types] at hL
  obtain ⟨⟨_,P⟩,hp,rfl⟩ := List.mem_map.mp hL
  exact ⟨P,List.all_eq_true.mp batch_valid _ hp⟩

end LiebAll.Rank
