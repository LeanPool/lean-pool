/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk00
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk01
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk02
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk03
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk04
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk05
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk06
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk07
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk08
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk09
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk10
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk11
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk12
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk13
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk14
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk15
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk16
public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Chunk17

/-!
# The kernel-checked Liouville estimate for the initial range
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open Finset
open TernaryGoldbach.Prelim (lam)

theorem s_0 : Pt 0 = 0 ∧ Qt 0 = 0 := by simp [Pt, Qt]

theorem c_0 : (Pt 1 = 1000000000000 ∧ Qt 1 = 0) ∧ ∀ k, 0 < k → k ≤ 1 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_0 u_0 (by norm_num) s_0
theorem c_1 : (Pt 6 = 1416666666666 ∧ Qt 6 = 1033333333333) ∧ ∀ k, 1 < k → k ≤ 6 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_1 u_1 (by norm_num) c_0.1
theorem c_2 : (Pt 19 = 1828373015871 ∧ Qt 19 = 1719366641268) ∧ ∀ k, 6 < k → k ≤ 19 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_2 u_2 (by norm_num) c_1.1
theorem c_3 : (Pt 74 = 2477505067336 ∧ Qt 74 = 2410517229857) ∧ ∀ k, 19 < k → k ≤ 74 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_3 u_3 (by norm_num) c_2.1
theorem c_4 : (Pt 1074 = 3786133200820 ∧ Qt 1074 = 3770693215793) ∧ ∀ k, 74 < k → k ≤ 1074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_4 u_4 (by norm_num) c_3.1
theorem c_5 : (Pt 2074 = 4116684851431 ∧ Qt 2074 = 4098006261995) ∧ ∀ k, 1074 < k → k ≤ 2074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_5 u_5 (by norm_num) c_4.1
theorem c_6 : (Pt 3074 = 4309788996379 ∧ Qt 3074 = 4298324236915) ∧ ∀ k, 2074 < k → k ≤ 3074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_6 u_6 (by norm_num) c_5.1
theorem c_7 : (Pt 4074 = 4448958589432 ∧ Qt 4074 = 4440760394837) ∧ ∀ k, 3074 < k → k ≤ 4074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_7 u_7 (by norm_num) c_6.1
theorem c_8 : (Pt 5074 = 4559288245479 ∧ Qt 5074 = 4549910695545) ∧ ∀ k, 4074 < k → k ≤ 5074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_8 u_8 (by norm_num) c_7.1
theorem c_9 : (Pt 6074 = 4649112566764 ∧ Qt 6074 = 4639958056690) ∧ ∀ k, 5074 < k → k ≤ 6074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_9 u_9 (by norm_num) c_8.1
theorem c_10 : (Pt 7074 = 4722345730546 ∧ Qt 7074 = 4719121980452) ∧ ∀ k, 6074 < k → k ≤ 7074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_10 u_10 (by norm_num) c_9.1
theorem c_11 : (Pt 8074 = 4792201999036 ∧ Qt 8074 = 4781479889320) ∧ ∀ k, 7074 < k → k ≤ 8074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_11 u_11 (by norm_num) c_10.1
theorem c_12 : (Pt 9074 = 4850174940652 ∧ Qt 9074 = 4840264281625) ∧ ∀ k, 8074 < k → k ≤ 9074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_12 u_12 (by norm_num) c_11.1
theorem c_13 : (Pt 10074 = 4899928051489 ∧ Qt 10074 = 4895050366783) ∧ ∀ k, 9074 < k → k ≤ 10074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_13 u_13 (by norm_num) c_12.1
theorem c_14 : (Pt 11074 = 4947131367342 ∧ Qt 11074 = 4942484739746) ∧ ∀ k, 10074 < k → k ≤ 11074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_14 u_14 (by norm_num) c_13.1
theorem c_15 : (Pt 12074 = 4991736503101 ∧ Qt 12074 = 4984330226063) ∧ ∀ k, 11074 < k → k ≤ 12074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_15 u_15 (by norm_num) c_14.1
theorem c_16 : (Pt 13074 = 5031701251877 ∧ Qt 13074 = 5023933454246) ∧ ∀ k, 12074 < k → k ≤ 13074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_16 u_16 (by norm_num) c_15.1
theorem c_17 : (Pt 14074 = 5068690747338 ∧ Qt 14074 = 5060644839353) ∧ ∀ k, 13074 < k → k ≤ 14074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_17 u_17 (by norm_num) c_16.1
theorem c_18 : (Pt 15074 = 5101973604045 ∧ Qt 15074 = 5096001907285) ∧ ∀ k, 14074 < k → k ≤ 15074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_18 u_18 (by norm_num) c_17.1
theorem c_19 : (Pt 16074 = 5132156739422 ∧ Qt 16074 = 5130048362262) ∧ ∀ k, 15074 < k → k ≤ 16074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_19 u_19 (by norm_num) c_18.1
theorem c_20 : (Pt 17074 = 5162575144609 ∧ Qt 17074 = 5159981913587) ∧ ∀ k, 16074 < k → k ≤ 17074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_20 u_20 (by norm_num) c_19.1
theorem c_21 : (Pt 18074 = 5191559891520 ∧ Qt 18074 = 5187913148863) ∧ ∀ k, 17074 < k → k ≤ 18074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_21 u_21 (by norm_num) c_20.1
theorem c_22 : (Pt 19074 = 5220186363161 ∧ Qt 19074 = 5213136936066) ∧ ∀ k, 18074 < k → k ≤ 19074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_22 u_22 (by norm_num) c_21.1
theorem c_23 : (Pt 20074 = 5245559241814 ∧ Qt 20074 = 5238862045318) ∧ ∀ k, 19074 < k → k ≤ 20074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_23 u_23 (by norm_num) c_22.1
theorem c_24 : (Pt 21074 = 5270401363267 ∧ Qt 21074 = 5262633349257) ∧ ∀ k, 20074 < k → k ≤ 21074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_24 u_24 (by norm_num) c_23.1
theorem c_25 : (Pt 22074 = 5292098974046 ∧ Qt 22074 = 5287295055345) ∧ ∀ k, 21074 < k → k ≤ 22074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_25 u_25 (by norm_num) c_24.1
theorem c_26 : (Pt 23074 = 5313905818360 ∧ Qt 23074 = 5309793226037) ∧ ∀ k, 22074 < k → k ≤ 23074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_26 u_26 (by norm_num) c_25.1
theorem c_27 : (Pt 24074 = 5334311877840 ∧ Qt 24074 = 5331812243416) ∧ ∀ k, 23074 < k → k ≤ 24074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_27 u_27 (by norm_num) c_26.1
theorem c_28 : (Pt 25074 = 5354810832011 ∧ Qt 25074 = 5352011493181) ∧ ∀ k, 24074 < k → k ≤ 25074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_28 u_28 (by norm_num) c_27.1
theorem c_29 : (Pt 26074 = 5374281191558 ∧ Qt 26074 = 5371647564906) ∧ ∀ k, 25074 < k → k ≤ 26074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_29 u_29 (by norm_num) c_28.1
theorem c_30 : (Pt 27074 = 5393251819111 ∧ Qt 27074 = 5390311437096) ∧ ∀ k, 26074 < k → k ≤ 27074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_30 u_30 (by norm_num) c_29.1
theorem c_31 : (Pt 28074 = 5411430367565 ∧ Qt 28074 = 5408402253677) ∧ ∀ k, 27074 < k → k ≤ 28074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_31 u_31 (by norm_num) c_30.1
theorem c_32 : (Pt 29074 = 5429420434689 ∧ Qt 29074 = 5425411996380) ∧ ∀ k, 28074 < k → k ≤ 29074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_32 u_32 (by norm_num) c_31.1
theorem c_33 : (Pt 30074 = 5446843094514 ∧ Qt 30074 = 5441805471354) ∧ ∀ k, 29074 < k → k ≤ 30074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_33 u_33 (by norm_num) c_32.1
theorem c_34 : (Pt 31074 = 5463781241090 ∧ Qt 31074 = 5457577234813) ∧ ∀ k, 30074 < k → k ≤ 31074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_34 u_34 (by norm_num) c_33.1
theorem c_35 : (Pt 32074 = 5479680107524 ∧ Qt 32074 = 5473352142636) ∧ ∀ k, 31074 < k → k ≤ 32074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_35 u_35 (by norm_num) c_34.1
theorem c_36 : (Pt 33074 = 5494294775455 ∧ Qt 33074 = 5489438745023) ∧ ∀ k, 32074 < k → k ≤ 33074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_36 u_36 (by norm_num) c_35.1
theorem c_37 : (Pt 34074 = 5508974644352 ∧ Qt 34074 = 5504545586863) ∧ ∀ k, 33074 < k → k ≤ 34074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_37 u_37 (by norm_num) c_36.1
theorem c_38 : (Pt 35074 = 5523462350542 ∧ Qt 35074 = 5518982946937) ∧ ∀ k, 34074 < k → k ≤ 35074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_38 u_38 (by norm_num) c_37.1
theorem c_39 : (Pt 36074 = 5537149188953 ∧ Qt 36074 = 5533407981859) ∧ ∀ k, 35074 < k → k ≤ 36074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_39 u_39 (by norm_num) c_38.1
theorem c_40 : (Pt 37074 = 5550606590439 ∧ Qt 37074 = 5547293737069) ∧ ∀ k, 36074 < k → k ≤ 37074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_40 u_40 (by norm_num) c_39.1
theorem c_41 : (Pt 38074 = 5563353626046 ∧ Qt 38074 = 5561162065934) ∧ ∀ k, 37074 < k → k ≤ 38074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_41 u_41 (by norm_num) c_40.1
theorem c_42 : (Pt 39074 = 5576261895179 ∧ Qt 39074 = 5574179109898) ∧ ∀ k, 38074 < k → k ≤ 39074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_42 u_42 (by norm_num) c_41.1
theorem c_43 : (Pt 40074 = 5589066966226 ∧ Qt 40074 = 5586644179844) ∧ ∀ k, 39074 < k → k ≤ 40074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_43 u_43 (by norm_num) c_42.1
theorem c_44 : (Pt 41074 = 5601266905480 ∧ Qt 41074 = 5599091509268) ∧ ∀ k, 40074 < k → k ≤ 41074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_44 u_44 (by norm_num) c_43.1
theorem c_45 : (Pt 42074 = 5612984691368 ∧ Qt 42074 = 5611428088355) ∧ ∀ k, 41074 < k → k ≤ 42074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_45 u_45 (by norm_num) c_44.1
theorem c_46 : (Pt 43074 = 5624633972869 ∧ Qt 43074 = 5623268124579) ∧ ∀ k, 42074 < k → k ≤ 43074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_46 u_46 (by norm_num) c_45.1
theorem c_47 : (Pt 44074 = 5636730230544 ∧ Qt 44074 = 5634122075650) ∧ ∀ k, 43074 < k → k ≤ 44074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_47 u_47 (by norm_num) c_46.1
theorem c_48 : (Pt 45074 = 5647862581724 ∧ Qt 45074 = 5645425016455) ∧ ∀ k, 44074 < k → k ≤ 45074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_48 u_48 (by norm_num) c_47.1
theorem c_49 : (Pt 46074 = 5659556067996 ∧ Qt 46074 = 5655674504912) ∧ ∀ k, 45074 < k → k ≤ 46074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_49 u_49 (by norm_num) c_48.1
theorem c_50 : (Pt 47074 = 5670805679098 ∧ Qt 47074 = 5665896694822) ∧ ∀ k, 46074 < k → k ≤ 47074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_50 u_50 (by norm_num) c_49.1
theorem c_51 : (Pt 48074 = 5681379189779 ∧ Qt 48074 = 5676343621535) ∧ ∀ k, 47074 < k → k ≤ 48074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_51 u_51 (by norm_num) c_50.1
theorem c_52 : (Pt 49074 = 5691944625633 ∧ Qt 49074 = 5686365845803) ∧ ∀ k, 48074 < k → k ≤ 49074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_52 u_52 (by norm_num) c_51.1
theorem c_53 : (Pt 50074 = 5701367450486 ∧ Qt 50074 = 5697115365300) ∧ ∀ k, 49074 < k → k ≤ 50074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_53 u_53 (by norm_num) c_52.1
theorem c_54 : (Pt 51074 = 5711410204514 ∧ Qt 51074 = 5706846065421) ∧ ∀ k, 50074 < k → k ≤ 51074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_54 u_54 (by norm_num) c_53.1
theorem c_55 : (Pt 52074 = 5720720127124 ∧ Qt 52074 = 5716926176744) ∧ ∀ k, 51074 < k → k ≤ 52074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_55 u_55 (by norm_num) c_54.1
theorem c_56 : (Pt 53074 = 5729984623961 ∧ Qt 53074 = 5726682880766) ∧ ∀ k, 52074 < k → k ≤ 53074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_56 u_56 (by norm_num) c_55.1
theorem c_57 : (Pt 54074 = 5739372858950 ∧ Qt 54074 = 5735960783758) ∧ ∀ k, 53074 < k → k ≤ 54074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_57 u_57 (by norm_num) c_56.1
theorem c_58 : (Pt 55074 = 5748627751702 ∧ Qt 55074 = 5745029979237) ∧ ∀ k, 54074 < k → k ≤ 55074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_58 u_58 (by norm_num) c_57.1
theorem c_59 : (Pt 56074 = 5757553236946 ∧ Qt 56074 = 5754098843115) ∧ ∀ k, 55074 < k → k ≤ 56074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_59 u_59 (by norm_num) c_58.1
theorem c_60 : (Pt 57074 = 5765685961012 ∧ Qt 57074 = 5763642386784) ∧ ∀ k, 56074 < k → k ≤ 57074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_60 u_60 (by norm_num) c_59.1
theorem c_61 : (Pt 58074 = 5774232127020 ∧ Qt 58074 = 5772465457376) ∧ ∀ k, 57074 < k → k ≤ 58074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_61 u_61 (by norm_num) c_60.1
theorem c_62 : (Pt 59074 = 5782428140501 ∧ Qt 59074 = 5781342133566) ∧ ∀ k, 58074 < k → k ≤ 59074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_62 u_62 (by norm_num) c_61.1
theorem c_63 : (Pt 60074 = 5790869351332 ∧ Qt 60074 = 5789687021711) ∧ ∀ k, 59074 < k → k ≤ 60074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_63 u_63 (by norm_num) c_62.1
theorem c_64 : (Pt 61074 = 5799075356816 ∧ Qt 61074 = 5797989987529) ∧ ∀ k, 60074 < k → k ≤ 61074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_64 u_64 (by norm_num) c_63.1
theorem c_65 : (Pt 62074 = 5807050197565 ∧ Qt 62074 = 5806255992421) ∧ ∀ k, 61074 < k → k ≤ 62074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_65 u_65 (by norm_num) c_64.1
theorem c_66 : (Pt 63074 = 5815217535194 ∧ Qt 63074 = 5814069945116) ∧ ∀ k, 62074 < k → k ≤ 63074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_66 u_66 (by norm_num) c_65.1
theorem c_67 : (Pt 64074 = 5822971500530 ∧ Qt 64074 = 5822045880723) ∧ ∀ k, 63074 < k → k ≤ 64074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_67 u_67 (by norm_num) c_66.1
theorem c_68 : (Pt 65074 = 5831441896136 ∧ Qt 65074 = 5829061783156) ∧ ∀ k, 64074 < k → k ≤ 65074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_68 u_68 (by norm_num) c_67.1
theorem c_69 : (Pt 66074 = 5839050880724 ∧ Qt 66074 = 5836702923974) ∧ ∀ k, 65074 < k → k ≤ 66074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_69 u_69 (by norm_num) c_68.1
theorem c_70 : (Pt 67074 = 5846968462380 ∧ Qt 67074 = 5843806390460) ∧ ∀ k, 66074 < k → k ≤ 67074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_70 u_70 (by norm_num) c_69.1
theorem c_71 : (Pt 68074 = 5853983479599 ∧ Qt 68074 = 5851590124485) ∧ ∀ k, 67074 < k → k ≤ 68074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_71 u_71 (by norm_num) c_70.1
theorem c_72 : (Pt 69074 = 5861682598316 ∧ Qt 69074 = 5858473943857) ∧ ∀ k, 68074 < k → k ≤ 69074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_72 u_72 (by norm_num) c_71.1
theorem c_73 : (Pt 70074 = 5868769148942 ∧ Qt 70074 = 5865760722274) ∧ ∀ k, 69074 < k → k ≤ 70074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_73 u_73 (by norm_num) c_72.1
theorem c_74 : (Pt 71074 = 5875896313568 ∧ Qt 71074 = 5872803218018) ∧ ∀ k, 70074 < k → k ≤ 71074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_74 u_74 (by norm_num) c_73.1
theorem c_75 : (Pt 72074 = 5882727623294 ∧ Qt 72074 = 5879943591401) ∧ ∀ k, 71074 < k → k ≤ 72074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_75 u_75 (by norm_num) c_74.1
theorem c_76 : (Pt 73074 = 5889329542111 ∧ Qt 73074 = 5887120834489) ∧ ∀ k, 72074 < k → k ≤ 73074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_76 u_76 (by norm_num) c_75.1
theorem c_77 : (Pt 74074 = 5896615747444 ∧ Qt 74074 = 5893426503484) ∧ ∀ k, 73074 < k → k ≤ 74074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_77 u_77 (by norm_num) c_76.1
theorem c_78 : (Pt 75074 = 5903186204361 ∧ Qt 75074 = 5900265656405) ∧ ∀ k, 74074 < k → k ≤ 75074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_78 u_78 (by norm_num) c_77.1
theorem c_79 : (Pt 76074 = 5909962036890 ∧ Qt 76074 = 5906721992846) ∧ ∀ k, 75074 < k → k ≤ 76074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_79 u_79 (by norm_num) c_78.1
theorem c_80 : (Pt 77074 = 5916779829389 ∧ Qt 77074 = 5912963563115) ∧ ∀ k, 76074 < k → k ≤ 77074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_80 u_80 (by norm_num) c_79.1
theorem c_81 : (Pt 78074 = 5923084697016 ∧ Qt 78074 = 5919549707470) ∧ ∀ k, 77074 < k → k ≤ 78074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_81 u_81 (by norm_num) c_80.1
theorem c_82 : (Pt 79074 = 5929677576686 ∧ Qt 79074 = 5925683774319) ∧ ∀ k, 78074 < k → k ≤ 79074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_82 u_82 (by norm_num) c_81.1
theorem c_83 : (Pt 80074 = 5935521257715 ∧ Qt 80074 = 5932407098070) ∧ ∀ k, 79074 < k → k ≤ 80074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_83 u_83 (by norm_num) c_82.1
theorem c_84 : (Pt 81074 = 5941640684728 ∧ Qt 81074 = 5938698704270) ∧ ∀ k, 80074 < k → k ≤ 81074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_84 u_84 (by norm_num) c_83.1
theorem c_85 : (Pt 82074 = 5947659991327 ∧ Qt 82074 = 5944938283513) ∧ ∀ k, 81074 < k → k ≤ 82074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_85 u_85 (by norm_num) c_84.1
theorem c_86 : (Pt 83074 = 5953581754962 ∧ Qt 83074 = 5951126943574) ∧ ∀ k, 82074 < k → k ≤ 83074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_86 u_86 (by norm_num) c_85.1
theorem c_87 : (Pt 84074 = 5959815687487 ∧ Qt 84074 = 5956858525534) ∧ ∀ k, 83074 < k → k ≤ 84074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_87 u_87 (by norm_num) c_86.1
theorem c_88 : (Pt 85074 = 5965869140879 ∧ Qt 85074 = 5962629104324) ∧ ∀ k, 84074 < k → k ≤ 85074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_88 u_88 (by norm_num) c_87.1
theorem c_89 : (Pt 86074 = 5971746416184 ∧ Qt 86074 = 5968437685630) ∧ ∀ k, 85074 < k → k ≤ 86074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_89 u_89 (by norm_num) c_88.1
theorem c_90 : (Pt 87074 = 5977255519983 ∧ Qt 87074 = 5974479455076) ∧ ∀ k, 86074 < k → k ≤ 87074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_90 u_90 (by norm_num) c_89.1
theorem c_91 : (Pt 88074 = 5982827797396 ∧ Qt 88074 = 5980326150329) ∧ ∀ k, 87074 < k → k ≤ 88074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_91 u_91 (by norm_num) c_90.1
theorem c_92 : (Pt 89074 = 5988314702858 ∧ Qt 89074 = 5986129295383) ∧ ∀ k, 88074 < k → k ≤ 89074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_92 u_92 (by norm_num) c_91.1
theorem c_93 : (Pt 90074 = 5993941043243 ∧ Qt 90074 = 5991666961955) ∧ ∀ k, 89074 < k → k ≤ 90074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_93 u_93 (by norm_num) c_92.1
theorem c_94 : (Pt 91074 = 5999527634157 ∧ Qt 91074 = 5997121117787) ∧ ∀ k, 90074 < k → k ≤ 91074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_94 u_94 (by norm_num) c_93.1
theorem c_95 : (Pt 92074 = 6004638452077 ∧ Qt 92074 = 6002930478434) ∧ ∀ k, 91074 < k → k ≤ 92074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_95 u_95 (by norm_num) c_94.1
theorem c_96 : (Pt 93074 = 6009877385589 ∧ Qt 93074 = 6008493760183) ∧ ∀ k, 92074 < k → k ≤ 93074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_96 u_96 (by norm_num) c_95.1
theorem c_97 : (Pt 94074 = 6015060107078 ∧ Qt 94074 = 6013997812007) ∧ ∀ k, 93074 < k → k ≤ 94074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_97 u_97 (by norm_num) c_96.1
theorem c_98 : (Pt 95074 = 6020219702028 ∧ Qt 95074 = 6019411989793) ∧ ∀ k, 94074 < k → k ≤ 95074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_98 u_98 (by norm_num) c_97.1
theorem c_99 : (Pt 96074 = 6025273064415 ∧ Qt 96074 = 6024821764304) ∧ ∀ k, 95074 < k → k ≤ 96074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_99 u_99 (by norm_num) c_98.1
theorem c_100 : (Pt 97074 = 6030377601779 ∧ Qt 97074 = 6030072019208) ∧ ∀ k, 96074 < k → k ≤ 97074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_100 u_100 (by norm_num) c_99.1
theorem c_101 : (Pt 98074 = 6035748635692 ∧ Qt 98074 = 6034949653808) ∧ ∀ k, 97074 < k → k ≤ 98074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_101 u_101 (by norm_num) c_100.1
theorem c_102 : (Pt 99074 = 6040992946174 ∧ Qt 99074 = 6039850041265) ∧ ∀ k, 98074 < k → k ≤ 99074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_102 u_102 (by norm_num) c_101.1
theorem c_103 : (Pt 100000 = 6045774596579 ∧ Qt 100000 = 6044371484002) ∧ ∀ k, 99074 < k → k ≤
  100000 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_103 u_103 (by norm_num) c_102.1


private theorem boundThrough22074 (k : ℕ) (lower : 0 < k) (upper : k ≤ 22074) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h0 : k ≤ 1
  · exact c_0.2 k (by omega) h0
  by_cases h1 : k ≤ 6
  · exact c_1.2 k (by omega) h1
  by_cases h2 : k ≤ 19
  · exact c_2.2 k (by omega) h2
  by_cases h3 : k ≤ 74
  · exact c_3.2 k (by omega) h3
  by_cases h4 : k ≤ 1074
  · exact c_4.2 k (by omega) h4
  by_cases h5 : k ≤ 2074
  · exact c_5.2 k (by omega) h5
  by_cases h6 : k ≤ 3074
  · exact c_6.2 k (by omega) h6
  by_cases h7 : k ≤ 4074
  · exact c_7.2 k (by omega) h7
  by_cases h8 : k ≤ 5074
  · exact c_8.2 k (by omega) h8
  by_cases h9 : k ≤ 6074
  · exact c_9.2 k (by omega) h9
  by_cases h10 : k ≤ 7074
  · exact c_10.2 k (by omega) h10
  by_cases h11 : k ≤ 8074
  · exact c_11.2 k (by omega) h11
  by_cases h12 : k ≤ 9074
  · exact c_12.2 k (by omega) h12
  by_cases h13 : k ≤ 10074
  · exact c_13.2 k (by omega) h13
  by_cases h14 : k ≤ 11074
  · exact c_14.2 k (by omega) h14
  by_cases h15 : k ≤ 12074
  · exact c_15.2 k (by omega) h15
  by_cases h16 : k ≤ 13074
  · exact c_16.2 k (by omega) h16
  by_cases h17 : k ≤ 14074
  · exact c_17.2 k (by omega) h17
  by_cases h18 : k ≤ 15074
  · exact c_18.2 k (by omega) h18
  by_cases h19 : k ≤ 16074
  · exact c_19.2 k (by omega) h19
  by_cases h20 : k ≤ 17074
  · exact c_20.2 k (by omega) h20
  by_cases h21 : k ≤ 18074
  · exact c_21.2 k (by omega) h21
  by_cases h22 : k ≤ 19074
  · exact c_22.2 k (by omega) h22
  by_cases h23 : k ≤ 20074
  · exact c_23.2 k (by omega) h23
  by_cases h24 : k ≤ 21074
  · exact c_24.2 k (by omega) h24
  exact c_25.2 k (by omega) upper

private theorem boundThrough48074 (k : ℕ) (lower : 22074 < k) (upper : k ≤ 48074) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h26 : k ≤ 23074
  · exact c_26.2 k (by omega) h26
  by_cases h27 : k ≤ 24074
  · exact c_27.2 k (by omega) h27
  by_cases h28 : k ≤ 25074
  · exact c_28.2 k (by omega) h28
  by_cases h29 : k ≤ 26074
  · exact c_29.2 k (by omega) h29
  by_cases h30 : k ≤ 27074
  · exact c_30.2 k (by omega) h30
  by_cases h31 : k ≤ 28074
  · exact c_31.2 k (by omega) h31
  by_cases h32 : k ≤ 29074
  · exact c_32.2 k (by omega) h32
  by_cases h33 : k ≤ 30074
  · exact c_33.2 k (by omega) h33
  by_cases h34 : k ≤ 31074
  · exact c_34.2 k (by omega) h34
  by_cases h35 : k ≤ 32074
  · exact c_35.2 k (by omega) h35
  by_cases h36 : k ≤ 33074
  · exact c_36.2 k (by omega) h36
  by_cases h37 : k ≤ 34074
  · exact c_37.2 k (by omega) h37
  by_cases h38 : k ≤ 35074
  · exact c_38.2 k (by omega) h38
  by_cases h39 : k ≤ 36074
  · exact c_39.2 k (by omega) h39
  by_cases h40 : k ≤ 37074
  · exact c_40.2 k (by omega) h40
  by_cases h41 : k ≤ 38074
  · exact c_41.2 k (by omega) h41
  by_cases h42 : k ≤ 39074
  · exact c_42.2 k (by omega) h42
  by_cases h43 : k ≤ 40074
  · exact c_43.2 k (by omega) h43
  by_cases h44 : k ≤ 41074
  · exact c_44.2 k (by omega) h44
  by_cases h45 : k ≤ 42074
  · exact c_45.2 k (by omega) h45
  by_cases h46 : k ≤ 43074
  · exact c_46.2 k (by omega) h46
  by_cases h47 : k ≤ 44074
  · exact c_47.2 k (by omega) h47
  by_cases h48 : k ≤ 45074
  · exact c_48.2 k (by omega) h48
  by_cases h49 : k ≤ 46074
  · exact c_49.2 k (by omega) h49
  by_cases h50 : k ≤ 47074
  · exact c_50.2 k (by omega) h50
  exact c_51.2 k (by omega) upper

private theorem boundThrough74074 (k : ℕ) (lower : 48074 < k) (upper : k ≤ 74074) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h52 : k ≤ 49074
  · exact c_52.2 k (by omega) h52
  by_cases h53 : k ≤ 50074
  · exact c_53.2 k (by omega) h53
  by_cases h54 : k ≤ 51074
  · exact c_54.2 k (by omega) h54
  by_cases h55 : k ≤ 52074
  · exact c_55.2 k (by omega) h55
  by_cases h56 : k ≤ 53074
  · exact c_56.2 k (by omega) h56
  by_cases h57 : k ≤ 54074
  · exact c_57.2 k (by omega) h57
  by_cases h58 : k ≤ 55074
  · exact c_58.2 k (by omega) h58
  by_cases h59 : k ≤ 56074
  · exact c_59.2 k (by omega) h59
  by_cases h60 : k ≤ 57074
  · exact c_60.2 k (by omega) h60
  by_cases h61 : k ≤ 58074
  · exact c_61.2 k (by omega) h61
  by_cases h62 : k ≤ 59074
  · exact c_62.2 k (by omega) h62
  by_cases h63 : k ≤ 60074
  · exact c_63.2 k (by omega) h63
  by_cases h64 : k ≤ 61074
  · exact c_64.2 k (by omega) h64
  by_cases h65 : k ≤ 62074
  · exact c_65.2 k (by omega) h65
  by_cases h66 : k ≤ 63074
  · exact c_66.2 k (by omega) h66
  by_cases h67 : k ≤ 64074
  · exact c_67.2 k (by omega) h67
  by_cases h68 : k ≤ 65074
  · exact c_68.2 k (by omega) h68
  by_cases h69 : k ≤ 66074
  · exact c_69.2 k (by omega) h69
  by_cases h70 : k ≤ 67074
  · exact c_70.2 k (by omega) h70
  by_cases h71 : k ≤ 68074
  · exact c_71.2 k (by omega) h71
  by_cases h72 : k ≤ 69074
  · exact c_72.2 k (by omega) h72
  by_cases h73 : k ≤ 70074
  · exact c_73.2 k (by omega) h73
  by_cases h74 : k ≤ 71074
  · exact c_74.2 k (by omega) h74
  by_cases h75 : k ≤ 72074
  · exact c_75.2 k (by omega) h75
  by_cases h76 : k ≤ 73074
  · exact c_76.2 k (by omega) h76
  exact c_77.2 k (by omega) upper

private theorem boundThrough100000 (k : ℕ) (lower : 74074 < k) (upper : k ≤ 100000) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h78 : k ≤ 75074
  · exact c_78.2 k (by omega) h78
  by_cases h79 : k ≤ 76074
  · exact c_79.2 k (by omega) h79
  by_cases h80 : k ≤ 77074
  · exact c_80.2 k (by omega) h80
  by_cases h81 : k ≤ 78074
  · exact c_81.2 k (by omega) h81
  by_cases h82 : k ≤ 79074
  · exact c_82.2 k (by omega) h82
  by_cases h83 : k ≤ 80074
  · exact c_83.2 k (by omega) h83
  by_cases h84 : k ≤ 81074
  · exact c_84.2 k (by omega) h84
  by_cases h85 : k ≤ 82074
  · exact c_85.2 k (by omega) h85
  by_cases h86 : k ≤ 83074
  · exact c_86.2 k (by omega) h86
  by_cases h87 : k ≤ 84074
  · exact c_87.2 k (by omega) h87
  by_cases h88 : k ≤ 85074
  · exact c_88.2 k (by omega) h88
  by_cases h89 : k ≤ 86074
  · exact c_89.2 k (by omega) h89
  by_cases h90 : k ≤ 87074
  · exact c_90.2 k (by omega) h90
  by_cases h91 : k ≤ 88074
  · exact c_91.2 k (by omega) h91
  by_cases h92 : k ≤ 89074
  · exact c_92.2 k (by omega) h92
  by_cases h93 : k ≤ 90074
  · exact c_93.2 k (by omega) h93
  by_cases h94 : k ≤ 91074
  · exact c_94.2 k (by omega) h94
  by_cases h95 : k ≤ 92074
  · exact c_95.2 k (by omega) h95
  by_cases h96 : k ≤ 93074
  · exact c_96.2 k (by omega) h96
  by_cases h97 : k ≤ 94074
  · exact c_97.2 k (by omega) h97
  by_cases h98 : k ≤ 95074
  · exact c_98.2 k (by omega) h98
  by_cases h99 : k ≤ 96074
  · exact c_99.2 k (by omega) h99
  by_cases h100 : k ≤ 97074
  · exact c_100.2 k (by omega) h100
  by_cases h101 : k ≤ 98074
  · exact c_101.2 k (by omega) h101
  by_cases h102 : k ≤ 99074
  · exact c_102.2 k (by omega) h102
  exact c_103.2 k (by omega) upper

/-- The kernel-checked bound for the weighted Liouville sum up to `10 ^ 5`. -/
theorem liouville_kernel (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 10 ^ 5) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  by_cases h26 : k ≤ 22074
  · exact boundThrough22074 k (by omega) h26
  by_cases h52 : k ≤ 48074
  · exact boundThrough48074 k (by omega) h52
  by_cases h78 : k ≤ 74074
  · exact boundThrough74074 k (by omega) h78
  exact boundThrough100000 k (by omega) (by omega)

end TernaryGoldbach.Prelim.SmallLiou
