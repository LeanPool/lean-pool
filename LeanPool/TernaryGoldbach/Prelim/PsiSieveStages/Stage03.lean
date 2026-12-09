/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0360
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0376
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0392
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0408
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0424
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0440
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0456
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChunks.Batch0472
public import LeanPool.TernaryGoldbach.Prelim.PsiSieve2
public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage02

/-! Sieve estimates for checkpoints 360 through 479. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

theorem stg360 : (∀ t : ℝ, 1000000 ≤ t → t < 42626193 → RtT 2 1 1 10 t) ∧ InvT 42626193
  42619461328346725 42620037053939919 ∧
    ((17567979030 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((42626193 : ℕ) : ℝ) ∧ Real.log ((42626193
      : ℕ) : ℝ) ≤ ((17567979935 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg359
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs360 42373986 42367931372791793 42368504966465168 17562044795 17562045595 42626193
      42619461328346725 42620037053939919 17567979030 17567979935 (by norm_num) I0 L0 H0
      (resEqT_spec chunk360)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 42373986 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg361 : (∀ t : ℝ, 1000000 ≤ t → t < 42880744 → RtT 2 1 1 10 t) ∧ InvT 42880744
  42873887684177089 42874465571923333 ∧
    ((17573932971 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((42880744 : ℕ) : ℝ) ∧ Real.log ((42880744
      : ℕ) : ℝ) ≤ ((17573933881 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg360
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs361 42626193 42619461328346725 42620037053939919 17567979030 17567979935 42880744
      42873887684177089 42874465571923333 17573932971 17573933881 (by norm_num) I0 L0 H0
      (resEqT_spec chunk361)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 42626193 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg362 : (∀ t : ℝ, 1000000 ≤ t → t < 43078664 → RtT 2 1 1 10 t) ∧ InvT 43078664
  43069914899959565 43070494087138289 ∧
    ((17578538118 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((43078664 : ℕ) : ℝ) ∧ Real.log ((43078664
      : ℕ) : ℝ) ≤ ((17578538677 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg361
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs362 42880744 42873887684177089 42874465571923333 17573932971 17573933881 43078664
      43069914899959565 43070494087138289 17578538118 17578538677 (by norm_num) I0 L0 H0
      (resEqT_spec chunk362)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 42880744 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg363 : (∀ t : ℝ, 1000000 ≤ t → t < 43278534 → RtT 2 1 1 10 t) ∧ InvT 43278534
  43270001810462180 43270582319776757 ∧
    ((17583167037 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((43278534 : ℕ) : ℝ) ∧ Real.log ((43278534
      : ℕ) : ℝ) ≤ ((17583167604 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg362
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs363 43078664 43069914899959565 43070494087138289 17578538118 17578538677 43278534
      43270001810462180 43270582319776757 17583167037 17583167604 (by norm_num) I0 L0 H0
      (resEqT_spec chunk363)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 43078664 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg364 : (∀ t : ℝ, 1000000 ≤ t → t < 43473003 → RtT 2 1 1 10 t) ∧ InvT 43473003
  43465093747209284 43465675506338224 ∧
    ((17587650413 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((43473003 : ℕ) : ℝ) ∧ Real.log ((43473003
      : ℕ) : ℝ) ≤ ((17587650948 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg363
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs364 43278534 43270001810462180 43270582319776757 17583167037 17583167604 43473003
      43465093747209284 43465675506338224 17587650413 17587650948 (by norm_num) I0 L0 H0
      (resEqT_spec chunk364)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 43278534 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg365 : (∀ t : ℝ, 1000000 ≤ t → t < 43694231 → RtT 2 1 1 10 t) ∧ InvT 43694231
  43685656169468965 43686239536518003 ∧
    ((17592726298 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((43694231 : ℕ) : ℝ) ∧ Real.log ((43694231
      : ℕ) : ℝ) ≤ ((17592726977 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg364
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs365 43473003 43465093747209284 43465675506338224 17587650413 17587650948 43694231
      43685656169468965 43686239536518003 17592726298 17592726977 (by norm_num) I0 L0 H0
      (resEqT_spec chunk365)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 43473003 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg366 : (∀ t : ℝ, 1000000 ≤ t → t < 43869200 → RtT 2 1 1 10 t) ∧ InvT 43869200
  43860670479152929 43861254843411910 ∧
    ((17596722822 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((43869200 : ℕ) : ℝ) ∧ Real.log ((43869200
      : ℕ) : ℝ) ≤ ((17596723256 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg365
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs366 43694231 43685656169468965 43686239536518003 17592726298 17592726977 43869200
      43860670479152929 43861254843411910 17596722822 17596723256 (by norm_num) I0 L0 H0
      (resEqT_spec chunk366)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 43694231 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg367 : (∀ t : ℝ, 1000000 ≤ t → t < 44043593 → RtT 2 1 1 10 t) ∧ InvT 44043593
  44035442853804989 44036028222039052 ∧
    ((17600690235 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44043593 : ℕ) : ℝ) ∧ Real.log ((44043593
      : ℕ) : ℝ) ≤ ((17600690667 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg366
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs367 43869200 43860670479152929 43861254843411910 17596722822 17596723256 44043593
      44035442853804989 44036028222039052 17600690235 17600690667 (by norm_num) I0 L0 H0
      (resEqT_spec chunk367)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 43869200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg368 : (∀ t : ℝ, 1000000 ≤ t → t < 44222039 → RtT 2 1 1 10 t) ∧ InvT 44222039
  44213088980525186 44213675378478528 ∧
    ((17604733623 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44222039 : ℕ) : ℝ) ∧ Real.log ((44222039
      : ℕ) : ℝ) ≤ ((17604734062 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg367
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs368 44043593 44035442853804989 44036028222039052 17600690235 17600690667 44222039
      44213088980525186 44213675378478528 17604733623 17604734062 (by norm_num) I0 L0 H0
      (resEqT_spec chunk368)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44043593 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg369 : (∀ t : ℝ, 1000000 ≤ t → t < 44400439 → RtT 2 1 1 10 t) ∧ InvT 44400439
  44391198271998671 44391785695420106 ∧
    ((17608759697 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44400439 : ℕ) : ℝ) ∧ Real.log ((44400439
      : ℕ) : ℝ) ≤ ((17608760137 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg368
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs369 44222039 44213088980525186 44213675378478528 17604733623 17604734062 44400439
      44391198271998671 44391785695420106 17608759697 17608760137 (by norm_num) I0 L0 H0
      (resEqT_spec chunk369)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44222039 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg370 : (∀ t : ℝ, 1000000 ≤ t → t < 44573206 → RtT 2 1 1 10 t) ∧ InvT 44573206
  44564099638514840 44564688018498366 ∧
    ((17612643264 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44573206 : ℕ) : ℝ) ∧ Real.log ((44573206
      : ℕ) : ℝ) ≤ ((17612643682 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg369
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs370 44400439 44391198271998671 44391785695420106 17608759697 17608760137 44573206
      44564099638514840 44564688018498366 17612643264 17612643682 (by norm_num) I0 L0 H0
      (resEqT_spec chunk370)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44400439 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg371 : (∀ t : ℝ, 1000000 ≤ t → t < 44781638 → RtT 2 1 1 10 t) ∧ InvT 44781638
  44774104646430877 44774694427880288 ∧
    ((17617308458 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44781638 : ℕ) : ℝ) ∧ Real.log ((44781638
      : ℕ) : ℝ) ≤ ((17617309038 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg370
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs371 44573206 44564099638514840 44564688018498366 17612643264 17612643682 44781638
      44774104646430877 44774694427880288 17617308458 17617309038 (by norm_num) I0 L0 H0
      (resEqT_spec chunk371)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44573206 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg372 : (∀ t : ℝ, 1000000 ≤ t → t < 44996435 → RtT 2 1 1 10 t) ∧ InvT 44996435
  44988289076906670 44988880319132678 ∧
    ((17622093520 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((44996435 : ℕ) : ℝ) ∧ Real.log ((44996435
      : ℕ) : ℝ) ≤ ((17622094121 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg371
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs372 44781638 44774104646430877 44774694427880288 17617308458 17617309038 44996435
      44988289076906670 44988880319132678 17622093520 17622094121 (by norm_num) I0 L0 H0
      (resEqT_spec chunk372)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44781638 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg373 : (∀ t : ℝ, 1000000 ≤ t → t < 45219381 → RtT 2 1 1 10 t) ∧ InvT 45219381
  45211133211448980 45211726028053018 ∧
    ((17627036015 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((45219381 : ℕ) : ℝ) ∧ Real.log ((45219381
      : ℕ) : ℝ) ≤ ((17627036659 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg372
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs373 44996435 44988289076906670 44988880319132678 17622093520 17622094121 45219381
      45211133211448980 45211726028053018 17627036015 17627036659 (by norm_num) I0 L0 H0
      (resEqT_spec chunk373)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 44996435 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg374 : (∀ t : ℝ, 1000000 ≤ t → t < 45462660 → RtT 2 1 1 10 t) ∧ InvT 45462660
  45457172573286890 45457767272533968 ∧
    ((17632401510 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((45462660 : ℕ) : ℝ) ∧ Real.log ((45462660
      : ℕ) : ℝ) ≤ ((17632402267 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg373
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs374 45219381 45211133211448980 45211726028053018 17627036015 17627036659 45462660
      45457172573286890 45457767272533968 17632401510 17632402267 (by norm_num) I0 L0 H0
      (resEqT_spec chunk374)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 45219381 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg375 : (∀ t : ℝ, 1000000 ≤ t → t < 45675556 → RtT 2 1 1 10 t) ∧ InvT 45675556
  45670640404435888 45671236524290679 ∧
    ((17637073545 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((45675556 : ℕ) : ℝ) ∧ Real.log ((45675556
      : ℕ) : ℝ) ≤ ((17637074122 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg374
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs375 45462660 45457172573286890 45457767272533968 17632401510 17632402267 45675556
      45670640404435888 45671236524290679 17637073545 17637074122 (by norm_num) I0 L0 H0
      (resEqT_spec chunk375)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 45462660 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg376 : (∀ t : ℝ, 1000000 ≤ t → t < 45886192 → RtT 2 1 1 10 t) ∧ InvT 45886192
  45880812897671805 45881410398624998 ∧
    ((17641674525 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((45886192 : ℕ) : ℝ) ∧ Real.log ((45886192
      : ℕ) : ℝ) ≤ ((17641675084 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg375
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs376 45675556 45670640404435888 45671236524290679 17637073545 17637074122 45886192
      45880812897671805 45881410398624998 17641674525 17641675084 (by norm_num) I0 L0 H0
      (resEqT_spec chunk376)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 45675556 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg377 : (∀ t : ℝ, 1000000 ≤ t → t < 46084558 → RtT 2 1 1 10 t) ∧ InvT 46084558
  46079693520971056 46080292243346620 ∧
    ((17645988236 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((46084558 : ℕ) : ℝ) ∧ Real.log ((46084558
      : ℕ) : ℝ) ≤ ((17645988730 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg376
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs377 45886192 45880812897671805 45881410398624998 17641674525 17641675084 46084558
      46079693520971056 46080292243346620 17645988236 17645988730 (by norm_num) I0 L0 H0
      (resEqT_spec chunk377)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 45886192 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg378 : (∀ t : ℝ, 1000000 ≤ t → t < 46313800 → RtT 2 1 1 10 t) ∧ InvT 46313800
  46307552161685674 46308152497126388 ∧
    ((17650950204 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((46313800 : ℕ) : ℝ) ∧ Real.log ((46313800
      : ℕ) : ℝ) ≤ ((17650950856 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg377
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs378 46084558 46079693520971056 46080292243346620 17645988236 17645988730 46313800
      46307552161685674 46308152497126388 17650950204 17650950856 (by norm_num) I0 L0 H0
      (resEqT_spec chunk378)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 46084558 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg379 : (∀ t : ℝ, 1000000 ≤ t → t < 46561858 → RtT 2 1 1 10 t) ∧ InvT 46561858
  46555513969412485 46556116187661268 ∧
    ((17656291898 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((46561858 : ℕ) : ℝ) ∧ Real.log ((46561858
      : ℕ) : ℝ) ≤ ((17656292635 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg378
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs379 46313800 46307552161685674 46308152497126388 17650950204 17650950856 46561858
      46555513969412485 46556116187661268 17656291898 17656292635 (by norm_num) I0 L0 H0
      (resEqT_spec chunk379)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 46313800 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg380 : (∀ t : ℝ, 1000000 ≤ t → t < 46792048 → RtT 2 1 1 10 t) ∧ InvT 46792048
  46786454349510922 46787058188901289 ∧
    ((17661223513 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((46792048 : ℕ) : ℝ) ∧ Real.log ((46792048
      : ℕ) : ℝ) ≤ ((17661224148 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg379
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs380 46561858 46555513969412485 46556116187661268 17656291898 17656292635 46792048
      46786454349510922 46787058188901289 17661223513 17661224148 (by norm_num) I0 L0 H0
      (resEqT_spec chunk380)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 46561858 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg381 : (∀ t : ℝ, 1000000 ≤ t → t < 47009758 → RtT 2 1 1 10 t) ∧ InvT 47009758
  47004545434006814 47005150711448491 ∧
    ((17665865472 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((47009758 : ℕ) : ℝ) ∧ Real.log ((47009758
      : ℕ) : ℝ) ≤ ((17665866041 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg380
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs381 46792048 46786454349510922 46787058188901289 17661223513 17661224148 47009758
      47004545434006814 47005150711448491 17665865472 17665866041 (by norm_num) I0 L0 H0
      (resEqT_spec chunk381)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 46792048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg382 : (∀ t : ℝ, 1000000 ≤ t → t < 47247768 → RtT 2 1 1 10 t) ∧ InvT 47247768
  47241760505182353 47242367489549940 ∧
    ((17670915637 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((47247768 : ℕ) : ℝ) ∧ Real.log ((47247768
      : ℕ) : ℝ) ≤ ((17670916308 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg381
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs382 47009758 47004545434006814 47005150711448491 17665865472 17665866041 47247768
      47241760505182353 47242367489549940 17670915637 17670916308 (by norm_num) I0 L0 H0
      (resEqT_spec chunk382)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 47009758 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg383 : (∀ t : ℝ, 1000000 ≤ t → t < 47486266 → RtT 2 1 1 10 t) ∧ InvT 47486266
  47480103552004101 47480712241897599 ∧
    ((17675950756 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((47486266 : ℕ) : ℝ) ∧ Real.log ((47486266
      : ℕ) : ℝ) ≤ ((17675951418 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg382
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs383 47247768 47241760505182353 47242367489549940 17670915637 17670916308 47486266
      47480103552004101 47480712241897599 17675950756 17675951418 (by norm_num) I0 L0 H0
      (resEqT_spec chunk383)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 47247768 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg384 : (∀ t : ℝ, 1000000 ≤ t → t < 47736808 → RtT 2 1 1 10 t) ∧ InvT 47736808
  47729936297041319 47730546858734713 ∧
    ((17681212952 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((47736808 : ℕ) : ℝ) ∧ Real.log ((47736808
      : ℕ) : ℝ) ≤ ((17681213674 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg383
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs384 47486266 47480103552004101 47480712241897599 17675950756 17675951418 47736808
      47729936297041319 47730546858734713 17681212952 17681213674 (by norm_num) I0 L0 H0
      (resEqT_spec chunk384)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 47486266 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg385 : (∀ t : ℝ, 1000000 ≤ t → t < 48003019 → RtT 2 1 1 10 t) ∧ InvT 48003019
  47995478039730217 47996090696436908 ∧
    ((17686774064 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((48003019 : ℕ) : ℝ) ∧ Real.log ((48003019
      : ℕ) : ℝ) ≤ ((17686774859 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg384
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs385 47736808 47729936297041319 47730546858734713 17681212952 17681213674 48003019
      47995478039730217 47996090696436908 17686774064 17686774859 (by norm_num) I0 L0 H0
      (resEqT_spec chunk385)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 47736808 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg386 : (∀ t : ℝ, 1000000 ≤ t → t < 48238477 → RtT 2 1 1 10 t) ∧ InvT 48238477
  48229558642254506 48230172928358274 ∧
    ((17691667226 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((48238477 : ℕ) : ℝ) ∧ Real.log ((48238477
      : ℕ) : ℝ) ≤ ((17691667851 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg385
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs386 48003019 47995478039730217 47996090696436908 17686774064 17686774859 48238477
      48229558642254506 48230172928358274 17691667226 17691667851 (by norm_num) I0 L0 H0
      (resEqT_spec chunk386)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 48003019 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg387 : (∀ t : ℝ, 1000000 ≤ t → t < 48455186 → RtT 2 1 1 10 t) ∧ InvT 48455186
  48446272853108986 48446888518863142 ∧
    ((17696149659 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((48455186 : ℕ) : ℝ) ∧ Real.log ((48455186
      : ℕ) : ℝ) ≤ ((17696150197 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg386
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs387 48238477 48229558642254506 48230172928358274 17691667226 17691667851 48455186
      48446272853108986 48446888518863142 17696149659 17696150197 (by norm_num) I0 L0 H0
      (resEqT_spec chunk387)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 48238477 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg388 : (∀ t : ℝ, 1000000 ≤ t → t < 48669417 → RtT 2 1 1 10 t) ∧ InvT 48669417
  48660776214400974 48661393225015245 ∧
    ((17700561142 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((48669417 : ℕ) : ℝ) ∧ Real.log ((48669417
      : ℕ) : ℝ) ≤ ((17700561666 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg387
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs388 48455186 48446272853108986 48446888518863142 17696149659 17696150197 48669417
      48660776214400974 48661393225015245 17700561142 17700561666 (by norm_num) I0 L0 H0
      (resEqT_spec chunk388)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 48455186 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg389 : (∀ t : ℝ, 1000000 ≤ t → t < 48852220 → RtT 2 1 1 10 t) ∧ InvT 48852220
  48843057813184966 48843675802228893 ∧
    ((17704310185 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((48852220 : ℕ) : ℝ) ∧ Real.log ((48852220
      : ℕ) : ℝ) ≤ ((17704310578 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg388
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs389 48669417 48660776214400974 48661393225015245 17700561142 17700561666 48852220
      48843057813184966 48843675802228893 17704310185 17704310578 (by norm_num) I0 L0 H0
      (resEqT_spec chunk389)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 48669417 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg390 : (∀ t : ℝ, 1000000 ≤ t → t < 49040002 → RtT 2 1 1 10 t) ∧ InvT 49040002
  49030336069882993 49030955077627888 ∧
    ((17708146690 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((49040002 : ℕ) : ℝ) ∧ Real.log ((49040002
      : ℕ) : ℝ) ≤ ((17708147091 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg389
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs390 48852220 48843057813184966 48843675802228893 17704310185 17704310578 49040002
      49030336069882993 49030955077627888 17708146690 17708147091 (by norm_num) I0 L0 H0
      (resEqT_spec chunk390)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 48852220 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg391 : (∀ t : ℝ, 1000000 ≤ t → t < 49220633 → RtT 2 1 1 10 t) ∧ InvT 49220633
  49211809873266242 49212429827996349 ∧
    ((17711823274 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((49220633 : ℕ) : ℝ) ∧ Real.log ((49220633
      : ℕ) : ℝ) ≤ ((17711823651 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg390
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs391 49040002 49030336069882993 49030955077627888 17708146690 17708147091 49220633
      49211809873266242 49212429827996349 17711823274 17711823651 (by norm_num) I0 L0 H0
      (resEqT_spec chunk391)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 49040002 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg392 : (∀ t : ℝ, 1000000 ≤ t → t < 49425433 → RtT 2 1 1 10 t) ∧ InvT 49425433
  49417131175094477 49417752338520990 ∧
    ((17715975453 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((49425433 : ℕ) : ℝ) ∧ Real.log ((49425433
      : ℕ) : ℝ) ≤ ((17715975922 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg391
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs392 49220633 49211809873266242 49212429827996349 17711823274 17711823651 49425433
      49417131175094477 49417752338520990 17715975453 17715975922 (by norm_num) I0 L0 H0
      (resEqT_spec chunk392)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 49220633 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg393 : (∀ t : ℝ, 1000000 ≤ t → t < 49681978 → RtT 2 1 1 10 t) ∧ InvT 49681978
  49675006196750484 49675629259882954 ∧
    ((17721152458 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((49681978 : ℕ) : ℝ) ∧ Real.log ((49681978
      : ℕ) : ℝ) ≤ ((17721153160 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg392
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs393 49425433 49417131175094477 49417752338520990 17715975453 17715975922 49681978
      49675006196750484 49675629259882954 17721152458 17721153160 (by norm_num) I0 L0 H0
      (resEqT_spec chunk393)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 49425433 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg394 : (∀ t : ℝ, 1000000 ≤ t → t < 49956372 → RtT 2 1 1 10 t) ∧ InvT 49956372
  49949637130554430 49950262334556572 ∧
    ((17726660230 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((49956372 : ℕ) : ℝ) ∧ Real.log ((49956372
      : ℕ) : ℝ) ≤ ((17726661014 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg393
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs394 49681978 49675006196750484 49675629259882954 17721152458 17721153160 49956372
      49949637130554430 49950262334556572 17726660230 17726661014 (by norm_num) I0 L0 H0
      (resEqT_spec chunk394)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 49681978 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg395 : (∀ t : ℝ, 1000000 ≤ t → t < 50000000 → RtT 2 1 1 10 t) ∧ InvT 50000000
  49993405171941497 49994030692734503 ∧
    ((17727533512 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((50000000 : ℕ) : ℝ) ∧ Real.log ((50000000
      : ℕ) : ℝ) ≤ ((17727533615 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg394
  obtain ⟨R, I, L, H⟩ := outerT_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs395 49956372 49949637130554430 49950262334556572 17726660230 17726661014 50000000
      49993405171941497 49994030692734503 17727533512 17727533615 (by norm_num) I0 L0 H0
      (resEqT_spec chunk395)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 49956372 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg396 : (∀ t : ℝ, 1000000 ≤ t → t < 50274530 → RtT 2 1 1 10 t) ∧ InvT 50274530
  50266840413198238 50267468051996794 ∧
    ((17733008759 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((50274530 : ℕ) : ℝ) ∧ Real.log ((50274530
      : ℕ) : ℝ) ≤ ((17733009532 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg395
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs396 50000000 49993405171941497 49994030692734503 17727533512 17727533615 50274530
      50266840413198238 50267468051996794 17733008759 17733009532 (by norm_num) I0 L0 H0
      (resEqT_spec chunk396)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 50000000 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg397 : (∀ t : ℝ, 1000000 ≤ t → t < 50547837 → RtT 2 1 1 10 t) ∧ InvT 50547837
  50540714351872539 50541344091396183 ∧
    ((17738430332 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((50547837 : ℕ) : ℝ) ∧ Real.log ((50547837
      : ℕ) : ℝ) ≤ ((17738431095 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg396
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs397 50274530 50266840413198238 50267468051996794 17733008759 17733009532 50547837
      50540714351872539 50541344091396183 17738430332 17738431095 (by norm_num) I0 L0 H0
      (resEqT_spec chunk397)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 50274530 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg398 : (∀ t : ℝ, 1000000 ≤ t → t < 50819290 → RtT 2 1 1 10 t) ∧ InvT 50819290
  50812631290639876 50813263089807581 ∧
    ((17743786192 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((50819290 : ℕ) : ℝ) ∧ Real.log ((50819290
      : ℕ) : ℝ) ≤ ((17743786937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg397
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs398 50547837 50540714351872539 50541344091396183 17738430332 17738431095 50819290
      50812631290639876 50813263089807581 17743786192 17743786937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk398)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 50547837 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg399 : (∀ t : ℝ, 1000000 ≤ t → t < 51082719 → RtT 2 1 1 10 t) ∧ InvT 51082719
  51074974868074723 51075608589553776 ∧
    ((17748956467 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((51082719 : ℕ) : ℝ) ∧ Real.log ((51082719
      : ℕ) : ℝ) ≤ ((17748957167 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg398
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs399 50819290 50812631290639876 50813263089807581 17743786192 17743786937 51082719
      51074974868074723 51075608589553776 17748956467 17748957167 (by norm_num) I0 L0 H0
      (resEqT_spec chunk399)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 50819290 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg400 : (∀ t : ℝ, 1000000 ≤ t → t < 51342616 → RtT 2 1 1 10 t) ∧ InvT 51342616
  51334660563244030 51335296147953754 ∧
    ((17754031351 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((51342616 : ℕ) : ℝ) ∧ Real.log ((51342616
      : ℕ) : ℝ) ≤ ((17754032020 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg399
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs400 51082719 51074974868074723 51075608589553776 17748956467 17748957167 51342616
      51334660563244030 51335296147953754 17754031351 17754032020 (by norm_num) I0 L0 H0
      (resEqT_spec chunk400)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 51082719 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg401 : (∀ t : ℝ, 1000000 ≤ t → t < 51613810 → RtT 2 1 1 10 t) ∧ InvT 51613810
  51607295416514812 51607933031065983 ∧
    ((17759299469 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((51613810 : ℕ) : ℝ) ∧ Real.log ((51613810
      : ℕ) : ℝ) ≤ ((17759300193 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg400
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs401 51342616 51334660563244030 51335296147953754 17754031351 17754032020 51613810
      51607295416514812 51607933031065983 17759299469 17759300193 (by norm_num) I0 L0 H0
      (resEqT_spec chunk401)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 51342616 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg402 : (∀ t : ℝ, 1000000 ≤ t → t < 51881148 → RtT 2 1 1 10 t) ∧ InvT 51881148
  51875143875653887 51875783449534162 ∧
    ((17764465692 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((51881148 : ℕ) : ℝ) ∧ Real.log ((51881148
      : ℕ) : ℝ) ≤ ((17764466397 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg401
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs402 51613810 51607295416514812 51607933031065983 17759299469 17759300193 51881148
      51875143875653887 51875783449534162 17764465692 17764466397 (by norm_num) I0 L0 H0
      (resEqT_spec chunk402)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 51613810 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg403 : (∀ t : ℝ, 1000000 ≤ t → t < 52134520 → RtT 2 1 1 10 t) ∧ InvT 52134520
  52128125967112524 52128767281229547 ∧
    ((17769337549 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((52134520 : ℕ) : ℝ) ∧ Real.log ((52134520
      : ℕ) : ℝ) ≤ ((17769338174 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg402
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs403 51881148 51875143875653887 51875783449534162 17764465692 17764466397 52134520
      52128125967112524 52128767281229547 17769337549 17769338174 (by norm_num) I0 L0 H0
      (resEqT_spec chunk403)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 51881148 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg404 : (∀ t : ℝ, 1000000 ≤ t → t < 52409190 → RtT 2 1 1 10 t) ∧ InvT 52409190
  52402222088385920 52402865435592926 ∧
    ((17774592158 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((52409190 : ℕ) : ℝ) ∧ Real.log ((52409190
      : ℕ) : ℝ) ≤ ((17774592876 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg403
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs404 52134520 52128125967112524 52128767281229547 17769337549 17769338174 52409190
      52402222088385920 52402865435592926 17774592158 17774592876 (by norm_num) I0 L0 H0
      (resEqT_spec chunk404)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 52134520 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg405 : (∀ t : ℝ, 1000000 ≤ t → t < 52690417 → RtT 2 1 1 10 t) ∧ InvT 52690417
  52683119743232046 52683765211192310 ∧
    ((17779943781 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((52690417 : ℕ) : ℝ) ∧ Real.log ((52690417
      : ℕ) : ℝ) ≤ ((17779944529 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg404
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs405 52409190 52402222088385920 52402865435592926 17774592158 17774592876 52690417
      52683119743232046 52683765211192310 17779943781 17779944529 (by norm_num) I0 L0 H0
      (resEqT_spec chunk405)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 52409190 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg406 : (∀ t : ℝ, 1000000 ≤ t → t < 52975562 → RtT 2 1 1 10 t) ∧ InvT 52975562
  52968352255271166 52968999893678672 ∧
    ((17785340894 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((52975562 : ℕ) : ℝ) ∧ Real.log ((52975562
      : ℕ) : ℝ) ≤ ((17785341648 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg405
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs406 52690417 52683119743232046 52683765211192310 17779943781 17779944529 52975562
      52968352255271166 52968999893678672 17785340894 17785341648 (by norm_num) I0 L0 H0
      (resEqT_spec chunk406)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 52690417 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg407 : (∀ t : ℝ, 1000000 ≤ t → t < 53258860 → RtT 2 1 1 10 t) ∧ InvT 53258860
  53252230086702616 53252879860326248 ∧
    ((17790674366 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((53258860 : ℕ) : ℝ) ∧ Real.log ((53258860
      : ℕ) : ℝ) ≤ ((17790675101 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg406
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs407 52975562 52968352255271166 52968999893678672 17785340894 17785341648 53258860
      53252230086702616 53252879860326248 17790674366 17790675101 (by norm_num) I0 L0 H0
      (resEqT_spec chunk407)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 52975562 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg408 : (∀ t : ℝ, 1000000 ≤ t → t < 53527387 → RtT 2 1 1 10 t) ∧ InvT 53527387
  53519571716920314 53520223390399799 ∧
    ((17795703656 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((53527387 : ℕ) : ℝ) ∧ Real.log ((53527387
      : ℕ) : ℝ) ≤ ((17795704321 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg407
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs408 53258860 53252230086702616 53252879860326248 17790674366 17790675101 53527387
      53519571716920314 53520223390399799 17795703656 17795704321 (by norm_num) I0 L0 H0
      (resEqT_spec chunk408)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 53258860 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg409 : (∀ t : ℝ, 1000000 ≤ t → t < 53780454 → RtT 2 1 1 10 t) ∧ InvT 53780454
  53771929664446467 53772583018794898 ∧
    ((17800420356 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((53780454 : ℕ) : ℝ) ∧ Real.log ((53780454
      : ℕ) : ℝ) ≤ ((17800420944 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg408
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs409 53527387 53519571716920314 53520223390399799 17795703656 17795704321 53780454
      53771929664446467 53772583018794898 17800420356 17800420944 (by norm_num) I0 L0 H0
      (resEqT_spec chunk409)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 53527387 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg410 : (∀ t : ℝ, 1000000 ≤ t → t < 54031060 → RtT 2 1 1 10 t) ∧ InvT 54031060
  54022502465189628 54023157464956593 ∧
    ((17805069337 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((54031060 : ℕ) : ℝ) ∧ Real.log ((54031060
      : ℕ) : ℝ) ≤ ((17805069914 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg409
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs410 53780454 53771929664446467 53772583018794898 17800420356 17800420944 54031060
      54022502465189628 54023157464956593 17805069337 17805069914 (by norm_num) I0 L0 H0
      (resEqT_spec chunk410)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 53780454 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg411 : (∀ t : ℝ, 1000000 ≤ t → t < 54276832 → RtT 2 1 1 10 t) ∧ InvT 54276832
  54267655247015356 54268311824526348 ∧
    ((17809607753 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((54276832 : ℕ) : ℝ) ∧ Real.log ((54276832
      : ℕ) : ℝ) ≤ ((17809608301 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg410
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs411 54031060 54022502465189628 54023157464956593 17805069337 17805069914 54276832
      54267655247015356 54268311824526348 17809607753 17809608301 (by norm_num) I0 L0 H0
      (resEqT_spec chunk411)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 54031060 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg412 : (∀ t : ℝ, 1000000 ≤ t → t < 54481067 → RtT 2 1 1 10 t) ∧ InvT 54481067
  54470830318036027 54471487977981968 ∧
    ((17813363611 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((54481067 : ℕ) : ℝ) ∧ Real.log ((54481067
      : ℕ) : ℝ) ≤ ((17813364002 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg411
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs412 54276832 54267655247015356 54268311824526348 17809607753 17809608301 54481067
      54470830318036027 54471487977981968 17813363611 17813364002 (by norm_num) I0 L0 H0
      (resEqT_spec chunk412)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 54276832 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg413 : (∀ t : ℝ, 1000000 ≤ t → t < 54678769 → RtT 2 1 1 10 t) ∧ InvT 54678769
  54669967890804782 54670626576230414 ∧
    ((17816985875 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((54678769 : ℕ) : ℝ) ∧ Real.log ((54678769
      : ℕ) : ℝ) ≤ ((17816986241 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg412
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs413 54481067 54470830318036027 54471487977981968 17813363611 17813364002 54678769
      54669967890804782 54670626576230414 17816985875 17816986241 (by norm_num) I0 L0 H0
      (resEqT_spec chunk413)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 54481067 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg414 : (∀ t : ℝ, 1000000 ≤ t → t < 54876120 → RtT 2 1 1 10 t) ∧ InvT 54876120
  54865386067091957 54866045746853321 ∧
    ((17820588664 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((54876120 : ℕ) : ℝ) ∧ Real.log ((54876120
      : ℕ) : ℝ) ≤ ((17820589020 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg413
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs414 54678769 54669967890804782 54670626576230414 17816985875 17816986241 54876120
      54865386067091957 54866045746853321 17820588664 17820589020 (by norm_num) I0 L0 H0
      (resEqT_spec chunk414)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 54678769 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg415 : (∀ t : ℝ, 1000000 ≤ t → t < 55028482 → RtT 2 1 1 10 t) ∧ InvT 55028482
  55018084514269434 55018744797398014 ∧
    ((17823361344 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((55028482 : ℕ) : ℝ) ∧ Real.log ((55028482
      : ℕ) : ℝ) ≤ ((17823361581 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg414
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs415 54876120 54865386067091957 54866045746853321 17820588664 17820589020 55028482
      55018084514269434 55018744797398014 17823361344 17823361581 (by norm_num) I0 L0 H0
      (resEqT_spec chunk415)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 54876120 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg416 : (∀ t : ℝ, 1000000 ≤ t → t < 55232802 → RtT 2 1 1 10 t) ∧ InvT 55232802
  55223430424246891 55224091780903058 ∧
    ((17827067386 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((55232802 : ℕ) : ℝ) ∧ Real.log ((55232802
      : ℕ) : ℝ) ≤ ((17827067767 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg415
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs416 55028482 55018084514269434 55018744797398014 17823361344 17823361581 55232802
      55223430424246891 55224091780903058 17827067386 17827067767 (by norm_num) I0 L0 H0
      (resEqT_spec chunk416)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 55028482 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg417 : (∀ t : ℝ, 1000000 ≤ t → t < 55428463 → RtT 2 1 1 10 t) ∧ InvT 55428463
  55418406149069958 55419068476832468 ∧
    ((17830603618 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((55428463 : ℕ) : ℝ) ∧ Real.log ((55428463
      : ℕ) : ℝ) ≤ ((17830603965 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg416
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs417 55232802 55223430424246891 55224091780903058 17827067386 17827067767 55428463
      55418406149069958 55419068476832468 17830603618 17830603965 (by norm_num) I0 L0 H0
      (resEqT_spec chunk417)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 55232802 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg418 : (∀ t : ℝ, 1000000 ≤ t → t < 55607397 → RtT 2 1 1 10 t) ∧ InvT 55607397
  55596531735546591 55597194878128851 ∧
    ((17833826640 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((55607397 : ℕ) : ℝ) ∧ Real.log ((55607397
      : ℕ) : ℝ) ≤ ((17833826937 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg417
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs418 55428463 55418406149069958 55419068476832468 17830603618 17830603965 55607397
      55596531735546591 55597194878128851 17833826640 17833826937 (by norm_num) I0 L0 H0
      (resEqT_spec chunk418)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 55428463 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg419 : (∀ t : ℝ, 1000000 ≤ t → t < 55804736 → RtT 2 1 1 10 t) ∧ InvT 55804736
  55795291098407486 55795955244491787 ∧
    ((17837369118 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((55804736 : ℕ) : ℝ) ∧ Real.log ((55804736
      : ℕ) : ℝ) ≤ ((17837369479 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg418
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs419 55607397 55596531735546591 55597194878128851 17833826640 17833826937 55804736
      55795291098407486 55795955244491787 17837369118 17837369479 (by norm_num) I0 L0 H0
      (resEqT_spec chunk419)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 55607397 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg420 : (∀ t : ℝ, 1000000 ≤ t → t < 56017282 → RtT 2 1 1 10 t) ∧ InvT 56017282
  56007542184279692 56008207468096130 ∧
    ((17841170609 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((56017282 : ℕ) : ℝ) ∧ Real.log ((56017282
      : ℕ) : ℝ) ≤ ((17841171007 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg419
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs420 55804736 55795291098407486 55795955244491787 17837369118 17837369479 56017282
      56007542184279692 56008207468096130 17841170609 17841171007 (by norm_num) I0 L0 H0
      (resEqT_spec chunk420)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 55804736 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg421 : (∀ t : ℝ, 1000000 ≤ t → t < 56265657 → RtT 2 1 1 10 t) ∧ InvT 56265657
  56257402224492165 56258069083855080 ∧
    ((17845594642 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((56265657 : ℕ) : ℝ) ∧ Real.log ((56265657
      : ℕ) : ℝ) ≤ ((17845595173 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg420
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs421 56017282 56007542184279692 56008207468096130 17841170609 17841171007 56265657
      56257402224492165 56258069083855080 17845594642 17845595173 (by norm_num) I0 L0 H0
      (resEqT_spec chunk421)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 56017282 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg422 : (∀ t : ℝ, 1000000 ≤ t → t < 56505507 → RtT 2 1 1 10 t) ∧ InvT 56505507
  56495561488580071 56496229789780559 ∧
    ((17849848418 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((56505507 : ℕ) : ℝ) ∧ Real.log ((56505507
      : ℕ) : ℝ) ≤ ((17849848901 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg421
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs422 56265657 56257402224492165 56258069083855080 17845594642 17845595173 56505507
      56495561488580071 56496229789780559 17849848418 17849848901 (by norm_num) I0 L0 H0
      (resEqT_spec chunk422)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 56265657 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg423 : (∀ t : ℝ, 1000000 ≤ t → t < 56729540 → RtT 2 1 1 10 t) ∧ InvT 56729540
  56721690061329021 56722359635174823 ∧
    ((17853805399 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((56729540 : ℕ) : ℝ) ∧ Real.log ((56729540
      : ℕ) : ℝ) ≤ ((17853805836 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg422
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs423 56505507 56495561488580071 56496229789780559 17849848418 17849848901 56729540
      56721690061329021 56722359635174823 17853805399 17853805836 (by norm_num) I0 L0 H0
      (resEqT_spec chunk423)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 56505507 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg424 : (∀ t : ℝ, 1000000 ≤ t → t < 57018830 → RtT 2 1 1 10 t) ∧ InvT 57018830
  57010890434101017 57011562074483317 ∧
    ((17858891782 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((57018830 : ℕ) : ℝ) ∧ Real.log ((57018830
      : ℕ) : ℝ) ≤ ((17858892463 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg423
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs424 56729540 56721690061329021 56722359635174823 17853805399 17853805836 57018830
      57010890434101017 57011562074483317 17858891782 17858892463 (by norm_num) I0 L0 H0
      (resEqT_spec chunk424)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 56729540 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg425 : (∀ t : ℝ, 1000000 ≤ t → t < 57304618 → RtT 2 1 1 10 t) ∧ InvT 57304618
  57297940055632582 57298613711451640 ∧
    ((17863891445 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((57304618 : ℕ) : ℝ) ∧ Real.log ((57304618
      : ℕ) : ℝ) ≤ ((17863892097 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg424
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs425 57018830 57010890434101017 57011562074483317 17858891782 17858892463 57304618
      57297940055632582 57298613711451640 17863891445 17863892097 (by norm_num) I0 L0 H0
      (resEqT_spec chunk425)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 57018830 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg426 : (∀ t : ℝ, 1000000 ≤ t → t < 57582462 → RtT 2 1 1 10 t) ∧ InvT 57582462
  57575545892085897 57576221435755844 ∧
    ((17868728294 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((57582462 : ℕ) : ℝ) ∧ Real.log ((57582462
      : ℕ) : ℝ) ≤ ((17868728904 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg425
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs426 57304618 57297940055632582 57298613711451640 17863891445 17863892097 57582462
      57575545892085897 57576221435755844 17868728294 17868728904 (by norm_num) I0 L0 H0
      (resEqT_spec chunk426)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 57304618 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg427 : (∀ t : ℝ, 1000000 ≤ t → t < 57868726 → RtT 2 1 1 10 t) ∧ InvT 57868726
  57860179708848492 57860857236411455 ∧
    ((17873687335 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((57868726 : ℕ) : ℝ) ∧ Real.log ((57868726
      : ℕ) : ℝ) ≤ ((17873687981 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg426
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs427 57582462 57575545892085897 57576221435755844 17868728294 17868728904 57868726
      57860179708848492 57860857236411455 17873687335 17873687981 (by norm_num) I0 L0 H0
      (resEqT_spec chunk427)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 57582462 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg428 : (∀ t : ℝ, 1000000 ≤ t → t < 58128906 → RtT 2 1 1 10 t) ∧ InvT 58128906
  58120184343531520 58120863509701868 ∧
    ((17878173353 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((58128906 : ℕ) : ℝ) ∧ Real.log ((58128906
      : ℕ) : ℝ) ≤ ((17878173888 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg427
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs428 57868726 57860179708848492 57860857236411455 17873687335 17873687981 58128906
      58120184343531520 58120863509701868 17878173353 17878173888 (by norm_num) I0 L0 H0
      (resEqT_spec chunk428)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 57868726 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg429 : (∀ t : ℝ, 1000000 ≤ t → t < 58384734 → RtT 2 1 1 10 t) ∧ InvT 58384734
  58376158994861594 58376839738466505 ∧
    ((17882564758 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((58384734 : ℕ) : ℝ) ∧ Real.log ((58384734
      : ℕ) : ℝ) ≤ ((17882565269 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg428
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs429 58128906 58120184343531520 58120863509701868 17878173353 17878173888 58384734
      58376158994861594 58376839738466505 17882564758 17882565269 (by norm_num) I0 L0 H0
      (resEqT_spec chunk429)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 58128906 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg430 : (∀ t : ℝ, 1000000 ≤ t → t < 58646009 → RtT 2 1 1 10 t) ∧ InvT 58646009
  58638313705267295 58638996095241388 ∧
    ((17887029818 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((58646009 : ℕ) : ℝ) ∧ Real.log ((58646009
      : ℕ) : ℝ) ≤ ((17887030347 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg429
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs430 58384734 58376158994861594 58376839738466505 17882564758 17882565269 58646009
      58638313705267295 58638996095241388 17887029818 17887030347 (by norm_num) I0 L0 H0
      (resEqT_spec chunk430)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 58384734 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg431 : (∀ t : ℝ, 1000000 ≤ t → t < 58928868 → RtT 2 1 1 10 t) ∧ InvT 58928868
  58921932003836994 58922616307392747 ∧
    ((17891841344 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((58928868 : ℕ) : ℝ) ∧ Real.log ((58928868
      : ℕ) : ℝ) ≤ ((17891841951 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg430
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs431 58646009 58638313705267295 58638996095241388 17887029818 17887030347 58928868
      58921932003836994 58922616307392747 17891841344 17891841951 (by norm_num) I0 L0 H0
      (resEqT_spec chunk431)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 58646009 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg432 : (∀ t : ℝ, 1000000 ≤ t → t < 59216327 → RtT 2 1 1 10 t) ∧ InvT 59216327
  59207649013538738 59208335267266329 ∧
    ((17896707543 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((59216327 : ℕ) : ℝ) ∧ Real.log ((59216327
      : ℕ) : ℝ) ≤ ((17896708167 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg431
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs432 58928868 58921932003836994 58922616307392747 17891841344 17891841951 59216327
      59207649013538738 59208335267266329 17896707543 17896708167 (by norm_num) I0 L0 H0
      (resEqT_spec chunk432)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 58928868 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg433 : (∀ t : ℝ, 1000000 ≤ t → t < 59459583 → RtT 2 1 1 10 t) ∧ InvT 59459583
  59450104957594012 59450792607417526 ∧
    ((17900807134 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((59459583 : ℕ) : ℝ) ∧ Real.log ((59459583
      : ℕ) : ℝ) ≤ ((17900807590 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg432
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs433 59216327 59207649013538738 59208335267266329 17896707543 17896708167 59459583
      59450104957594012 59450792607417526 17900807134 17900807590 (by norm_num) I0 L0 H0
      (resEqT_spec chunk433)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 59216327 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg434 : (∀ t : ℝ, 1000000 ≤ t → t < 59699886 → RtT 2 1 1 10 t) ∧ InvT 59699886
  59690127413103590 59690816420198550 ∧
    ((17904840446 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((59699886 : ℕ) : ℝ) ∧ Real.log ((59699886
      : ℕ) : ℝ) ≤ ((17904840888 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg433
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs434 59459583 59450104957594012 59450792607417526 17900807134 17900807590 59699886
      59690127413103590 59690816420198550 17904840446 17904840888 (by norm_num) I0 L0 H0
      (resEqT_spec chunk434)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 59459583 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg435 : (∀ t : ℝ, 1000000 ≤ t → t < 59950720 → RtT 2 1 1 10 t) ∧ InvT 59950720
  59941325110981250 59942015596693094 ∧
    ((17909033217 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((59950720 : ℕ) : ℝ) ∧ Real.log ((59950720
      : ℕ) : ℝ) ≤ ((17909033686 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg434
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs435 59699886 59690127413103590 59690816420198550 17904840446 17904840888 59950720
      59941325110981250 59942015596693094 17909033217 17909033686 (by norm_num) I0 L0 H0
      (resEqT_spec chunk435)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 59699886 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg436 : (∀ t : ℝ, 1000000 ≤ t → t < 60184559 → RtT 2 1 1 10 t) ∧ InvT 60184559
  60174686650074001 60175378409127161 ∧
    ((17912926174 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((60184559 : ℕ) : ℝ) ∧ Real.log ((60184559
      : ℕ) : ℝ) ≤ ((17912926589 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg435
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs436 59950720 59941325110981250 59942015596693094 17909033217 17909033686 60184559
      60174686650074001 60175378409127161 17912926174 17912926589 (by norm_num) I0 L0 H0
      (resEqT_spec chunk436)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 59950720 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg437 : (∀ t : ℝ, 1000000 ≤ t → t < 60428697 → RtT 2 1 1 10 t) ∧ InvT 60428697
  60420210411118107 60420903567056235 ∧
    ((17916974443 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((60428697 : ℕ) : ℝ) ∧ Real.log ((60428697
      : ℕ) : ℝ) ≤ ((17916974890 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg436
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs437 60184559 60174686650074001 60175378409127161 17912926174 17912926589 60428697
      60420210411118107 60420903567056235 17916974443 17916974890 (by norm_num) I0 L0 H0
      (resEqT_spec chunk437)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 60184559 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg438 : (∀ t : ℝ, 1000000 ≤ t → t < 60687426 → RtT 2 1 1 10 t) ∧ InvT 60687426
  60678961758312519 60679656465950489 ∧
    ((17921246841 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((60687426 : ℕ) : ℝ) ∧ Real.log ((60687426
      : ℕ) : ℝ) ≤ ((17921247331 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg437
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs438 60428697 60420210411118107 60420903567056235 17916974443 17916974890 60687426
      60678961758312519 60679656465950489 17921246841 17921247331 (by norm_num) I0 L0 H0
      (resEqT_spec chunk438)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 60428697 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg439 : (∀ t : ℝ, 1000000 ≤ t → t < 60979516 → RtT 2 1 1 10 t) ∧ InvT 60979516
  60971976589362735 60972673268949779 ∧
    ((17926048260 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((60979516 : ℕ) : ℝ) ∧ Real.log ((60979516
      : ℕ) : ℝ) ≤ ((17926048867 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg438
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs439 60687426 60678961758312519 60679656465950489 17921246841 17921247331 60979516
      60971976589362735 60972673268949779 17926048260 17926048867 (by norm_num) I0 L0 H0
      (resEqT_spec chunk439)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 60687426 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg440 : (∀ t : ℝ, 1000000 ≤ t → t < 61268961 → RtT 2 1 1 10 t) ∧ InvT 61268961
  61260085259496436 61260783850475829 ∧
    ((17930783628 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((61268961 : ℕ) : ℝ) ∧ Real.log ((61268961
      : ℕ) : ℝ) ≤ ((17930784220 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg439
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs440 60979516 60971976589362735 60972673268949779 17926048260 17926048867 61268961
      61260085259496436 61260783850475829 17930783628 17930784220 (by norm_num) I0 L0 H0
      (resEqT_spec chunk440)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 60979516 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg441 : (∀ t : ℝ, 1000000 ≤ t → t < 61504177 → RtT 2 1 1 10 t) ∧ InvT 61504177
  61494465131572861 61495164983471193 ∧
    ((17934615450 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((61504177 : ℕ) : ℝ) ∧ Real.log ((61504177
      : ℕ) : ℝ) ≤ ((17934615848 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg440
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs441 61268961 61260085259496436 61260783850475829 17930783628 17930784220 61504177
      61494465131572861 61495164983471193 17934615450 17934615848 (by norm_num) I0 L0 H0
      (resEqT_spec chunk441)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 61268961 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg442 : (∀ t : ℝ, 1000000 ≤ t → t < 61714936 → RtT 2 1 1 10 t) ∧ InvT 61714936
  61703925068928502 61704625924670905 ∧
    ((17938036365 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((61714936 : ℕ) : ℝ) ∧ Real.log ((61714936
      : ℕ) : ℝ) ≤ ((17938036696 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg441
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs442 61504177 61494465131572861 61495164983471193 17934615450 17934615848 61714936
      61703925068928502 61704625924670905 17938036365 17938036696 (by norm_num) I0 L0 H0
      (resEqT_spec chunk442)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 61504177 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg443 : (∀ t : ℝ, 1000000 ≤ t → t < 61910663 → RtT 2 1 1 10 t) ∧ InvT 61910663
  61899753508092160 61900455231126081 ∧
    ((17941202839 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((61910663 : ℕ) : ℝ) ∧ Real.log ((61910663
      : ℕ) : ℝ) ≤ ((17941203129 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg442
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs443 61714936 61703925068928502 61704625924670905 17938036365 17938036696 61910663
      61899753508092160 61900455231126081 17941202839 17941203129 (by norm_num) I0 L0 H0
      (resEqT_spec chunk443)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 61714936 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg444 : (∀ t : ℝ, 1000000 ≤ t → t < 62117048 → RtT 2 1 1 10 t) ∧ InvT 62117048
  62107208497509546 62107911187075710 ∧
    ((17944530876 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((62117048 : ℕ) : ℝ) ∧ Real.log ((62117048
      : ℕ) : ℝ) ≤ ((17944531191 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg443
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs444 61910663 61899753508092160 61900455231126081 17941202839 17941203129 62117048
      62107208497509546 62107911187075710 17944530876 17944531191 (by norm_num) I0 L0 H0
      (resEqT_spec chunk444)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 61910663 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg445 : (∀ t : ℝ, 1000000 ≤ t → t < 62342858 → RtT 2 1 1 10 t) ∧ InvT 62342858
  62333439657717854 62334143499572468 ∧
    ((17948159494 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((62342858 : ℕ) : ℝ) ∧ Real.log ((62342858
      : ℕ) : ℝ) ≤ ((17948159859 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg444
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs445 62117048 62107208497509546 62107911187075710 17944530876 17944531191 62342858
      62333439657717854 62334143499572468 17948159494 17948159859 (by norm_num) I0 L0 H0
      (resEqT_spec chunk445)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 62117048 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg446 : (∀ t : ℝ, 1000000 ≤ t → t < 62576578 → RtT 2 1 1 10 t) ∧ InvT 62576578
  62565353383982380 62566058442541470 ∧
    ((17951901423 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((62576578 : ℕ) : ℝ) ∧ Real.log ((62576578
      : ℕ) : ℝ) ≤ ((17951901804 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg445
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs446 62342858 62333439657717854 62334143499572468 17948159494 17948159859 62576578
      62565353383982380 62566058442541470 17951901423 17951901804 (by norm_num) I0 L0 H0
      (resEqT_spec chunk446)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 62342858 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg447 : (∀ t : ℝ, 1000000 ≤ t → t < 62760945 → RtT 2 1 1 10 t) ∧ InvT 62760945
  62749985514779218 62750691332061521 ∧
    ((17954843420 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((62760945 : ℕ) : ℝ) ∧ Real.log ((62760945
      : ℕ) : ℝ) ≤ ((17954843666 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg446
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs447 62576578 62565353383982380 62566058442541470 17951901423 17951901804 62760945
      62749985514779218 62750691332061521 17954843420 17954843666 (by norm_num) I0 L0 H0
      (resEqT_spec chunk447)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 62576578 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg448 : (∀ t : ℝ, 1000000 ≤ t → t < 62975767 → RtT 2 1 1 10 t) ∧ InvT 62975767
  62965373814099137 62966080659524035 ∧
    ((17958260394 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((62975767 : ℕ) : ℝ) ∧ Real.log ((62975767
      : ℕ) : ℝ) ≤ ((17958260727 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg447
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs448 62760945 62749985514779218 62750691332061521 17954843420 17954843666 62975767
      62965373814099137 62966080659524035 17958260394 17958260727 (by norm_num) I0 L0 H0
      (resEqT_spec chunk448)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 62760945 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg449 : (∀ t : ℝ, 1000000 ≤ t → t < 63176780 → RtT 2 1 1 10 t) ∧ InvT 63176780
  63165733528954108 63166441268425574 ∧
    ((17961447237 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((63176780 : ℕ) : ℝ) ∧ Real.log ((63176780
      : ℕ) : ℝ) ≤ ((17961447531 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg448
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs449 62975767 62965373814099137 62966080659524035 17958260394 17958260727 63176780
      63165733528954108 63166441268425574 17961447237 17961447531 (by norm_num) I0 L0 H0
      (resEqT_spec chunk449)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 62975767 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg450 : (∀ t : ℝ, 1000000 ≤ t → t < 63379750 → RtT 2 1 1 10 t) ∧ InvT 63379750
  63368751449241147 63369460100211509 ∧
    ((17964654818 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((63379750 : ℕ) : ℝ) ∧ Real.log ((63379750
      : ℕ) : ℝ) ≤ ((17964655117 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg449
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs450 63176780 63165733528954108 63166441268425574 17961447237 17961447531 63379750
      63368751449241147 63369460100211509 17964654818 17964655117 (by norm_num) I0 L0 H0
      (resEqT_spec chunk450)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 63176780 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg451 : (∀ t : ℝ, 1000000 ≤ t → t < 63604123 → RtT 2 1 1 10 t) ∧ InvT 63604123
  63594121660303033 63594831425280822 ∧
    ((17968188673 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((63604123 : ℕ) : ℝ) ∧ Real.log ((63604123
      : ℕ) : ℝ) ≤ ((17968189031 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg450
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs451 63379750 63368751449241147 63369460100211509 17964654818 17964655117 63604123
      63594121660303033 63594831425280822 17968188673 17968189031 (by norm_num) I0 L0 H0
      (resEqT_spec chunk451)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 63379750 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg452 : (∀ t : ℝ, 1000000 ≤ t → t < 63836683 → RtT 2 1 1 10 t) ∧ InvT 63836683
  63827587608754343 63828298567612991 ∧
    ((17971838369 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((63836683 : ℕ) : ℝ) ∧ Real.log ((63836683
      : ℕ) : ℝ) ≤ ((17971838739 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg451
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs452 63604123 63594121660303033 63594831425280822 17968188673 17968189031 63836683
      63827587608754343 63828298567612991 17971838369 17971838739 (by norm_num) I0 L0 H0
      (resEqT_spec chunk452)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 63604123 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg453 : (∀ t : ℝ, 1000000 ≤ t → t < 64124751 → RtT 2 1 1 10 t) ∧ InvT 64124751
  64116088817871873 64116801589751860 ∧
    ((17976340709 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((64124751 : ℕ) : ℝ) ∧ Real.log ((64124751
      : ℕ) : ℝ) ≤ ((17976341248 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg452
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs453 63836683 63827587608754343 63828298567612991 17971838369 17971838739 64124751
      64116088817871873 64116801589751860 17976340709 17976341248 (by norm_num) I0 L0 H0
      (resEqT_spec chunk453)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 63836683 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg454 : (∀ t : ℝ, 1000000 ≤ t → t < 64420515 → RtT 2 1 1 10 t) ∧ InvT 64420515
  64412447890280493 64413162566104776 ∧
    ((17980942415 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((64420515 : ℕ) : ℝ) ∧ Real.log ((64420515
      : ℕ) : ℝ) ≤ ((17980942976 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg453
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs454 64124751 64116088817871873 64116801589751860 17976340709 17976341248 64420515
      64412447890280493 64413162566104776 17980942415 17980942976 (by norm_num) I0 L0 H0
      (resEqT_spec chunk454)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 64124751 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg455 : (∀ t : ℝ, 1000000 ≤ t → t < 64693314 → RtT 2 1 1 10 t) ∧ InvT 64693314
  64683325905653016 64684042197430810 ∧
    ((17985168173 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((64693314 : ℕ) : ℝ) ∧ Real.log ((64693314
      : ℕ) : ℝ) ≤ ((17985168653 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg454
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs455 64420515 64412447890280493 64413162566104776 17980942415 17980942976 64693314
      64683325905653016 64684042197430810 17985168173 17985168653 (by norm_num) I0 L0 H0
      (resEqT_spec chunk455)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 64420515 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg456 : (∀ t : ℝ, 1000000 ≤ t → t < 64897074 → RtT 2 1 1 10 t) ∧ InvT 64897074
  64885784278096523 64886501465226569 ∧
    ((17988312953 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((64897074 : ℕ) : ℝ) ∧ Real.log ((64897074
      : ℕ) : ℝ) ≤ ((17988313241 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg455
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs456 64693314 64683325905653016 64684042197430810 17985168173 17985168653 64897074
      64885784278096523 64886501465226569 17988312953 17988313241 (by norm_num) I0 L0 H0
      (resEqT_spec chunk456)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 64693314 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg457 : (∀ t : ℝ, 1000000 ≤ t → t < 65101949 → RtT 2 1 1 10 t) ∧ InvT 65101949
  65091246353563551 65091964445642867 ∧
    ((17991464903 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((65101949 : ℕ) : ℝ) ∧ Real.log ((65101949
      : ℕ) : ℝ) ≤ ((17991465189 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg456
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs457 64897074 64885784278096523 64886501465226569 17988312953 17988313241 65101949
      65091246353563551 65091964445642867 17991464903 17991465189 (by norm_num) I0 L0 H0
      (resEqT_spec chunk457)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 64897074 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg458 : (∀ t : ℝ, 1000000 ≤ t → t < 65279235 → RtT 2 1 1 10 t) ∧ InvT 65279235
  65267125930249038 65267844692986697 ∧
    ((17994184437 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((65279235 : ℕ) : ℝ) ∧ Real.log ((65279235
      : ℕ) : ℝ) ≤ ((17994184662 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg457
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs458 65101949 65091246353563551 65091964445642867 17991464903 17991465189 65279235
      65267125930249038 65267844692986697 17994184437 17994184662 (by norm_num) I0 L0 H0
      (resEqT_spec chunk458)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 65101949 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg459 : (∀ t : ℝ, 1000000 ≤ t → t < 65451131 → RtT 2 1 1 10 t) ∧ InvT 65451131
  65439882431239893 65440601832199206 ∧
    ((17996814225 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((65451131 : ℕ) : ℝ) ∧ Real.log ((65451131
      : ℕ) : ℝ) ≤ ((17996814439 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg458
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs459 65279235 65267125930249038 65267844692986697 17994184437 17994184662 65451131
      65439882431239893 65440601832199206 17996814225 17996814439 (by norm_num) I0 L0 H0
      (resEqT_spec chunk459)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 65279235 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg460 : (∀ t : ℝ, 1000000 ≤ t → t < 65659487 → RtT 2 1 1 10 t) ∧ InvT 65659487
  65647619442773281 65648339769911985 ∧
    ((17999992508 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((65659487 : ℕ) : ℝ) ∧ Real.log ((65659487
      : ℕ) : ℝ) ≤ ((17999992806 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg459
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs460 65451131 65439882431239893 65440601832199206 17996814225 17996814439 65659487
      65647619442773281 65648339769911985 17999992508 17999992806 (by norm_num) I0 L0 H0
      (resEqT_spec chunk460)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 65451131 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg461 : (∀ t : ℝ, 1000000 ≤ t → t < 65826612 → RtT 2 1 1 10 t) ∧ InvT 65826612
  65814670896118098 65815391815283847 ∧
    ((18002534652 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((65826612 : ℕ) : ℝ) ∧ Real.log ((65826612
      : ℕ) : ℝ) ≤ ((18002534853 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg460
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs461 65659487 65647619442773281 65648339769911985 17999992508 17999992806 65826612
      65814670896118098 65815391815283847 18002534652 18002534853 (by norm_num) I0 L0 H0
      (resEqT_spec chunk461)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 65659487 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg462 : (∀ t : ℝ, 1000000 ≤ t → t < 66010922 → RtT 2 1 1 10 t) ∧ InvT 66010922
  66000435175552829 66001156820823305 ∧
    ((18005330655 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((66010922 : ℕ) : ℝ) ∧ Real.log ((66010922
      : ℕ) : ℝ) ≤ ((18005330891 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg461
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs462 65826612 65814670896118098 65815391815283847 18002534652 18002534853 66010922
      66000435175552829 66001156820823305 18005330655 18005330891 (by norm_num) I0 L0 H0
      (resEqT_spec chunk462)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 65826612 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg463 : (∀ t : ℝ, 1000000 ≤ t → t < 66246464 → RtT 2 1 1 10 t) ∧ InvT 66246464
  66237192194669430 66237915017646126 ∧
    ((18008892471 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((66246464 : ℕ) : ℝ) ∧ Real.log ((66246464
      : ℕ) : ℝ) ≤ ((18008892823 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg462
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs463 66010922 66000435175552829 66001156820823305 18005330655 18005330891 66246464
      66237192194669430 66237915017646126 18008892471 18008892823 (by norm_num) I0 L0 H0
      (resEqT_spec chunk463)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 66010922 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg464 : (∀ t : ℝ, 1000000 ≤ t → t < 66540835 → RtT 2 1 1 10 t) ∧ InvT 66540835
  66532303328690098 66533027982618690 ∧
    ((18013326112 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((66540835 : ℕ) : ℝ) ∧ Real.log ((66540835
      : ℕ) : ℝ) ≤ ((18013326639 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg463
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs464 66246464 66237192194669430 66237915017646126 18008892471 18008892823 66540835
      66532303328690098 66533027982618690 18013326112 18013326639 (by norm_num) I0 L0 H0
      (resEqT_spec chunk464)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 66246464 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg465 : (∀ t : ℝ, 1000000 ≤ t → t < 66855028 → RtT 2 1 1 10 t) ∧ InvT 66855028
  66846405688554982 66847132402505506 ∧
    ((18018036782 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((66855028 : ℕ) : ℝ) ∧ Real.log ((66855028
      : ℕ) : ℝ) ≤ ((18018037367 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg464
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs465 66540835 66532303328690098 66533027982618690 18013326112 18013326639 66855028
      66846405688554982 66847132402505506 18018036782 18018037367 (by norm_num) I0 L0 H0
      (resEqT_spec chunk465)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 66540835 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg466 : (∀ t : ℝ, 1000000 ≤ t → t < 67154198 → RtT 2 1 1 10 t) ∧ InvT 67154198
  67144459975104882 67145188542280623 ∧
    ((18022501732 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((67154198 : ℕ) : ℝ) ∧ Real.log ((67154198
      : ℕ) : ℝ) ≤ ((18022502261 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg465
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs466 66855028 66846405688554982 66847132402505506 18018036782 18018037367 67154198
      67144459975104882 67145188542280623 18022501732 18022502261 (by norm_num) I0 L0 H0
      (resEqT_spec chunk466)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 66855028 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg467 : (∀ t : ℝ, 1000000 ≤ t → t < 67459642 → RtT 2 1 1 10 t) ∧ InvT 67459642
  67452141858813049 67452872373967925 ∧
    ((18027039806 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((67459642 : ℕ) : ℝ) ∧ Real.log ((67459642
      : ℕ) : ℝ) ≤ ((18027040357 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg466
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs467 67154198 67144459975104882 67145188542280623 18022501732 18022502261 67459642
      67452141858813049 67452872373967925 18027039806 18027040357 (by norm_num) I0 L0 H0
      (resEqT_spec chunk467)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 67154198 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg468 : (∀ t : ℝ, 1000000 ≤ t → t < 67754260 → RtT 2 1 1 10 t) ∧ InvT 67754260
  67747423568567758 67748155873586100 ∧
    ((18031397640 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((67754260 : ℕ) : ℝ) ∧ Real.log ((67754260
      : ℕ) : ℝ) ≤ ((18031398145 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg467
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs468 67459642 67452141858813049 67452872373967925 18027039806 18027040357 67754260
      67747423568567758 67748155873586100 18031397640 18031398145 (by norm_num) I0 L0 H0
      (resEqT_spec chunk468)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 67459642 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg469 : (∀ t : ℝ, 1000000 ≤ t → t < 68042200 → RtT 2 1 1 10 t) ∧ InvT 68042200
  68035165604771569 68035899608440440 ∧
    ((18035638418 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((68042200 : ℕ) : ℝ) ∧ Real.log ((68042200
      : ℕ) : ℝ) ≤ ((18035638900 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg468
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs469 67754260 67747423568567758 67748155873586100 18031397640 18031398145 68042200
      68035165604771569 68035899608440440 18035638418 18035638900 (by norm_num) I0 L0 H0
      (resEqT_spec chunk469)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 67754260 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg470 : (∀ t : ℝ, 1000000 ≤ t → t < 68334906 → RtT 2 1 1 10 t) ∧ InvT 68334906
  68327304702359659 68328040449258333 ∧
    ((18039931014 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((68334906 : ℕ) : ℝ) ∧ Real.log ((68334906
      : ℕ) : ℝ) ≤ ((18039931511 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg469
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs470 68042200 68035165604771569 68035899608440440 18035638418 18035638900 68334906
      68327304702359659 68328040449258333 18039931014 18039931511 (by norm_num) I0 L0 H0
      (resEqT_spec chunk470)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 68042200 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg471 : (∀ t : ℝ, 1000000 ≤ t → t < 68651980 → RtT 2 1 1 10 t) ∧ InvT 68651980
  68643728601973404 68644466385269205 ∧
    ((18044560250 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((68651980 : ℕ) : ℝ) ∧ Real.log ((68651980
      : ℕ) : ℝ) ≤ ((18044560813 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg470
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs471 68334906 68327304702359659 68328040449258333 18039931014 18039931511 68651980
      68643728601973404 68644466385269205 18044560250 18044560813 (by norm_num) I0 L0 H0
      (resEqT_spec chunk471)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 68334906 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg472 : (∀ t : ℝ, 1000000 ≤ t → t < 68969369 → RtT 2 1 1 10 t) ∧ InvT 68969369
  68960053038721848 68960792851012995 ∧
    ((18049172752 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((68969369 : ℕ) : ℝ) ∧ Real.log ((68969369
      : ℕ) : ℝ) ≤ ((18049173319 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg471
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs472 68651980 68643728601973404 68644466385269205 18044560250 18044560813 68969369
      68960053038721848 68960792851012995 18049172752 18049173319 (by norm_num) I0 L0 H0
      (resEqT_spec chunk472)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 68651980 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg473 : (∀ t : ℝ, 1000000 ≤ t → t < 69271926 → RtT 2 1 1 10 t) ∧ InvT 69271926
  69261383307015288 69262124958747626 ∧
    ((18053550014 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((69271926 : ℕ) : ℝ) ∧ Real.log ((69271926
      : ℕ) : ℝ) ≤ ((18053550534 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg472
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs473 68969369 68960053038721848 68960792851012995 18049172752 18049173319 69271926
      69261383307015288 69262124958747626 18053550014 18053550534 (by norm_num) I0 L0 H0
      (resEqT_spec chunk473)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 68969369 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg474 : (∀ t : ℝ, 1000000 ≤ t → t < 69570406 → RtT 2 1 1 10 t) ∧ InvT 69570406
  69562930658514544 69563674127050900 ∧
    ((18057849582 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((69570406 : ℕ) : ℝ) ∧ Real.log ((69570406
      : ℕ) : ℝ) ≤ ((18057850088 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg473
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs474 69271926 69261383307015288 69262124958747626 18053550014 18053550534 69570406
      69562930658514544 69563674127050900 18057849582 18057850088 (by norm_num) I0 L0 H0
      (resEqT_spec chunk474)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 69271926 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg475 : (∀ t : ℝ, 1000000 ≤ t → t < 69866316 → RtT 2 1 1 10 t) ∧ InvT 69866316
  69858914665443137 69859659880744496 ∧
    ((18062093961 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((69866316 : ℕ) : ℝ) ∧ Real.log ((69866316
      : ℕ) : ℝ) ≤ ((18062094449 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg474
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs475 69570406 69562930658514544 69563674127050900 18057849582 18057850088 69866316
      69858914665443137 69859659880744496 18062093961 18062094449 (by norm_num) I0 L0 H0
      (resEqT_spec chunk475)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 69570406 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg476 : (∀ t : ℝ, 1000000 ≤ t → t < 70184856 → RtT 2 1 1 10 t) ∧ InvT 70184856
  70176322795801162 70177070016000972 ∧
    ((18066642845 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((70184856 : ℕ) : ℝ) ∧ Real.log ((70184856
      : ℕ) : ℝ) ≤ ((18066643393 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg475
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs476 69866316 69858914665443137 69859659880744496 18062093961 18062094449 70184856
      70176322795801162 70177070016000972 18066642845 18066643393 (by norm_num) I0 L0 H0
      (resEqT_spec chunk476)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 69866316 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg477 : (∀ t : ℝ, 1000000 ≤ t → t < 70501596 → RtT 2 1 1 10 t) ∧ InvT 70501596
  70495093393704153 70495842609070018 ∧
    ((18071145634 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((70501596 : ℕ) : ℝ) ∧ Real.log ((70501596
      : ℕ) : ℝ) ≤ ((18071146177 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg476
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs477 70184856 70176322795801162 70177070016000972 18066642845 18066643393 70501596
      70495093393704153 70495842609070018 18071145634 18071146177 (by norm_num) I0 L0 H0
      (resEqT_spec chunk477)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 70184856 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg478 : (∀ t : ℝ, 1000000 ≤ t → t < 70805393 → RtT 2 1 1 10 t) ∧ InvT 70805393
  70796573142843870 70797324163810784 ∧
    ((18075445481 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((70805393 : ℕ) : ℝ) ∧ Real.log ((70805393
      : ℕ) : ℝ) ≤ ((18075445976 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg477
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs478 70501596 70495093393704153 70495842609070018 18071145634 18071146177 70805393
      70796573142843870 70797324163810784 18075445481 18075445976 (by norm_num) I0 L0 H0
      (resEqT_spec chunk478)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 70501596 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

theorem stg479 : (∀ t : ℝ, 1000000 ≤ t → t < 71122836 → RtT 2 1 1 10 t) ∧ InvT 71122836
  71113727032874834 71114480021346405 ∧
    ((18079918759 : ℕ) : ℝ) / (SmallTab.S : ℝ) ≤ Real.log ((71122836 : ℕ) : ℝ) ∧ Real.log ((71122836
      : ℕ) : ℝ) ≤ ((18079919293 : ℕ) : ℝ) / (SmallTab.S : ℝ) := by
  obtain ⟨Rp, I0, L0, H0⟩ := stg478
  obtain ⟨R, I, L, H⟩ := outerT2_spec (aN := 2) (aD := 1) (bN := 1) (bD := 10) (by norm_num) (by
    norm_num)
    gs479 70805393 70796573142843870 70797324163810784 18075445481 18075445976 71122836
      71113727032874834 71114480021346405 18079918759 18079919293 (by norm_num) I0 L0 H0
      (resEqT_spec chunk479)
  refine ⟨fun t h1 h2 => ?_, I, L, H⟩
  rcases lt_or_ge t 70805393 with h | h
  · exact Rp t h1 h
  · exact R t (by exact_mod_cast h) h2

end TernaryGoldbach.Prelim.SieveTab
