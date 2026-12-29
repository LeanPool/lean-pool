/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelProof
public import LeanPool.SunFourSquareCubic.A273568Probe7
public import LeanPool.SunFourSquareCubic.A273568Panelg7x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg7x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg7x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg7x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg7x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg7x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg7x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg7x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg7x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg7x1x4
public import LeanPool.SunFourSquareCubic.A273568Probe47
public import LeanPool.SunFourSquareCubic.A273568Panelg47x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg47x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg47x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg47x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg47x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg47x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg47x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg47x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg47x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg47x1x4
public import LeanPool.SunFourSquareCubic.A273568Probe53
public import LeanPool.SunFourSquareCubic.A273568Panelg53x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg53x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg53x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg53x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg53x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg53x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg53x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg53x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg53x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg53x1x4
public import LeanPool.SunFourSquareCubic.A273568Probe61
public import LeanPool.SunFourSquareCubic.A273568Panelg61x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg61x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg61x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg61x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg61x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg61x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg61x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg61x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg61x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg61x1x4

/-! # Group A -/

@[expose] public section

namespace Sun273568.Panels



theorem done7 : Complete 7 := by
  refine conclude (D:=ds7) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by decide) proof7) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x0x0f0,okg7x0x0f0⟩
    · exact ⟨g7x0x0f1,okg7x0x0f1⟩
    · exact ⟨g7x0x0f2,okg7x0x0f2⟩
    · exact ⟨g7x0x0f3,okg7x0x0f3⟩
    · exact ⟨g7x0x0f4,okg7x0x0f4⟩
    · exact ⟨g7x0x0f5,okg7x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x0x1f0,okg7x0x1f0⟩
    · exact ⟨g7x0x1f1,okg7x0x1f1⟩
    · exact ⟨g7x0x1f2,okg7x0x1f2⟩
    · exact ⟨g7x0x1f3,okg7x0x1f3⟩
    · exact ⟨g7x0x1f4,okg7x0x1f4⟩
    · exact ⟨g7x0x1f5,okg7x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x0x2f0,okg7x0x2f0⟩
    · exact ⟨g7x0x2f1,okg7x0x2f1⟩
    · exact ⟨g7x0x2f2,okg7x0x2f2⟩
    · exact ⟨g7x0x2f3,okg7x0x2f3⟩
    · exact ⟨g7x0x2f4,okg7x0x2f4⟩
    · exact ⟨g7x0x2f5,okg7x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x0x3f0,okg7x0x3f0⟩
    · exact ⟨g7x0x3f1,okg7x0x3f1⟩
    · exact ⟨g7x0x3f2,okg7x0x3f2⟩
    · exact ⟨g7x0x3f3,okg7x0x3f3⟩
    · exact ⟨g7x0x3f4,okg7x0x3f4⟩
    · exact ⟨g7x0x3f5,okg7x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x0x4f0,okg7x0x4f0⟩
    · exact ⟨g7x0x4f1,okg7x0x4f1⟩
    · exact ⟨g7x0x4f2,okg7x0x4f2⟩
    · exact ⟨g7x0x4f3,okg7x0x4f3⟩
    · exact ⟨g7x0x4f4,okg7x0x4f4⟩
    · exact ⟨g7x0x4f5,okg7x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x1x0f0,okg7x1x0f0⟩
    · exact ⟨g7x1x0f1,okg7x1x0f1⟩
    · exact ⟨g7x1x0f2,okg7x1x0f2⟩
    · exact ⟨g7x1x0f3,okg7x1x0f3⟩
    · exact ⟨g7x1x0f4,okg7x1x0f4⟩
    · exact ⟨g7x1x0f5,okg7x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x1x1f0,okg7x1x1f0⟩
    · exact ⟨g7x1x1f1,okg7x1x1f1⟩
    · exact ⟨g7x1x1f2,okg7x1x1f2⟩
    · exact ⟨g7x1x1f3,okg7x1x1f3⟩
    · exact ⟨g7x1x1f4,okg7x1x1f4⟩
    · exact ⟨g7x1x1f5,okg7x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x1x2f0,okg7x1x2f0⟩
    · exact ⟨g7x1x2f1,okg7x1x2f1⟩
    · exact ⟨g7x1x2f2,okg7x1x2f2⟩
    · exact ⟨g7x1x2f3,okg7x1x2f3⟩
    · exact ⟨g7x1x2f4,okg7x1x2f4⟩
    · exact ⟨g7x1x2f5,okg7x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x1x3f0,okg7x1x3f0⟩
    · exact ⟨g7x1x3f1,okg7x1x3f1⟩
    · exact ⟨g7x1x3f2,okg7x1x3f2⟩
    · exact ⟨g7x1x3f3,okg7x1x3f3⟩
    · exact ⟨g7x1x3f4,okg7x1x3f4⟩
    · exact ⟨g7x1x3f5,okg7x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g7x1x4f0,okg7x1x4f0⟩
    · exact ⟨g7x1x4f1,okg7x1x4f1⟩
    · exact ⟨g7x1x4f2,okg7x1x4f2⟩
    · exact ⟨g7x1x4f3,okg7x1x4f3⟩
    · exact ⟨g7x1x4f4,okg7x1x4f4⟩
    · exact ⟨g7x1x4f5,okg7x1x4f5⟩

theorem done47 : Complete 47 := by
  refine conclude (D:=ds47) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by decide) proof47) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x0x0f0,okg47x0x0f0⟩
    · exact ⟨g47x0x0f1,okg47x0x0f1⟩
    · exact ⟨g47x0x0f2,okg47x0x0f2⟩
    · exact ⟨g47x0x0f3,okg47x0x0f3⟩
    · exact ⟨g47x0x0f4,okg47x0x0f4⟩
    · exact ⟨g47x0x0f5,okg47x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x0x1f0,okg47x0x1f0⟩
    · exact ⟨g47x0x1f1,okg47x0x1f1⟩
    · exact ⟨g47x0x1f2,okg47x0x1f2⟩
    · exact ⟨g47x0x1f3,okg47x0x1f3⟩
    · exact ⟨g47x0x1f4,okg47x0x1f4⟩
    · exact ⟨g47x0x1f5,okg47x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x0x2f0,okg47x0x2f0⟩
    · exact ⟨g47x0x2f1,okg47x0x2f1⟩
    · exact ⟨g47x0x2f2,okg47x0x2f2⟩
    · exact ⟨g47x0x2f3,okg47x0x2f3⟩
    · exact ⟨g47x0x2f4,okg47x0x2f4⟩
    · exact ⟨g47x0x2f5,okg47x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x0x3f0,okg47x0x3f0⟩
    · exact ⟨g47x0x3f1,okg47x0x3f1⟩
    · exact ⟨g47x0x3f2,okg47x0x3f2⟩
    · exact ⟨g47x0x3f3,okg47x0x3f3⟩
    · exact ⟨g47x0x3f4,okg47x0x3f4⟩
    · exact ⟨g47x0x3f5,okg47x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x0x4f0,okg47x0x4f0⟩
    · exact ⟨g47x0x4f1,okg47x0x4f1⟩
    · exact ⟨g47x0x4f2,okg47x0x4f2⟩
    · exact ⟨g47x0x4f3,okg47x0x4f3⟩
    · exact ⟨g47x0x4f4,okg47x0x4f4⟩
    · exact ⟨g47x0x4f5,okg47x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x1x0f0,okg47x1x0f0⟩
    · exact ⟨g47x1x0f1,okg47x1x0f1⟩
    · exact ⟨g47x1x0f2,okg47x1x0f2⟩
    · exact ⟨g47x1x0f3,okg47x1x0f3⟩
    · exact ⟨g47x1x0f4,okg47x1x0f4⟩
    · exact ⟨g47x1x0f5,okg47x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x1x1f0,okg47x1x1f0⟩
    · exact ⟨g47x1x1f1,okg47x1x1f1⟩
    · exact ⟨g47x1x1f2,okg47x1x1f2⟩
    · exact ⟨g47x1x1f3,okg47x1x1f3⟩
    · exact ⟨g47x1x1f4,okg47x1x1f4⟩
    · exact ⟨g47x1x1f5,okg47x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x1x2f0,okg47x1x2f0⟩
    · exact ⟨g47x1x2f1,okg47x1x2f1⟩
    · exact ⟨g47x1x2f2,okg47x1x2f2⟩
    · exact ⟨g47x1x2f3,okg47x1x2f3⟩
    · exact ⟨g47x1x2f4,okg47x1x2f4⟩
    · exact ⟨g47x1x2f5,okg47x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x1x3f0,okg47x1x3f0⟩
    · exact ⟨g47x1x3f1,okg47x1x3f1⟩
    · exact ⟨g47x1x3f2,okg47x1x3f2⟩
    · exact ⟨g47x1x3f3,okg47x1x3f3⟩
    · exact ⟨g47x1x3f4,okg47x1x3f4⟩
    · exact ⟨g47x1x3f5,okg47x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g47x1x4f0,okg47x1x4f0⟩
    · exact ⟨g47x1x4f1,okg47x1x4f1⟩
    · exact ⟨g47x1x4f2,okg47x1x4f2⟩
    · exact ⟨g47x1x4f3,okg47x1x4f3⟩
    · exact ⟨g47x1x4f4,okg47x1x4f4⟩
    · exact ⟨g47x1x4f5,okg47x1x4f5⟩

theorem done53 : Complete 53 := by
  refine conclude (D:=ds53) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by decide) proof53) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x0x0f0,okg53x0x0f0⟩
    · exact ⟨g53x0x0f1,okg53x0x0f1⟩
    · exact ⟨g53x0x0f2,okg53x0x0f2⟩
    · exact ⟨g53x0x0f3,okg53x0x0f3⟩
    · exact ⟨g53x0x0f4,okg53x0x0f4⟩
    · exact ⟨g53x0x0f5,okg53x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x0x1f0,okg53x0x1f0⟩
    · exact ⟨g53x0x1f1,okg53x0x1f1⟩
    · exact ⟨g53x0x1f2,okg53x0x1f2⟩
    · exact ⟨g53x0x1f3,okg53x0x1f3⟩
    · exact ⟨g53x0x1f4,okg53x0x1f4⟩
    · exact ⟨g53x0x1f5,okg53x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x0x2f0,okg53x0x2f0⟩
    · exact ⟨g53x0x2f1,okg53x0x2f1⟩
    · exact ⟨g53x0x2f2,okg53x0x2f2⟩
    · exact ⟨g53x0x2f3,okg53x0x2f3⟩
    · exact ⟨g53x0x2f4,okg53x0x2f4⟩
    · exact ⟨g53x0x2f5,okg53x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x0x3f0,okg53x0x3f0⟩
    · exact ⟨g53x0x3f1,okg53x0x3f1⟩
    · exact ⟨g53x0x3f2,okg53x0x3f2⟩
    · exact ⟨g53x0x3f3,okg53x0x3f3⟩
    · exact ⟨g53x0x3f4,okg53x0x3f4⟩
    · exact ⟨g53x0x3f5,okg53x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x0x4f0,okg53x0x4f0⟩
    · exact ⟨g53x0x4f1,okg53x0x4f1⟩
    · exact ⟨g53x0x4f2,okg53x0x4f2⟩
    · exact ⟨g53x0x4f3,okg53x0x4f3⟩
    · exact ⟨g53x0x4f4,okg53x0x4f4⟩
    · exact ⟨g53x0x4f5,okg53x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x1x0f0,okg53x1x0f0⟩
    · exact ⟨g53x1x0f1,okg53x1x0f1⟩
    · exact ⟨g53x1x0f2,okg53x1x0f2⟩
    · exact ⟨g53x1x0f3,okg53x1x0f3⟩
    · exact ⟨g53x1x0f4,okg53x1x0f4⟩
    · exact ⟨g53x1x0f5,okg53x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x1x1f0,okg53x1x1f0⟩
    · exact ⟨g53x1x1f1,okg53x1x1f1⟩
    · exact ⟨g53x1x1f2,okg53x1x1f2⟩
    · exact ⟨g53x1x1f3,okg53x1x1f3⟩
    · exact ⟨g53x1x1f4,okg53x1x1f4⟩
    · exact ⟨g53x1x1f5,okg53x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x1x2f0,okg53x1x2f0⟩
    · exact ⟨g53x1x2f1,okg53x1x2f1⟩
    · exact ⟨g53x1x2f2,okg53x1x2f2⟩
    · exact ⟨g53x1x2f3,okg53x1x2f3⟩
    · exact ⟨g53x1x2f4,okg53x1x2f4⟩
    · exact ⟨g53x1x2f5,okg53x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x1x3f0,okg53x1x3f0⟩
    · exact ⟨g53x1x3f1,okg53x1x3f1⟩
    · exact ⟨g53x1x3f2,okg53x1x3f2⟩
    · exact ⟨g53x1x3f3,okg53x1x3f3⟩
    · exact ⟨g53x1x3f4,okg53x1x3f4⟩
    · exact ⟨g53x1x3f5,okg53x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g53x1x4f0,okg53x1x4f0⟩
    · exact ⟨g53x1x4f1,okg53x1x4f1⟩
    · exact ⟨g53x1x4f2,okg53x1x4f2⟩
    · exact ⟨g53x1x4f3,okg53x1x4f3⟩
    · exact ⟨g53x1x4f4,okg53x1x4f4⟩
    · exact ⟨g53x1x4f5,okg53x1x4f5⟩

theorem done61 : Complete 61 := by
  refine conclude (D:=ds61) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by decide) proof61) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x0x0f0,okg61x0x0f0⟩
    · exact ⟨g61x0x0f1,okg61x0x0f1⟩
    · exact ⟨g61x0x0f2,okg61x0x0f2⟩
    · exact ⟨g61x0x0f3,okg61x0x0f3⟩
    · exact ⟨g61x0x0f4,okg61x0x0f4⟩
    · exact ⟨g61x0x0f5,okg61x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x0x1f0,okg61x0x1f0⟩
    · exact ⟨g61x0x1f1,okg61x0x1f1⟩
    · exact ⟨g61x0x1f2,okg61x0x1f2⟩
    · exact ⟨g61x0x1f3,okg61x0x1f3⟩
    · exact ⟨g61x0x1f4,okg61x0x1f4⟩
    · exact ⟨g61x0x1f5,okg61x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x0x2f0,okg61x0x2f0⟩
    · exact ⟨g61x0x2f1,okg61x0x2f1⟩
    · exact ⟨g61x0x2f2,okg61x0x2f2⟩
    · exact ⟨g61x0x2f3,okg61x0x2f3⟩
    · exact ⟨g61x0x2f4,okg61x0x2f4⟩
    · exact ⟨g61x0x2f5,okg61x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x0x3f0,okg61x0x3f0⟩
    · exact ⟨g61x0x3f1,okg61x0x3f1⟩
    · exact ⟨g61x0x3f2,okg61x0x3f2⟩
    · exact ⟨g61x0x3f3,okg61x0x3f3⟩
    · exact ⟨g61x0x3f4,okg61x0x3f4⟩
    · exact ⟨g61x0x3f5,okg61x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x0x4f0,okg61x0x4f0⟩
    · exact ⟨g61x0x4f1,okg61x0x4f1⟩
    · exact ⟨g61x0x4f2,okg61x0x4f2⟩
    · exact ⟨g61x0x4f3,okg61x0x4f3⟩
    · exact ⟨g61x0x4f4,okg61x0x4f4⟩
    · exact ⟨g61x0x4f5,okg61x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x1x0f0,okg61x1x0f0⟩
    · exact ⟨g61x1x0f1,okg61x1x0f1⟩
    · exact ⟨g61x1x0f2,okg61x1x0f2⟩
    · exact ⟨g61x1x0f3,okg61x1x0f3⟩
    · exact ⟨g61x1x0f4,okg61x1x0f4⟩
    · exact ⟨g61x1x0f5,okg61x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x1x1f0,okg61x1x1f0⟩
    · exact ⟨g61x1x1f1,okg61x1x1f1⟩
    · exact ⟨g61x1x1f2,okg61x1x1f2⟩
    · exact ⟨g61x1x1f3,okg61x1x1f3⟩
    · exact ⟨g61x1x1f4,okg61x1x1f4⟩
    · exact ⟨g61x1x1f5,okg61x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x1x2f0,okg61x1x2f0⟩
    · exact ⟨g61x1x2f1,okg61x1x2f1⟩
    · exact ⟨g61x1x2f2,okg61x1x2f2⟩
    · exact ⟨g61x1x2f3,okg61x1x2f3⟩
    · exact ⟨g61x1x2f4,okg61x1x2f4⟩
    · exact ⟨g61x1x2f5,okg61x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x1x3f0,okg61x1x3f0⟩
    · exact ⟨g61x1x3f1,okg61x1x3f1⟩
    · exact ⟨g61x1x3f2,okg61x1x3f2⟩
    · exact ⟨g61x1x3f3,okg61x1x3f3⟩
    · exact ⟨g61x1x3f4,okg61x1x3f4⟩
    · exact ⟨g61x1x3f5,okg61x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g61x1x4f0,okg61x1x4f0⟩
    · exact ⟨g61x1x4f1,okg61x1x4f1⟩
    · exact ⟨g61x1x4f2,okg61x1x4f2⟩
    · exact ⟨g61x1x4f3,okg61x1x4f3⟩
    · exact ⟨g61x1x4f4,okg61x1x4f4⟩
    · exact ⟨g61x1x4f5,okg61x1x4f5⟩

end Sun273568.Panels
