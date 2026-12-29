/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import Mathlib.Tactic.NormNum.Prime
public import LeanPool.SunFourSquareCubic.A273568PanelProof
public import LeanPool.SunFourSquareCubic.A273568Probe149
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg149x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg149x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg149x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg149x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg149x1x4
public import LeanPool.SunFourSquareCubic.A273568Probe181
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x4
public import LeanPool.SunFourSquareCubic.A273568Probe241
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x4
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x1
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x2
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x3
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x4

/-! # Group C -/

@[expose] public section

namespace Sun273568.Panels



theorem done149 : Complete 149 := by
  refine conclude (D:=ds149) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by decide) proof149) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x0x0f0,okg149x0x0f0⟩
    · exact ⟨g149x0x0f1,okg149x0x0f1⟩
    · exact ⟨g149x0x0f2,okg149x0x0f2⟩
    · exact ⟨g149x0x0f3,okg149x0x0f3⟩
    · exact ⟨g149x0x0f4,okg149x0x0f4⟩
    · exact ⟨g149x0x0f5,okg149x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x0x1f0,okg149x0x1f0⟩
    · exact ⟨g149x0x1f1,okg149x0x1f1⟩
    · exact ⟨g149x0x1f2,okg149x0x1f2⟩
    · exact ⟨g149x0x1f3,okg149x0x1f3⟩
    · exact ⟨g149x0x1f4,okg149x0x1f4⟩
    · exact ⟨g149x0x1f5,okg149x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x0x2f0,okg149x0x2f0⟩
    · exact ⟨g149x0x2f1,okg149x0x2f1⟩
    · exact ⟨g149x0x2f2,okg149x0x2f2⟩
    · exact ⟨g149x0x2f3,okg149x0x2f3⟩
    · exact ⟨g149x0x2f4,okg149x0x2f4⟩
    · exact ⟨g149x0x2f5,okg149x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x0x3f0,okg149x0x3f0⟩
    · exact ⟨g149x0x3f1,okg149x0x3f1⟩
    · exact ⟨g149x0x3f2,okg149x0x3f2⟩
    · exact ⟨g149x0x3f3,okg149x0x3f3⟩
    · exact ⟨g149x0x3f4,okg149x0x3f4⟩
    · exact ⟨g149x0x3f5,okg149x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x0x4f0,okg149x0x4f0⟩
    · exact ⟨g149x0x4f1,okg149x0x4f1⟩
    · exact ⟨g149x0x4f2,okg149x0x4f2⟩
    · exact ⟨g149x0x4f3,okg149x0x4f3⟩
    · exact ⟨g149x0x4f4,okg149x0x4f4⟩
    · exact ⟨g149x0x4f5,okg149x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x1x0f0,okg149x1x0f0⟩
    · exact ⟨g149x1x0f1,okg149x1x0f1⟩
    · exact ⟨g149x1x0f2,okg149x1x0f2⟩
    · exact ⟨g149x1x0f3,okg149x1x0f3⟩
    · exact ⟨g149x1x0f4,okg149x1x0f4⟩
    · exact ⟨g149x1x0f5,okg149x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x1x1f0,okg149x1x1f0⟩
    · exact ⟨g149x1x1f1,okg149x1x1f1⟩
    · exact ⟨g149x1x1f2,okg149x1x1f2⟩
    · exact ⟨g149x1x1f3,okg149x1x1f3⟩
    · exact ⟨g149x1x1f4,okg149x1x1f4⟩
    · exact ⟨g149x1x1f5,okg149x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x1x2f0,okg149x1x2f0⟩
    · exact ⟨g149x1x2f1,okg149x1x2f1⟩
    · exact ⟨g149x1x2f2,okg149x1x2f2⟩
    · exact ⟨g149x1x2f3,okg149x1x2f3⟩
    · exact ⟨g149x1x2f4,okg149x1x2f4⟩
    · exact ⟨g149x1x2f5,okg149x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x1x3f0,okg149x1x3f0⟩
    · exact ⟨g149x1x3f1,okg149x1x3f1⟩
    · exact ⟨g149x1x3f2,okg149x1x3f2⟩
    · exact ⟨g149x1x3f3,okg149x1x3f3⟩
    · exact ⟨g149x1x3f4,okg149x1x3f4⟩
    · exact ⟨g149x1x3f5,okg149x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g149x1x4f0,okg149x1x4f0⟩
    · exact ⟨g149x1x4f1,okg149x1x4f1⟩
    · exact ⟨g149x1x4f2,okg149x1x4f2⟩
    · exact ⟨g149x1x4f3,okg149x1x4f3⟩
    · exact ⟨g149x1x4f4,okg149x1x4f4⟩
    · exact ⟨g149x1x4f5,okg149x1x4f5⟩

theorem done181 : Complete 181 := by
  refine conclude (D:=ds181) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by norm_num) proof181) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x0x0f0,okg181x0x0f0⟩
    · exact ⟨g181x0x0f1,okg181x0x0f1⟩
    · exact ⟨g181x0x0f2,okg181x0x0f2⟩
    · exact ⟨g181x0x0f3,okg181x0x0f3⟩
    · exact ⟨g181x0x0f4,okg181x0x0f4⟩
    · exact ⟨g181x0x0f5,okg181x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x0x1f0,okg181x0x1f0⟩
    · exact ⟨g181x0x1f1,okg181x0x1f1⟩
    · exact ⟨g181x0x1f2,okg181x0x1f2⟩
    · exact ⟨g181x0x1f3,okg181x0x1f3⟩
    · exact ⟨g181x0x1f4,okg181x0x1f4⟩
    · exact ⟨g181x0x1f5,okg181x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x0x2f0,okg181x0x2f0⟩
    · exact ⟨g181x0x2f1,okg181x0x2f1⟩
    · exact ⟨g181x0x2f2,okg181x0x2f2⟩
    · exact ⟨g181x0x2f3,okg181x0x2f3⟩
    · exact ⟨g181x0x2f4,okg181x0x2f4⟩
    · exact ⟨g181x0x2f5,okg181x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x0x3f0,okg181x0x3f0⟩
    · exact ⟨g181x0x3f1,okg181x0x3f1⟩
    · exact ⟨g181x0x3f2,okg181x0x3f2⟩
    · exact ⟨g181x0x3f3,okg181x0x3f3⟩
    · exact ⟨g181x0x3f4,okg181x0x3f4⟩
    · exact ⟨g181x0x3f5,okg181x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x0x4f0,okg181x0x4f0⟩
    · exact ⟨g181x0x4f1,okg181x0x4f1⟩
    · exact ⟨g181x0x4f2,okg181x0x4f2⟩
    · exact ⟨g181x0x4f3,okg181x0x4f3⟩
    · exact ⟨g181x0x4f4,okg181x0x4f4⟩
    · exact ⟨g181x0x4f5,okg181x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x1x0f0,okg181x1x0f0⟩
    · exact ⟨g181x1x0f1,okg181x1x0f1⟩
    · exact ⟨g181x1x0f2,okg181x1x0f2⟩
    · exact ⟨g181x1x0f3,okg181x1x0f3⟩
    · exact ⟨g181x1x0f4,okg181x1x0f4⟩
    · exact ⟨g181x1x0f5,okg181x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x1x1f0,okg181x1x1f0⟩
    · exact ⟨g181x1x1f1,okg181x1x1f1⟩
    · exact ⟨g181x1x1f2,okg181x1x1f2⟩
    · exact ⟨g181x1x1f3,okg181x1x1f3⟩
    · exact ⟨g181x1x1f4,okg181x1x1f4⟩
    · exact ⟨g181x1x1f5,okg181x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x1x2f0,okg181x1x2f0⟩
    · exact ⟨g181x1x2f1,okg181x1x2f1⟩
    · exact ⟨g181x1x2f2,okg181x1x2f2⟩
    · exact ⟨g181x1x2f3,okg181x1x2f3⟩
    · exact ⟨g181x1x2f4,okg181x1x2f4⟩
    · exact ⟨g181x1x2f5,okg181x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x1x3f0,okg181x1x3f0⟩
    · exact ⟨g181x1x3f1,okg181x1x3f1⟩
    · exact ⟨g181x1x3f2,okg181x1x3f2⟩
    · exact ⟨g181x1x3f3,okg181x1x3f3⟩
    · exact ⟨g181x1x3f4,okg181x1x3f4⟩
    · exact ⟨g181x1x3f5,okg181x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g181x1x4f0,okg181x1x4f0⟩
    · exact ⟨g181x1x4f1,okg181x1x4f1⟩
    · exact ⟨g181x1x4f2,okg181x1x4f2⟩
    · exact ⟨g181x1x4f3,okg181x1x4f3⟩
    · exact ⟨g181x1x4f4,okg181x1x4f4⟩
    · exact ⟨g181x1x4f5,okg181x1x4f5⟩

theorem done241 : Complete 241 := by
  refine conclude (D:=ds241) (by rfl) (by decide) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (gives (by norm_num) proof241) ?_
  intro s x hx b r hr
  simp only [Geo.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  cases s <;> rcases hx with rfl|rfl|rfl|rfl|rfl
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x0x0f0,okg241x0x0f0⟩
    · exact ⟨g241x0x0f1,okg241x0x0f1⟩
    · exact ⟨g241x0x0f2,okg241x0x0f2⟩
    · exact ⟨g241x0x0f3,okg241x0x0f3⟩
    · exact ⟨g241x0x0f4,okg241x0x0f4⟩
    · exact ⟨g241x0x0f5,okg241x0x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x0x1f0,okg241x0x1f0⟩
    · exact ⟨g241x0x1f1,okg241x0x1f1⟩
    · exact ⟨g241x0x1f2,okg241x0x1f2⟩
    · exact ⟨g241x0x1f3,okg241x0x1f3⟩
    · exact ⟨g241x0x1f4,okg241x0x1f4⟩
    · exact ⟨g241x0x1f5,okg241x0x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x0x2f0,okg241x0x2f0⟩
    · exact ⟨g241x0x2f1,okg241x0x2f1⟩
    · exact ⟨g241x0x2f2,okg241x0x2f2⟩
    · exact ⟨g241x0x2f3,okg241x0x2f3⟩
    · exact ⟨g241x0x2f4,okg241x0x2f4⟩
    · exact ⟨g241x0x2f5,okg241x0x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x0x3f0,okg241x0x3f0⟩
    · exact ⟨g241x0x3f1,okg241x0x3f1⟩
    · exact ⟨g241x0x3f2,okg241x0x3f2⟩
    · exact ⟨g241x0x3f3,okg241x0x3f3⟩
    · exact ⟨g241x0x3f4,okg241x0x3f4⟩
    · exact ⟨g241x0x3f5,okg241x0x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x0x4f0,okg241x0x4f0⟩
    · exact ⟨g241x0x4f1,okg241x0x4f1⟩
    · exact ⟨g241x0x4f2,okg241x0x4f2⟩
    · exact ⟨g241x0x4f3,okg241x0x4f3⟩
    · exact ⟨g241x0x4f4,okg241x0x4f4⟩
    · exact ⟨g241x0x4f5,okg241x0x4f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x1x0f0,okg241x1x0f0⟩
    · exact ⟨g241x1x0f1,okg241x1x0f1⟩
    · exact ⟨g241x1x0f2,okg241x1x0f2⟩
    · exact ⟨g241x1x0f3,okg241x1x0f3⟩
    · exact ⟨g241x1x0f4,okg241x1x0f4⟩
    · exact ⟨g241x1x0f5,okg241x1x0f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x1x1f0,okg241x1x1f0⟩
    · exact ⟨g241x1x1f1,okg241x1x1f1⟩
    · exact ⟨g241x1x1f2,okg241x1x1f2⟩
    · exact ⟨g241x1x1f3,okg241x1x1f3⟩
    · exact ⟨g241x1x1f4,okg241x1x1f4⟩
    · exact ⟨g241x1x1f5,okg241x1x1f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x1x2f0,okg241x1x2f0⟩
    · exact ⟨g241x1x2f1,okg241x1x2f1⟩
    · exact ⟨g241x1x2f2,okg241x1x2f2⟩
    · exact ⟨g241x1x2f3,okg241x1x2f3⟩
    · exact ⟨g241x1x2f4,okg241x1x2f4⟩
    · exact ⟨g241x1x2f5,okg241x1x2f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x1x3f0,okg241x1x3f0⟩
    · exact ⟨g241x1x3f1,okg241x1x3f1⟩
    · exact ⟨g241x1x3f2,okg241x1x3f2⟩
    · exact ⟨g241x1x3f3,okg241x1x3f3⟩
    · exact ⟨g241x1x3f4,okg241x1x3f4⟩
    · exact ⟨g241x1x3f5,okg241x1x3f5⟩
  · rcases hr with ⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩|⟨rfl|rfl,rfl⟩
    · exact ⟨g241x1x4f0,okg241x1x4f0⟩
    · exact ⟨g241x1x4f1,okg241x1x4f1⟩
    · exact ⟨g241x1x4f2,okg241x1x4f2⟩
    · exact ⟨g241x1x4f3,okg241x1x4f3⟩
    · exact ⟨g241x1x4f4,okg241x1x4f4⟩
    · exact ⟨g241x1x4f5,okg241x1x4f5⟩

end Sun273568.Panels
