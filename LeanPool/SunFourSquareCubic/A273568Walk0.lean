/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568WalkDefs

/-! # Walk0 -/

@[expose] public section

namespace Sun273568.Walk
/-- Rotation matrix `m0x0` for the walk0 case. -/
def m0x0 : Mat := ((-1,-2,2),(-2,-1,-2),(2,-2,-1))
/-- Rotation matrix `m0x1` for the walk0 case. -/
def m0x1 : Mat := ((-1,2,2),(-2,1,-2),(2,2,-1))
/-- Rotation matrix `m0x2` for the walk0 case. -/
def m0x2 : Mat := ((-1,2,-2),(-2,-2,-1),(2,-1,-2))
/-- Rotation matrix `m0x3` for the walk0 case. -/
def m0x3 : Mat := ((-1,-2,-2),(2,1,-2),(2,-2,1))
/-- Rotation matrix `m0x4` for the walk0 case. -/
def m0x4 : Mat := ((-1,2,-2),(2,-1,-2),(-2,-2,-1))
/-- Rotation matrix `m0x5` for the walk0 case. -/
def m0x5 : Mat := ((-1,-2,2),(2,-2,-1),(-2,-1,-2))
/-- Rotation matrix `m0x6` for the walk0 case. -/
def m0x6 : Mat := ((-1,2,2),(-2,1,-2),(-2,-2,1))
/-- Rotation matrix `m0x7` for the walk0 case. -/
def m0x7 : Mat := ((1,-2,-2),(-2,1,-2),(-2,-2,1))
/-- Rotation matrix `m0x8` for the walk0 case. -/
def m0x8 : Mat := ((1,-2,2),(-2,-2,-1),(2,-1,-2))
/-- Rotation matrix `m0x9` for the walk0 case. -/
def m0x9 : Mat := ((1,2,2),(-2,-1,2),(2,-2,1))
/-- Rotation matrix `m0x10` for the walk0 case. -/
def m0x10 : Mat := ((-1,-2,-2),(-2,2,-1),(-2,-1,2))
/-- Rotation matrix `m0x11` for the walk0 case. -/
def m0x11 : Mat := ((-1,-2,2),(-2,2,1),(2,1,2))
/-- Rotation matrix `m0x12` for the walk0 case. -/
def m0x12 : Mat := ((1,-2,-2),(2,-1,2),(-2,-2,1))
/-- Rotation matrix `m0x13` for the walk0 case. -/
def m0x13 : Mat := ((-1,2,-2),(-2,-2,-1),(-2,1,2))
/-- Rotation matrix `m0x14` for the walk0 case. -/
def m0x14 : Mat := ((1,-2,2),(2,-1,-2),(2,2,1))
/-- Rotation matrix `m0x15` for the walk0 case. -/
def m0x15 : Mat := ((1,2,-2),(-2,-1,-2),(-2,2,1))
/-- Rotation matrix `m0x16` for the walk0 case. -/
def m0x16 : Mat := ((-1,2,2),(2,2,-1),(-2,1,-2))
/-- Rotation matrix `m0x17` for the walk0 case. -/
def m0x17 : Mat := ((-1,2,-2),(2,2,1),(2,-1,-2))
/-- Rotation matrix `m0x18` for the walk0 case. -/
def m0x18 : Mat := ((1,-2,-2),(2,2,-1),(2,-1,2))
/-- Rotation matrix `m0x19` for the walk0 case. -/
def m0x19 : Mat := ((1,-2,-2),(-2,-2,1),(-2,1,-2))
/-- Rotation matrix `m0x20` for the walk0 case. -/
def m0x20 : Mat := ((1,2,2),(-2,2,-1),(-2,-1,2))
/-- Rotation matrix `m0x21` for the walk0 case. -/
def m0x21 : Mat := ((-1,-2,-2),(-2,2,-1),(2,1,-2))
/-- Ordered certificate data `family0` for the walk0 case. -/
def family0 : List Component := [
  ⟨0, 3, 250, 7521306, [⟨7521306, 6195656, m0x0⟩, ⟨6195656, 7521305, m0x1⟩, ⟨7521305, 270255,
    m0x2⟩, ⟨270255, 2299973, m0x3⟩, ⟨2299973, 3523418, m0x4⟩, ⟨3523418, 8787034, m0x5⟩, ⟨8787034,
    3523417, m0x0⟩, ⟨3523417, 2299972, m0x4⟩, ⟨2299972, 270254, m0x6⟩, ⟨270254, 7521306, m0x5⟩],
    [⟨8787033, 3523417, m0x2⟩, ⟨6195658, 7521305, m0x0⟩, ⟨240644, 2299973, m0x7⟩, ⟨240645,
    7521306, m0x8⟩]⟩,
  ⟨0, 3, 251, 7698798, [⟨7698798, 6068847, m0x0⟩, ⟨6068847, 6064708, m0x9⟩, ⟨6064708, 7698799,
    m0x1⟩, ⟨7698799, 1613900, m0x10⟩, ⟨1613900, 3389381, m0x7⟩, ⟨3389381, 2899098, m0x4⟩,
    ⟨2899098, 2899097, m0x11⟩, ⟨2899097, 3389380, m0x4⟩, ⟨3389380, 1616153, m0x12⟩, ⟨1616153,
    7698798, m0x13⟩], [⟨6064709, 6068846, m0x14⟩, ⟨6068846, 7698799, m0x0⟩, ⟨1616154, 3389381,
    m0x15⟩, ⟨1613903, 7698798, m0x10⟩]⟩,
  ⟨0, 3, 248, 7820014, [⟨7820014, 6590511, m0x0⟩, ⟨6590511, 6344004, m0x9⟩, ⟨6344004, 7820015,
    m0x1⟩, ⟨7820015, 1495581, m0x10⟩, ⟨1495581, 7733260, m0x13⟩, ⟨7733260, 5331546, m0x16⟩,
    ⟨5331546, 7212655, m0x0⟩, ⟨7212655, 7212654, m0x10⟩, ⟨7212654, 5331545, m0x0⟩, ⟨5331545,
    7733263, m0x17⟩, ⟨7733263, 1542877, m0x10⟩, ⟨1542877, 7820014, m0x13⟩], [⟨6344005, 6590510,
    m0x14⟩, ⟨6590510, 7820015, m0x0⟩, ⟨1542879, 7733260, m0x10⟩, ⟨1495583, 7820014, m0x10⟩]⟩,
  ⟨0, 3, 247, 2599599, [⟨2599599, 5302126, m0x10⟩, ⟨5302126, 7049800, m0x0⟩, ⟨7049800, 4751449,
    m0x12⟩, ⟨4751449, 4013704, m0x2⟩, ⟨4013704, 8325004, m0x18⟩, ⟨8325004, 8370767, m0x19⟩,
    ⟨8370767, 3965765, m0x20⟩, ⟨3965765, 4751450, m0x4⟩, ⟨4751450, 7049802, m0x15⟩, ⟨7049802,
    5302127, m0x0⟩, ⟨5302127, 2599598, m0x10⟩, ⟨2599598, 2599599, m0x11⟩], [⟨3965764, 8370764,
    m0x18⟩, ⟨8370764, 8325007, m0x19⟩, ⟨8325007, 4013706, m0x20⟩, ⟨4672588, 7049802, m0x7⟩,
    ⟨4672591, 4013704, m0x21⟩, ⟨4013706, 4751450, m0x5⟩]⟩,
  ⟨0, 3, 253, 4798340, [⟨4798340, 6924042, m0x7⟩, ⟨6924042, 5384776, m0x0⟩, ⟨5384776, 5384778,
    m0x7⟩, ⟨5384778, 6924040, m0x0⟩, ⟨6924040, 4709743, m0x12⟩, ⟨4709743, 3734873, m0x21⟩,
    ⟨3734873, 4798340, m0x4⟩], [⟨4709742, 6924042, m0x15⟩, ⟨4798341, 3734873, m0x2⟩, ⟨3734874,
    4798340, m0x5⟩]⟩,
  ⟨0, 3, 254, 5254554, [⟨5254554, 7123119, m0x0⟩, ⟨7123119, 7123118, m0x10⟩, ⟨7123118, 5254553,
    m0x0⟩, ⟨5254553, 7601482, m0x17⟩, ⟨7601482, 6153544, m0x0⟩, ⟨6153544, 7601480, m0x1⟩,
    ⟨7601480, 5254554, m0x16⟩], [⟨6153546, 7601480, m0x0⟩]⟩]


theorem tested0 : family0.all test = true := by decide +kernel
end Sun273568.Walk
