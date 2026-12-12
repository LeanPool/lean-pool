/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.CheckerSound
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.JOk
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells00
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells01
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells02
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells03
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells04
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells05
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells06
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells07
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells08
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells09
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells10
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells11
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells12
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Cells13

/-!
# C-B5 certificate: assembly

`continuation_cert_aux`: `CertAt ρ_a ρ_b ρ` for every cell `(ρ_a, ρ_b) ∈ contCells` and every
`ρ ∈ [ρ_a, ρ_b]`, from the 98 kernel checks `cell_m₁_m₂` (`Cells00`–`Cells13`), the J-table check
`jtab_ok` (`JOk.lean`) and the soundness theorem `checkCell_sound` (`CheckerSound.lean`).
It is the statement of the contract `continuation_cert` (`CertIface.lean`).
-/

@[expose] public section

namespace QStab.Cont.Cert

open Set

/-- The consecutive breakpoint pairs, as an explicit list. -/
theorem contPairs_eq : contBreaks.zip contBreaks.tail =
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 12),
     (12, 14), (14, 16), (16, 18), (18, 20), (20, 22), (22, 24), (24, 26), (26, 28), (28, 30),
     (30, 32), (32, 34), (34, 36), (36, 38), (38, 40), (40, 42), (42, 44), (44, 46), (46, 48),
     (48, 50), (50, 52), (52, 54), (54, 56), (56, 58), (58, 60), (60, 62), (62, 64), (64, 66),
     (66, 68), (68, 70), (70, 72), (72, 74), (74, 76), (76, 78), (78, 80), (80, 82), (82, 84),
     (84, 86), (86, 88), (88, 90), (90, 92), (92, 94), (94, 96), (96, 98), (98, 100), (100, 102),
     (102, 104), (104, 106), (106, 108), (108, 110), (110, 112), (112, 114), (114, 116),
     (116, 120), (120, 124), (124, 128), (128, 132), (132, 136), (136, 140), (140, 144),
     (144, 148), (148, 152), (152, 156), (156, 160), (160, 164), (164, 168), (168, 172),
     (172, 176), (176, 180), (180, 184), (184, 188), (188, 192), (192, 196), (196, 200),
     (200, 204), (204, 208), (208, 212), (212, 216), (216, 220), (220, 224), (224, 228),
     (228, 232), (232, 236), (236, 240), (240, 244), (244, 248), (248, 252), (252, 256)] := by
  rfl

/-- All 98 cells pass the checker. -/
theorem cells_ok : ∀ p ∈ contBreaks.zip contBreaks.tail, checkCell jtab p.1 p.2 = true := by
  rw [contPairs_eq]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl
  exacts [cell_0_1, cell_1_2, cell_2_3, cell_3_4, cell_4_5, cell_5_6, cell_6_7, cell_7_8, cell_8_9,
    cell_9_10, cell_10_12, cell_12_14, cell_14_16, cell_16_18, cell_18_20, cell_20_22, cell_22_24,
    cell_24_26, cell_26_28, cell_28_30, cell_30_32, cell_32_34, cell_34_36, cell_36_38, cell_38_40,
    cell_40_42, cell_42_44, cell_44_46, cell_46_48, cell_48_50, cell_50_52, cell_52_54, cell_54_56,
    cell_56_58, cell_58_60, cell_60_62, cell_62_64, cell_64_66, cell_66_68, cell_68_70, cell_70_72,
    cell_72_74, cell_74_76, cell_76_78, cell_78_80, cell_80_82, cell_82_84, cell_84_86, cell_86_88,
    cell_88_90, cell_90_92, cell_92_94, cell_94_96, cell_96_98, cell_98_100, cell_100_102,
    cell_102_104, cell_104_106, cell_106_108, cell_108_110, cell_110_112, cell_112_114,
    cell_114_116, cell_116_120, cell_120_124, cell_124_128, cell_128_132, cell_132_136,
    cell_136_140, cell_140_144, cell_144_148, cell_148_152, cell_152_156, cell_156_160,
    cell_160_164, cell_164_168, cell_168_172, cell_172_176, cell_176_180, cell_180_184,
    cell_184_188, cell_188_192, cell_192_196, cell_196_200, cell_200_204, cell_204_208,
    cell_208_212, cell_212_216, cell_216_220, cell_220_224, cell_224_228, cell_228_232,
    cell_232_236, cell_236_240, cell_240_244, cell_244_248, cell_248_252, cell_252_256]

/-- `(C)` Lemma `continuationcert` certificate: `CertAt` on every cell (statement of
`continuation_cert`). -/
theorem continuation_cert_aux :
    ∀ c ∈ contCells, ∀ ρ ∈ Icc (c.1 : ℝ) (c.2 : ℝ), CertAt (c.1 : ℝ) (c.2 : ℝ) ρ := by
  intro c hc ρ hρ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h12, h2⟩ := contBreaks_bounds p hp
  exact checkCell_sound jtab_ok h12 h2 (cells_ok p hp) ρ hρ

end QStab.Cont.Cert
