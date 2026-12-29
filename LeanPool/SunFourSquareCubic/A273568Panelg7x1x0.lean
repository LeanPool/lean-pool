/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x0 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x0f0` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f0 : Tree := (.split (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0]))
 (.split (.split (.leaf [e7x0])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x0]))
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x45,e7x117,e7x46,e7x118,e7x17,e7x47,e7x18,e7x12,e7x50,e7x119,e7x120,e7x121]))
 (.split (.leaf [e7x0])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x2,e7x5,e7x6,e7x7,e7x8,e7x10,e7x12,e7x13,e7x14,e7x15,e7x122,e7x80,e7x123,e7x124]))
 (.leaf [e7x0]))
theorem okg7x1x0f0 : certify 7 ds7 9 true (0, 1, 3) (1, 0, 0) (0, 1, 1) g7x1x0f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f1` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f1 : Tree := (.split (.split (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.split (.split (.leaf [e7x22])
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.leaf [e7x22]))
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.leaf [e7x66,e7x125,e7x90,e7x126,e7x39,e7x31,e7x40,e7x99,e7x63,e7x127,e7x128,e7x129]))
 (.split (.leaf [e7x22])
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.leaf [e7x26,e7x27,e7x28,e7x29,e7x30,e7x31,e7x33,e7x35,e7x36,e7x37,e7x95,e7x130,e7x131,e7x132]))
 (.leaf [e7x22]))
theorem okg7x1x0f1 : certify 7 ds7 9 true (0, 1, 3) (-1, 0, 0) (0, 1, 1) g7x1x0f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f2` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f2 : Tree := (.split (.leaf [e7x0])
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x43,e7x20,e7x42,e7x44])
 (.leaf [e7x43,e7x20,e7x42,e7x44]))
 (.split (.leaf [e7x43,e7x20,e7x42,e7x44])
 (.leaf [e7x43,e7x20,e7x42,e7x44])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.leaf [e7x22]))
theorem okg7x1x0f2 : certify 7 ds7 9 true (0, 1, 3) (0, 1, 0) (1, 0, 1) g7x1x0f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f3` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f3 : Tree :=
  (.split (.split (.leaf [e7x45, e7x3, e7x61, e7x46, e7x8, e7x98, e7x62, e7x48, e7x49, e7x51,
    e7x52, e7x65, e7x133, e7x58])
 (.leaf [e7x45, e7x3, e7x46, e7x8, e7x48, e7x49, e7x50, e7x51, e7x52, e7x53, e7x79, e7x54, e7x55,
   e7x94, e7x56, e7x57, e7x58, e7x72, e7x59])
 (.split (.leaf [e7x45, e7x3, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x134, e7x52,
   e7x65, e7x79, e7x135, e7x58, e7x81])
 (.leaf [e7x45, e7x3, e7x66, e7x46, e7x8, e7x47, e7x63, e7x50, e7x51, e7x68, e7x56, e7x69, e7x70,
   e7x71, e7x57, e7x58, e7x72, e7x73])
 (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45,e7x25,e7x3,e7x66]))
 (.leaf [e7x45, e7x3, e7x61, e7x8, e7x62, e7x48, e7x49, e7x51, e7x64, e7x52, e7x136, e7x79,
   e7x137, e7x138, e7x139, e7x114, e7x58, e7x59]))
 (.leaf [e7x1])
 (.leaf [e7x23])
 (.split (.leaf [e7x25, e7x66, e7x77, e7x30, e7x86, e7x48, e7x84, e7x51, e7x87, e7x91, e7x88,
   e7x140, e7x141, e7x68, e7x142, e7x116, e7x143, e7x74])
 (.split (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45, e7x25, e7x66, e7x90, e7x30, e7x99, e7x48, e7x63, e7x50, e7x94, e7x68, e7x100,
   e7x101, e7x102, e7x83, e7x103, e7x58, e7x104])
 (.leaf [e7x25, e7x66, e7x90, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87, e7x144, e7x88,
   e7x92, e7x94, e7x68, e7x145, e7x74]))
 (.leaf [e7x25, e7x66, e7x90, e7x30, e7x48, e7x63, e7x84, e7x51, e7x87, e7x96, e7x105, e7x88,
   e7x106, e7x94, e7x68, e7x101, e7x103, e7x72, e7x74])
 (.leaf [e7x25,e7x66,e7x90,e7x77,e7x30,e7x78,e7x86,e7x48,e7x84,e7x51,e7x87,e7x92,e7x146,e7x68])))
theorem okg7x1x0f3 : certify 7 ds7 9 true (0, 1, 3) (0, -1, 0) (1, 0, 1) g7x1x0f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f4` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f4 : Tree := (.split (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x147, e7x107, e7x62, e7x86, e7x108, e7x13, e7x109, e7x148,
   e7x110, e7x111, e7x149])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x98, e7x9, e7x62, e7x86, e7x108, e7x109, e7x148, e7x110,
   e7x111, e7x150, e7x151]))
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x76,e7x60,e7x61,e7x77,e7x98,e7x107,e7x62,e7x86,e7x48,e7x49,e7x84,e7x51])
 (.leaf [e7x2,e7x76,e7x60,e7x61,e7x77,e7x8,e7x78,e7x62,e7x48,e7x49,e7x51,e7x79,e7x113,e7x57]))
 (.split (.leaf [e7x76, e7x60, e7x152, e7x28, e7x29, e7x107, e7x62, e7x86, e7x108, e7x37, e7x153,
   e7x109, e7x110, e7x112, e7x154])
 (.leaf [e7x76, e7x60, e7x28, e7x29, e7x98, e7x107, e7x62, e7x86, e7x34, e7x153, e7x109, e7x110,
   e7x155, e7x112, e7x156])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.split (.leaf [e7x76,e7x60,e7x61,e7x77,e7x98,e7x62,e7x86,e7x108,e7x48,e7x49,e7x84,e7x51])
 (.leaf [e7x76,e7x60,e7x26,e7x61,e7x77,e7x30,e7x98,e7x86,e7x48,e7x84,e7x51,e7x115,e7x88,e7x116])
 (.leaf [e7x22])
 (.leaf [e7x22])))
theorem okg7x1x0f4 : certify 7 ds7 9 true (0, 1, 3) (0, 0, 1) (1, 1, 0) g7x1x0f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x0f5` for the panelg7x1x0 case. -/
noncomputable def g7x1x0f5 : Tree := (.split (.leaf [e7x1])
 (.split (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x1]))
 (.leaf [e7x23])
 (.split (.leaf [e7x23])
 (.leaf [e7x1])
 (.leaf [e7x23])
 (.leaf [e7x23])))
theorem okg7x1x0f5 : certify 7 ds7 9 true (0, 1, 3) (0, 0, -1) (1, 1, 0) g7x1x0f5 = true := by
  decide +kernel
end Sun273568.Panels
