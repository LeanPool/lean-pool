/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x0x0 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x0x0f0` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f0 : Tree := (.split (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0]))
 (.split (.split (.leaf [e7x0])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x0]))
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x0]))
 (.split (.leaf [e7x0])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.split (.leaf [e7x2,e7x3,e7x4,e7x5,e7x6,e7x7,e7x8,e7x9,e7x10,e7x11,e7x12,e7x13,e7x14,e7x15])
 (.leaf [e7x2,e7x16,e7x5,e7x6,e7x7,e7x8,e7x17,e7x10,e7x18,e7x12,e7x19,e7x13,e7x14,e7x15])
 (.leaf [e7x2,e7x20,e7x16,e7x5,e7x6,e7x7,e7x8,e7x9,e7x10,e7x18,e7x12,e7x21,e7x13,e7x14])
 (.leaf [e7x2,e7x3,e7x4,e7x5,e7x6,e7x7,e7x8,e7x17,e7x9,e7x10,e7x18,e7x12,e7x13,e7x14,e7x15])))
 (.leaf [e7x0]))
theorem okg7x0x0f0 : certify 7 ds7 13 false (0, 1, 3) (1, 0, 0) (0, 1, 1) g7x0x0f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x0f1` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f1 : Tree := (.split (.split (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.split (.split (.leaf [e7x22])
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.leaf [e7x22]))
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.leaf [e7x22]))
 (.split (.leaf [e7x22])
 (.leaf [e7x23])
 (.leaf [e7x23])
 (.split (.leaf [e7x24, e7x25, e7x26, e7x27, e7x28, e7x29, e7x30, e7x31, e7x32, e7x33, e7x34,
   e7x35, e7x36, e7x37])
 (.leaf [e7x38,e7x26,e7x27,e7x28,e7x29,e7x30,e7x39,e7x31,e7x40,e7x33,e7x35,e7x36,e7x37,e7x41])
 (.leaf [e7x38,e7x42,e7x26,e7x27,e7x28,e7x29,e7x30,e7x31,e7x40,e7x33,e7x34,e7x35,e7x36,e7x37])
 (.leaf [e7x24, e7x25, e7x26, e7x27, e7x28, e7x29, e7x30, e7x39, e7x31, e7x40, e7x33, e7x34,
   e7x35, e7x36, e7x37])))
 (.leaf [e7x22]))
theorem okg7x0x0f1 : certify 7 ds7 13 false (0, 1, 3) (-1, 0, 0) (0, 1, 1) g7x0x0f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x0f2` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f2 : Tree := (.split (.leaf [e7x0])
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x43,e7x20,e7x42,e7x44])
 (.leaf [e7x0]))
 (.split (.leaf [e7x22])
 (.leaf [e7x43,e7x20,e7x42,e7x44])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.leaf [e7x22]))
theorem okg7x0x0f2 : certify 7 ds7 13 false (0, 1, 3) (0, 1, 0) (1, 0, 1) g7x0x0f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x0f3` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f3 : Tree := (.split (.split (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x0]))
 (.leaf [e7x45, e7x3, e7x46, e7x8, e7x47, e7x48, e7x49, e7x50, e7x51, e7x52, e7x53, e7x54, e7x55,
   e7x56, e7x57, e7x58, e7x59])
 (.split (.split (.split (.leaf [e7x45, e7x60, e7x61, e7x46, e7x8, e7x47, e7x62, e7x48, e7x63,
   e7x50, e7x51, e7x64, e7x52, e7x65, e7x55])
 (.leaf [e7x45,e7x3,e7x61,e7x46,e7x8,e7x47,e7x62,e7x48,e7x63,e7x50,e7x51,e7x64,e7x52,e7x65,e7x55])
 (.leaf [e7x45,e7x3,e7x66,e7x61,e7x46,e7x8,e7x47,e7x62,e7x48,e7x63,e7x50,e7x51,e7x64,e7x65])
 (.leaf [e7x45,e7x60,e7x66,e7x61,e7x46,e7x8,e7x47,e7x62,e7x48,e7x63,e7x50,e7x51,e7x64,e7x65]))
 (.leaf [e7x45,e7x3,e7x66,e7x46,e7x8,e7x47,e7x62,e7x48,e7x63,e7x50,e7x51,e7x65])
 (.leaf [e7x45,e7x3,e7x66,e7x46,e7x8,e7x62,e7x48,e7x63,e7x50,e7x51,e7x67,e7x65])
 (.leaf [e7x45,e7x3,e7x66,e7x61,e7x46,e7x8,e7x62,e7x48,e7x63,e7x50,e7x51,e7x64,e7x67,e7x65]))
 (.leaf [e7x45, e7x3, e7x66, e7x46, e7x8, e7x47, e7x63, e7x50, e7x51, e7x68, e7x56, e7x69, e7x70,
   e7x71, e7x57, e7x58, e7x72, e7x73, e7x74, e7x59, e7x75])
 (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45,e7x25,e7x3,e7x66]))
 (.split (.leaf [e7x45,e7x76,e7x60,e7x61,e7x46,e7x77,e7x8,e7x78,e7x62,e7x48,e7x49,e7x51,e7x52])
 (.split (.leaf [e7x45, e7x76, e7x60, e7x61, e7x46, e7x8, e7x78, e7x62, e7x48, e7x63, e7x50,
   e7x51, e7x52, e7x79, e7x55])
 (.split (.leaf [e7x0])
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x45, e7x60, e7x61, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x64, e7x52,
   e7x80, e7x65, e7x79, e7x55, e7x81, e7x82])
 (.leaf [e7x0]))
 (.split (.leaf [e7x45, e7x76, e7x60, e7x61, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51,
   e7x52, e7x80, e7x79, e7x55])
 (.leaf [e7x45, e7x60, e7x61, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x64, e7x52,
   e7x67, e7x65, e7x79, e7x55])
 (.leaf [e7x45,e7x60,e7x66,e7x61,e7x46,e7x8,e7x62,e7x48,e7x63,e7x50,e7x51,e7x64,e7x67,e7x65])
 (.leaf [e7x45,e7x76,e7x60,e7x61,e7x46,e7x8,e7x62,e7x48,e7x63,e7x50,e7x51,e7x52,e7x79,e7x55]))
 (.leaf [e7x45, e7x76, e7x60, e7x61, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x52,
   e7x80, e7x79, e7x55]))
 (.leaf [e7x45, e7x60, e7x61, e7x46, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x64, e7x52,
   e7x67, e7x65, e7x79, e7x58, e7x59])
 (.leaf [e7x45, e7x76, e7x60, e7x61, e7x46, e7x77, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51,
   e7x52, e7x79, e7x59]))
 (.leaf [e7x45, e7x76, e7x60, e7x61, e7x77, e7x8, e7x62, e7x48, e7x63, e7x50, e7x51, e7x52,
   e7x79, e7x83, e7x59])
 (.leaf [e7x45, e7x76, e7x60, e7x61, e7x77, e7x8, e7x62, e7x48, e7x49, e7x84, e7x51, e7x52,
   e7x79, e7x59, e7x85])))
 (.leaf [e7x1])
 (.leaf [e7x23])
 (.split (.split (.leaf [e7x76, e7x60, e7x66, e7x61, e7x77, e7x8, e7x86, e7x48, e7x49, e7x84,
   e7x51, e7x87, e7x88, e7x81, e7x89])
 (.leaf [e7x76, e7x60, e7x66, e7x61, e7x77, e7x8, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87,
   e7x88, e7x70, e7x81])
 (.split (.leaf [e7x76, e7x60, e7x66, e7x61, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50,
   e7x51, e7x87, e7x88, e7x81])
 (.leaf [e7x76, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87, e7x91,
   e7x88, e7x92, e7x93, e7x94, e7x81])
 (.split (.leaf [e7x76, e7x60, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51,
   e7x87, e7x95, e7x96, e7x88])
 (.split (.leaf [e7x76, e7x60, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51,
   e7x87, e7x96, e7x88])
 (.leaf [e7x45,e7x76,e7x66,e7x90,e7x77,e7x30,e7x86,e7x48,e7x63,e7x50,e7x51,e7x91,e7x92,e7x93])
 (.leaf [e7x76, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87, e7x91,
   e7x96, e7x88, e7x92, e7x93])
 (.leaf [e7x76, e7x60, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87,
   e7x95, e7x96, e7x88]))
 (.split (.leaf [e7x22])
 (.leaf [e7x76, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51, e7x87, e7x95,
   e7x91, e7x96, e7x88, e7x92, e7x74, e7x97])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.leaf [e7x22]))
 (.leaf [e7x76, e7x60, e7x66, e7x90, e7x77, e7x30, e7x98, e7x86, e7x48, e7x63, e7x50, e7x51,
   e7x87, e7x96, e7x88]))
 (.leaf [e7x76,e7x60,e7x66,e7x61,e7x90,e7x77,e7x30,e7x98,e7x86,e7x48,e7x84,e7x51,e7x87]))
 (.split (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45,e7x25,e7x3,e7x66])
 (.leaf [e7x45, e7x25, e7x66, e7x90, e7x30, e7x99, e7x48, e7x63, e7x50, e7x94, e7x68, e7x100,
   e7x101, e7x102, e7x83, e7x103, e7x58, e7x104, e7x81, e7x74, e7x59])
 (.split (.leaf [e7x45, e7x25, e7x66, e7x90, e7x77, e7x30, e7x86, e7x48, e7x63, e7x50, e7x51,
   e7x91, e7x92, e7x93])
 (.leaf [e7x45,e7x25,e7x66,e7x90,e7x30,e7x86,e7x48,e7x63,e7x50,e7x51,e7x92,e7x93])
 (.leaf [e7x45,e7x25,e7x66,e7x90,e7x30,e7x86,e7x99,e7x48,e7x63,e7x50,e7x51,e7x92])
 (.split (.leaf [e7x45, e7x76, e7x66, e7x90, e7x77, e7x30, e7x86, e7x99, e7x48, e7x63, e7x50,
   e7x51, e7x91, e7x92])
 (.leaf [e7x45,e7x25,e7x66,e7x90,e7x77,e7x30,e7x86,e7x99,e7x48,e7x63,e7x50,e7x51,e7x91,e7x92])
 (.leaf [e7x25, e7x66, e7x90, e7x77, e7x30, e7x86, e7x99, e7x48, e7x63, e7x50, e7x51, e7x87,
   e7x91, e7x96, e7x92])
 (.leaf [e7x76, e7x66, e7x90, e7x77, e7x30, e7x86, e7x99, e7x48, e7x63, e7x50, e7x51, e7x87,
   e7x91, e7x96, e7x92]))))
 (.leaf [e7x25, e7x66, e7x90, e7x30, e7x99, e7x48, e7x63, e7x84, e7x51, e7x87, e7x96, e7x105,
   e7x106, e7x94, e7x101, e7x103, e7x81])
 (.split (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22])
 (.leaf [e7x22]))))
theorem okg7x0x0f3 : certify 7 ds7 13 false (0, 1, 3) (0, -1, 0) (1, 0, 1) g7x0x0f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x0f4` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f4 : Tree := (.split (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x107, e7x62, e7x86, e7x108, e7x13, e7x37,
   e7x109, e7x110, e7x111, e7x112])
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x98, e7x9, e7x62, e7x86, e7x34, e7x13, e7x37,
   e7x109, e7x110])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x98, e7x9, e7x62, e7x86, e7x34, e7x49, e7x84,
   e7x109, e7x110])))
 (.split (.leaf [e7x0])
 (.leaf [e7x0])
 (.leaf [e7x76,e7x60,e7x61,e7x77,e7x98,e7x9,e7x62,e7x86,e7x48,e7x49,e7x84,e7x51])
 (.leaf [e7x2, e7x76, e7x60, e7x61, e7x77, e7x8, e7x78, e7x62, e7x48, e7x49, e7x51, e7x52, e7x79,
   e7x113, e7x114]))
 (.split (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x107, e7x62, e7x86, e7x108, e7x13,
   e7x37, e7x109, e7x110, e7x111, e7x112])
 (.split (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x98, e7x9, e7x62, e7x86, e7x34, e7x13,
   e7x37, e7x109, e7x110])
 (.leaf [e7x76, e7x60, e7x5, e7x6, e7x28, e7x29, e7x98, e7x9, e7x62, e7x86, e7x34, e7x49, e7x84,
   e7x109, e7x110])
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.leaf [e7x22])
 (.leaf [e7x22]))
 (.split (.leaf [e7x76,e7x60,e7x61,e7x77,e7x98,e7x62,e7x86,e7x34,e7x48,e7x49,e7x84,e7x51])
 (.leaf [e7x76, e7x60, e7x26, e7x61, e7x77, e7x30, e7x98, e7x86, e7x48, e7x84, e7x51, e7x87,
   e7x115, e7x88, e7x116])
 (.leaf [e7x22])
 (.leaf [e7x22])))
theorem okg7x0x0f4 : certify 7 ds7 13 false (0, 1, 3) (0, 0, 1) (1, 1, 0) g7x0x0f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x0f5` for the panelg7x0x0 case. -/
noncomputable def g7x0x0f5 : Tree := (.split (.leaf [e7x1])
 (.split (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x1])
 (.leaf [e7x1]))
 (.leaf [e7x23])
 (.split (.leaf [e7x23])
 (.leaf [e7x1])
 (.leaf [e7x23])
 (.leaf [e7x23])))
theorem okg7x0x0f5 : certify 7 ds7 13 false (0, 1, 3) (0, 0, -1) (1, 1, 0) g7x0x0f5 = true := by
  decide +kernel
end Sun273568.Panels
