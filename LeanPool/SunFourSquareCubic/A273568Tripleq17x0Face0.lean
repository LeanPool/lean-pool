/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x0f0` for the tripleq17x0face0 case. -/
noncomputable def q17x0f0 : Tree :=
  (.split [] (.split [o17x0, o17x1, o17x2, o17x3, o17x4, o17x5, o17x6, o17x7, o17x8, o17x9,
    o17x10, o17x11, o17x12, o17x13, o17x14, o17x15, o17x16, o17x17, o17x18, o17x19, o17x20,
    o17x21, o17x22, o17x23, o17x24, o17x25, o17x26, o17x27, o17x28] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x29]))
 (.split [o17x30, o17x31, o17x32, o17x33, o17x34, o17x35, o17x36, o17x9, o17x37, o17x38, o17x39,
   o17x40, o17x41, o17x42, o17x43, o17x44, o17x45, o17x46, o17x47, o17x48, o17x49, o17x50,
   o17x51, o17x52, o17x53, o17x54, o17x55, o17x56, o17x57, o17x58, o17x59, o17x60, o17x61,
   o17x62, o17x63, o17x64, o17x65] (.split [o17x66, o17x67, o17x68, o17x69, o17x70, o17x71,
   o17x72, o17x73, o17x74, o17x75, o17x76, o17x77, o17x78, o17x79, o17x15, o17x80, o17x81,
   o17x82, o17x83, o17x84, o17x85, o17x86, o17x87, o17x88, o17x89, o17x90, o17x25, o17x91,
   o17x92, o17x93] (.leaf [o17x29])
 (.split [o17x94, o17x95, o17x96, o17x97, o17x98, o17x99, o17x100, o17x101, o17x102, o17x103,
   o17x104, o17x105, o17x106, o17x107, o17x108, o17x109, o17x110, o17x111, o17x112] (.leaf
   [o17x29])
 (.leaf [o17x113,o17x114,o17x115,o17x116])
 (.leaf [o17x117])
 (.leaf [o17x29]))
 (.split [o17x1, o17x117, o17x95, o17x97, o17x118, o17x119, o17x120, o17x100, o17x121, o17x101,
   o17x122, o17x123, o17x124, o17x107, o17x108, o17x109] (.leaf [o17x113, o17x125, o17x126])
 (.leaf [o17x99,o17x127,o17x128,o17x111,o17x112])
 (.leaf [o17x129,o17x128,o17x111])
 (.leaf [o17x113,o17x98,o17x105,o17x126]))
 (.leaf [o17x29]))
 (.split [o17x67, o17x94, o17x130, o17x96, o17x131, o17x114, o17x98, o17x132, o17x133, o17x100,
   o17x101, o17x134, o17x135, o17x136, o17x137, o17x138, o17x139, o17x140, o17x141, o17x142,
   o17x78, o17x143, o17x144, o17x107, o17x90, o17x145, o17x146, o17x91, o17x108, o17x110,
   o17x147, o17x148, o17x149, o17x150, o17x112, o17x151] (.split [o17x68, o17x152, o17x70,
   o17x153, o17x154, o17x8, o17x155, o17x15, o17x106, o17x156, o17x157] (.leaf [o17x66, o17x69,
   o17x97, o17x158])
 (.leaf [o17x159,o17x158])
 (.leaf [o17x95,o17x97])
 (.leaf [o17x158,o17x160]))
 (.split [o17x159, o17x68, o17x152, o17x161, o17x162, o17x163, o17x155, o17x158, o17x164,
   o17x165] (.leaf [])
 (.leaf [o17x166])
 (.leaf [o17x97])
 (.leaf []))
 (.split [o17x97, o17x161, o17x70, o17x167, o17x168, o17x153, o17x154, o17x169, o17x157] (.leaf
   [o17x170, o17x159])
 (.leaf [o17x170,o17x159])
 (.leaf [o17x170,o17x159])
 (.leaf [o17x159,o17x68,o17x152,o17x106,o17x158]))
 (.split [o17x159,o17x68,o17x152,o17x163,o17x155,o17x15,o17x106,o17x171,o17x158] (.leaf [o17x172])
 (.leaf [])
 (.leaf [o17x164])
 (.leaf [o17x172])))
 (.split [o17x67, o17x68, o17x95, o17x96, o17x97, o17x70, o17x120, o17x4, o17x71, o17x133,
   o17x100, o17x127, o17x121, o17x173, o17x101, o17x134, o17x153, o17x135, o17x136, o17x73,
   o17x103, o17x104, o17x174, o17x142, o17x15, o17x175, o17x123, o17x128, o17x176, o17x124,
   o17x177, o17x107, o17x88, o17x90, o17x178, o17x108, o17x179, o17x157, o17x148, o17x150]
   (.split [o17x170, o17x66, o17x129, o17x69, o17x122, o17x82] (.leaf [o17x117, o17x180, o17x79])
 (.leaf [o17x94,o17x180])
 (.leaf [o17x180,o17x79])
 (.leaf [o17x94]))
 (.split [o17x170, o17x94, o17x129, o17x130, o17x181, o17x168, o17x182, o17x180, o17x137,
   o17x183, o17x184, o17x112] (.leaf [o17x66])
 (.leaf [o17x185])
 (.leaf [o17x185])
 (.leaf [o17x154]))
 (.split [o17x170,o17x66,o17x94,o17x129,o17x69,o17x180,o17x79,o17x186] (.leaf [])
 (.leaf [o17x130])
 (.leaf [o17x130])
 (.leaf [o17x130]))
 (.split [o17x66, o17x94, o17x69, o17x131, o17x98, o17x137, o17x75, o17x78, o17x89, o17x112]
   (.leaf [o17x181, o17x74, o17x155])
 (.leaf [o17x170,o17x130,o17x140])
 (.leaf [o17x170])
 (.leaf [o17x155,o17x140,o17x106])))
 (.split [o17x172, o17x68, o17x96, o17x152, o17x98, o17x99, o17x187, o17x100, o17x173, o17x154,
   o17x73, o17x75, o17x102, o17x104, o17x77, o17x78, o17x15, o17x84, o17x86, o17x107, o17x188,
   o17x108, o17x109, o17x110, o17x92, o17x189, o17x190, o17x149, o17x115, o17x116, o17x112,
   o17x160] (.leaf [o17x29])
 (.split [o17x191,o17x114,o17x70,o17x133,o17x192,o17x101,o17x136] (.leaf [o17x29])
 (.leaf [o17x159])
 (.leaf [o17x130])
 (.leaf []))
 (.leaf [o17x29])
 (.leaf [o17x29])))
 (.split [o17x1, o17x193, o17x95, o17x70, o17x194, o17x4, o17x71, o17x195, o17x121, o17x6,
   o17x196, o17x79, o17x197, o17x198, o17x199, o17x200, o17x201, o17x19, o17x202, o17x124,
   o17x203, o17x204, o17x205, o17x90, o17x206, o17x207, o17x208, o17x209, o17x210, o17x211,
   o17x212, o17x93, o17x213, o17x64, o17x65] (.leaf [o17x29])
 (.split [o17x170, o17x66, o17x129, o17x97, o17x214, o17x119, o17x120, o17x215, o17x101, o17x9,
   o17x72, o17x180, o17x10, o17x216, o17x217, o17x76, o17x39, o17x122, o17x45, o17x123, o17x128,
   o17x109, o17x58, o17x60] (.split [o17x2, o17x118, o17x218, o17x125, o17x219] (.leaf [o17x220])
 (.leaf [o17x220])
 (.leaf [o17x220])
 (.leaf []))
 (.split [o17x221,o17x161,o17x218,o17x108,o17x179,o17x222] (.leaf [o17x125])
 (.leaf [o17x130])
 (.leaf [o17x223])
 (.leaf []))
 (.leaf [o17x220,o17x118,o17x224,o17x125])
 (.split [o17x118,o17x125,o17x175,o17x108] (.leaf [o17x219,o17x179])
 (.leaf [o17x31,o17x179])
 (.leaf [o17x219,o17x179])
 (.leaf [o17x31,o17x179])))
 (.split [o17x170, o17x129, o17x220, o17x97, o17x221, o17x32, o17x118, o17x214, o17x225, o17x119,
   o17x120, o17x173, o17x101, o17x182, o17x180, o17x224, o17x217, o17x122, o17x43, o17x226,
   o17x125, o17x227, o17x219] (.leaf [o17x29])
 (.leaf [o17x45,o17x123,o17x128])
 (.leaf [o17x29])
 (.leaf [o17x2,o17x45]))
 (.split [o17x66, o17x2, o17x228, o17x117, o17x32, o17x118, o17x225, o17x119, o17x9, o17x37,
   o17x74, o17x122, o17x125, o17x229, o17x57, o17x60] (.split [o17x0, o17x113, o17x12, o17x230,
   o17x26] (.leaf [o17x29])
 (.leaf [o17x45])
 (.leaf [o17x29])
 (.leaf [o17x231]))
 (.split [o17x31, o17x120, o17x100, o17x72, o17x45, o17x126, o17x58] (.leaf [o17x0, o17x113,
   o17x18, o17x26])
 (.leaf [o17x170,o17x129,o17x18,o17x179])
 (.leaf [o17x170,o17x129,o17x214])
 (.leaf [o17x113,o17x38,o17x18,o17x179]))
 (.split [o17x170,o17x129,o17x214,o17x180,o17x16,o17x58] (.leaf [o17x0])
 (.leaf [o17x219])
 (.leaf [o17x0])
 (.leaf [o17x0]))
 (.split [o17x0,o17x113,o17x72,o17x12,o17x75] (.leaf [o17x29])
 (.leaf [])
 (.leaf [o17x26])
 (.leaf [o17x29]))))
 (.leaf [o17x29]))
theorem okq17x0f0 : (covered 17 dirs17 (0, 1, 3) (1, 0, 0) (0, 1, 1) q17x0f0 |||
  (sunMask% [
      "2z96/401004z332/4z412/2z546/2z11/8z171/22000001z674/8z109/88z10/4z273/801z56/4",
      "z58/1z305/4z114/8z20/14z25/1z120/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
