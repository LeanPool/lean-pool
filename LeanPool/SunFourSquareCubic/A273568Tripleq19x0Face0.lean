/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x0f0` for the tripleq19x0face0 case. -/
noncomputable def q19x0f0 : Tree :=
  (.split [] (.split [o19x0, o19x1, o19x2, o19x3, o19x4, o19x5, o19x6, o19x7, o19x8, o19x9,
    o19x10, o19x11, o19x12, o19x13, o19x14, o19x15, o19x16, o19x17, o19x18, o19x19, o19x20,
    o19x21, o19x22, o19x23, o19x24] (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25])
 (.leaf [o19x25]))
 (.split [o19x26, o19x27, o19x28, o19x29, o19x4, o19x30, o19x31, o19x32, o19x33, o19x34, o19x35,
   o19x36, o19x37, o19x38, o19x39, o19x40, o19x41, o19x42, o19x43, o19x44, o19x45, o19x46,
   o19x47, o19x16, o19x48, o19x49, o19x50, o19x51, o19x52, o19x53, o19x54, o19x55, o19x20,
   o19x56, o19x57, o19x58, o19x59, o19x60, o19x61, o19x62, o19x63, o19x64, o19x65, o19x66]
   (.split [o19x67, o19x68, o19x69, o19x70, o19x71, o19x72, o19x73, o19x74, o19x75, o19x76,
   o19x77, o19x78, o19x79, o19x80, o19x81, o19x82, o19x83, o19x84, o19x85, o19x86, o19x87,
   o19x22, o19x88, o19x89] (.leaf [o19x25])
 (.split [o19x90, o19x91, o19x92, o19x93, o19x94, o19x95, o19x9, o19x96, o19x97, o19x98, o19x99,
   o19x100, o19x101, o19x102, o19x103, o19x104, o19x105] (.leaf [o19x25])
 (.leaf [o19x106,o19x107,o19x108,o19x109,o19x110])
 (.leaf [o19x111,o19x107,o19x112,o19x113,o19x17,o19x109])
 (.leaf [o19x25]))
 (.split [o19x1, o19x111, o19x91, o19x107, o19x93, o19x94, o19x112, o19x9, o19x99, o19x114,
   o19x17, o19x101, o19x102, o19x109, o19x115, o19x105] (.leaf [o19x106, o19x116, o19x117,
   o19x118, o19x14, o19x119, o19x120])
 (.leaf [o19x121,o19x122,o19x95,o19x123,o19x103,o19x124])
 (.leaf [o19x125,o19x122,o19x118,o19x123])
 (.leaf [o19x106,o19x92,o19x95,o19x116,o19x126]))
 (.leaf [o19x25]))
 (.split [o19x68, o19x90, o19x127, o19x128, o19x121, o19x71, o19x92, o19x93, o19x129, o19x74,
   o19x95, o19x75, o19x78, o19x130, o19x131, o19x132, o19x133, o19x9, o19x96, o19x97, o19x134,
   o19x135, o19x136, o19x137, o19x138, o19x102, o19x109, o19x139, o19x140, o19x103, o19x88,
   o19x104, o19x141, o19x142, o19x143, o19x144, o19x105, o19x145] (.split [o19x69, o19x107,
   o19x108, o19x146, o19x147, o19x81, o19x99, o19x148, o19x149] (.leaf [o19x67, o19x70, o19x87])
 (.leaf [o19x150,o19x151])
 (.leaf [])
 (.leaf [o19x151]))
 (.split [o19x150,o19x69,o19x151,o19x108,o19x81,o19x152] (.leaf [])
 (.leaf [o19x153])
 (.leaf [o19x153])
 (.leaf [o19x153]))
 (.split [o19x107,o19x154,o19x81,o19x155,o19x152] (.leaf [o19x156,o19x150,o19x147])
 (.leaf [o19x156,o19x150,o19x157])
 (.leaf [o19x156,o19x150,o19x125,o19x112])
 (.leaf [o19x150,o19x69,o19x151,o19x108]))
 (.split [o19x150,o19x69,o19x151,o19x108,o19x146] (.leaf [o19x158])
 (.leaf [o19x14])
 (.leaf [o19x81])
 (.leaf [o19x158])))
 (.split [o19x68, o19x69, o19x91, o19x121, o19x107, o19x71, o19x93, o19x74, o19x75, o19x77,
   o19x147, o19x9, o19x81, o19x113, o19x136, o19x159, o19x138, o19x86, o19x102, o19x109, o19x139,
   o19x140, o19x88, o19x124, o19x141, o19x142, o19x160, o19x105] (.split [o19x156, o19x67,
   o19x125, o19x70, o19x73, o19x112, o19x78, o19x114, o19x161, o19x123, o19x87, o19x89] (.leaf
   [o19x111, o19x118, o19x115, o19x145])
 (.leaf [o19x90,o19x97,o19x135,o19x103,o19x157])
 (.leaf [o19x118,o19x103,o19x145])
 (.leaf [o19x90,o19x135,o19x103]))
 (.split [o19x156, o19x90, o19x125, o19x127, o19x73, o19x112, o19x78, o19x130, o19x131, o19x133,
   o19x97, o19x152, o19x103, o19x157, o19x145] (.leaf [o19x67])
 (.leaf [o19x132])
 (.leaf [])
 (.leaf [o19x92,o19x132]))
 (.split [o19x156, o19x67, o19x90, o19x125, o19x70, o19x73, o19x112, o19x135, o19x114, o19x123,
   o19x103, o19x157] (.leaf [o19x78, o19x118])
 (.leaf [o19x78,o19x97])
 (.leaf [o19x118,o19x162])
 (.leaf [o19x78,o19x97]))
 (.split [o19x67, o19x90, o19x70, o19x73, o19x95, o19x78, o19x97, o19x134, o19x135, o19x103,
   o19x22, o19x110] (.leaf [o19x125, o19x92, o19x112, o19x17, o19x87, o19x89])
 (.leaf [o19x156,o19x127,o19x92,o19x112])
 (.leaf [o19x156,o19x125,o19x112,o19x123,o19x87])
 (.leaf [o19x92,o19x76,o19x87,o19x145])))
 (.split [o19x158, o19x69, o19x163, o19x92, o19x93, o19x74, o19x95, o19x108, o19x6, o19x76,
   o19x78, o19x130, o19x164, o19x165, o19x133, o19x166, o19x167, o19x96, o19x98, o19x135,
   o19x168, o19x103, o19x88, o19x104, o19x169, o19x149, o19x170, o19x105] (.leaf [o19x25])
 (.split [o19x171,o19x172,o19x128,o19x173,o19x75,o19x174,o19x175,o19x176,o19x145] (.leaf [o19x25])
 (.leaf [o19x150])
 (.leaf [o19x151,o19x127,o19x177])
 (.leaf [o19x151,o19x178,o19x179,o19x180,o19x177]))
 (.leaf [o19x25])
 (.leaf [o19x25])))
 (.split [o19x1, o19x181, o19x91, o19x73, o19x182, o19x122, o19x183, o19x75, o19x184, o19x77,
   o19x185, o19x9, o19x33, o19x117, o19x34, o19x81, o19x186, o19x187, o19x188, o19x99, o19x114,
   o19x12, o19x189, o19x190, o19x191, o19x17, o19x192, o19x49, o19x102, o19x139, o19x20, o19x88,
   o19x193, o19x194, o19x195, o19x196] (.leaf [o19x25])
 (.split [o19x156, o19x67, o19x125, o19x28, o19x107, o19x29, o19x71, o19x197, o19x31, o19x198,
   o19x112, o19x199, o19x200, o19x201, o19x202, o19x203, o19x118, o19x161, o19x123, o19x162,
   o19x65, o19x66, o19x160, o19x145] (.split [o19x2, o19x204, o19x205, o19x87, o19x59] (.leaf
   [o19x206, o19x111])
 (.leaf [o19x206])
 (.leaf [o19x206,o19x207])
 (.leaf [o19x111,o19x22,o19x89]))
 (.split [o19x121,o19x4,o19x208,o19x209,o19x157,o19x64] (.leaf [o19x206])
 (.leaf [o19x210,o19x206,o19x127])
 (.leaf [o19x210,o19x206,o19x211])
 (.leaf [o19x78,o19x58]))
 (.split [o19x206,o19x212,o19x4,o19x208,o19x205,o19x211] (.leaf [o19x115,o19x213])
 (.leaf [o19x210])
 (.leaf [o19x210,o19x214])
 (.leaf [o19x2]))
 (.split [o19x94, o19x78, o19x208, o19x209, o19x87, o19x64, o19x115] (.leaf [o19x2, o19x111,
   o19x205, o19x89])
 (.leaf [o19x89])
 (.leaf [o19x2,o19x205])
 (.leaf [o19x111,o19x89])))
 (.split [o19x156, o19x125, o19x206, o19x215, o19x107, o19x93, o19x207, o19x216, o19x31, o19x217,
   o19x218, o19x219, o19x214, o19x220, o19x221, o19x222, o19x223, o19x161, o19x123, o19x224,
   o19x225, o19x115, o19x213] (.leaf [o19x25])
 (.split [o19x210,o19x28,o19x71,o19x197,o19x226] (.leaf [o19x67,o19x227])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x67]))
 (.leaf [o19x25])
 (.split [o19x67,o19x2,o19x28,o19x71,o19x197,o19x227,o19x228] (.leaf [o19x25])
 (.leaf [o19x111])
 (.leaf [o19x25])
 (.leaf [o19x111])))
 (.split [o19x67, o19x2, o19x229, o19x111, o19x230, o19x3, o19x71, o19x78, o19x10, o19x231,
   o19x205, o19x14, o19x16, o19x209, o19x87, o19x22, o19x59, o19x89, o19x232] (.split [o19x0,
   o19x106, o19x107, o19x207, o19x13] (.leaf [o19x25])
 (.leaf [o19x76])
 (.leaf [o19x25])
 (.leaf [o19x76,o19x233]))
 (.split [o19x107,o19x197,o19x198,o19x74,o19x201,o19x123,o19x234,o19x65,o19x235] (.leaf [o19x106])
 (.leaf [o19x156,o19x125])
 (.leaf [o19x156,o19x125])
 (.leaf [o19x106,o19x94,o19x76]))
 (.leaf [o19x156,o19x125,o19x197,o19x198,o19x228,o19x123,o19x236])
 (.split [o19x0,o19x106,o19x76,o19x43] (.leaf [o19x25])
 (.leaf [o19x107,o19x198])
 (.leaf [o19x107,o19x198])
 (.leaf [o19x25]))))
 (.leaf [o19x25]))
theorem okq19x0f0 : (covered 19 dirs19 (0, 1, 3) (1, 0, 0) (0, 1, 1) q19x0f0 |||
  (sunMask% [
      "13z321/8z69/8z79/8z39/804z10/1z137/2z48/48z41/2z427/8z25/804z26/4z19/1z66/1z25",
      "/401z24/4z22/4z21/2z22/8z21/8z472/8z38/400000012z86/410000002z52/10800000002z3",
      "9/10000001z132/1z94/1z319/8z47/4z46/104z20/4z24/4z20/14008z270/8z82/8140000000",
      "028z130/8140040000020001140000100001z19/200000040040000004z29/210000000022004z",
      "43/8801z43/22a25410000005000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
