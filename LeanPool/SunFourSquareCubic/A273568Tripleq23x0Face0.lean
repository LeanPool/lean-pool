/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x0f0` for the tripleq23x0face0 case. -/
noncomputable def q23x0f0 : Tree :=
  (.split [] (.split [o23x0, o23x1, o23x2, o23x3, o23x4, o23x5, o23x6, o23x7, o23x8, o23x9,
    o23x10, o23x11, o23x12, o23x13, o23x14, o23x15, o23x16, o23x17, o23x18, o23x19, o23x20,
    o23x21, o23x22, o23x23, o23x24, o23x25, o23x26, o23x27, o23x28, o23x29, o23x30] (.leaf
    [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x31])
 (.leaf [o23x31]))
 (.split [o23x32, o23x33, o23x34, o23x5, o23x35, o23x9, o23x36, o23x37, o23x38, o23x39, o23x40,
   o23x41, o23x10, o23x42, o23x43, o23x44, o23x45, o23x46, o23x47, o23x48, o23x49, o23x50,
   o23x51, o23x52, o23x53, o23x54, o23x55, o23x56, o23x57, o23x58, o23x59, o23x60, o23x61,
   o23x62, o23x63, o23x64, o23x65, o23x66, o23x67, o23x68, o23x69, o23x70, o23x71, o23x72,
   o23x73, o23x74, o23x75, o23x76, o23x77] (.split [o23x78, o23x79, o23x80, o23x81, o23x82,
   o23x83, o23x84, o23x85, o23x86, o23x87, o23x88, o23x89, o23x90, o23x91, o23x92, o23x93,
   o23x94, o23x95, o23x96, o23x97, o23x98, o23x99, o23x100, o23x101, o23x102, o23x103, o23x104,
   o23x105, o23x106, o23x107, o23x108, o23x109, o23x110, o23x111, o23x112, o23x113, o23x114,
   o23x115, o23x116, o23x117, o23x118, o23x119, o23x120, o23x121, o23x122, o23x123, o23x124,
   o23x125] (.leaf [o23x31])
 (.split [o23x126, o23x127, o23x128, o23x129, o23x130, o23x131, o23x132, o23x133, o23x134,
   o23x135, o23x136, o23x137, o23x138, o23x139, o23x140, o23x141, o23x142, o23x143, o23x144,
   o23x145, o23x146, o23x147] (.leaf [o23x31])
 (.leaf [o23x148,o23x149,o23x150,o23x151,o23x152])
 (.leaf [o23x4,o23x149,o23x150,o23x151,o23x153,o23x154])
 (.leaf [o23x31]))
 (.split [o23x1, o23x155, o23x4, o23x156, o23x128, o23x129, o23x130, o23x157, o23x131, o23x132,
   o23x133, o23x135, o23x136, o23x158, o23x138, o23x159, o23x151, o23x160, o23x161, o23x144,
   o23x162, o23x163, o23x154, o23x164, o23x165] (.leaf [o23x148, o23x166, o23x139])
 (.leaf [o23x140,o23x141,o23x142,o23x153,o23x167,o23x145])
 (.leaf [o23x168,o23x169,o23x170,o23x171])
 (.leaf [o23x148,o23x139,o23x140,o23x141,o23x142,o23x145]))
 (.leaf [o23x31]))
 (.split [o23x79, o23x126, o23x172, o23x127, o23x173, o23x128, o23x129, o23x174, o23x82, o23x131,
   o23x132, o23x134, o23x84, o23x149, o23x87, o23x88, o23x90, o23x91, o23x136, o23x137, o23x150,
   o23x93, o23x138, o23x140, o23x141, o23x96, o23x98, o23x175, o23x176, o23x177, o23x100,
   o23x142, o23x178, o23x179, o23x180, o23x181, o23x143, o23x110, o23x182, o23x114, o23x183,
   o23x153, o23x117, o23x118, o23x145, o23x184, o23x185, o23x122, o23x186, o23x123, o23x187,
   o23x188, o23x189, o23x190] (.split [o23x80, o23x133, o23x85, o23x92, o23x191, o23x192,
   o23x193, o23x103, o23x194, o23x195, o23x111, o23x21, o23x196, o23x119, o23x197, o23x147]
   (.leaf [o23x78, o23x81, o23x135, o23x198, o23x151, o23x121, o23x152])
 (.leaf [o23x199,o23x200,o23x201,o23x202,o23x198,o23x151,o23x152])
 (.leaf [o23x135,o23x11,o23x151,o23x203])
 (.leaf [o23x200,o23x201,o23x89,o23x202,o23x198,o23x113,o23x152]))
 (.split [o23x199, o23x80, o23x200, o23x204, o23x201, o23x192, o23x193, o23x198, o23x205,
   o23x206, o23x195] (.leaf [o23x85, o23x92, o23x119, o23x152])
 (.leaf [o23x207,o23x208,o23x209])
 (.leaf [o23x85,o23x92])
 (.leaf [o23x207,o23x208,o23x119]))
 (.split [o23x133, o23x85, o23x135, o23x92, o23x11, o23x192, o23x193, o23x210, o23x151, o23x111,
   o23x21, o23x196, o23x197] (.leaf [o23x211, o23x199, o23x80])
 (.leaf [o23x211,o23x199,o23x205,o23x212])
 (.leaf [o23x211,o23x199,o23x168,o23x130,o23x157,o23x212])
 (.leaf [o23x199,o23x80,o23x200,o23x201,o23x198]))
 (.split [o23x199, o23x80, o23x200, o23x213, o23x7, o23x85, o23x202, o23x192, o23x193, o23x214,
   o23x198, o23x152] (.leaf [o23x215])
 (.leaf [])
 (.leaf [])
 (.leaf [o23x215,o23x216])))
 (.split [o23x79, o23x80, o23x173, o23x128, o23x129, o23x130, o23x174, o23x131, o23x217, o23x132,
   o23x133, o23x85, o23x135, o23x87, o23x88, o23x91, o23x11, o23x191, o23x12, o23x136, o23x138,
   o23x140, o23x96, o23x177, o23x100, o23x178, o23x210, o23x104, o23x218, o23x179, o23x151,
   o23x219, o23x220, o23x221, o23x222, o23x223, o23x143, o23x110, o23x182, o23x111, o23x21,
   o23x114, o23x203, o23x117, o23x196, o23x118, o23x224, o23x225, o23x186, o23x123, o23x226,
   o23x227, o23x165, o23x190, o23x228, o23x125, o23x229] (.split [o23x211, o23x78, o23x168,
   o23x81, o23x169, o23x4, o23x98, o23x99, o23x120, o23x230, o23x231] (.leaf [o23x176])
 (.leaf [o23x126])
 (.leaf [o23x176])
 (.leaf [o23x126]))
 (.split [o23x211, o23x126, o23x168, o23x172, o23x157, o23x84, o23x149, o23x141, o23x120] (.leaf
   [o23x78, o23x81, o23x169])
 (.leaf [o23x169])
 (.leaf [o23x169])
 (.leaf [o23x134,o23x103,o23x181,o23x187]))
 (.split [o23x211,o23x78,o23x126,o23x168,o23x81,o23x169] (.leaf [o23x164])
 (.leaf [o23x164])
 (.leaf [o23x164])
 (.leaf [o23x120]))
 (.split [o23x78, o23x126, o23x81, o23x134, o23x84, o23x149, o23x232, o23x193, o23x141, o23x98,
   o23x176, o23x99, o23x180, o23x113, o23x153, o23x145, o23x146] (.leaf [o23x168, o23x4, o23x157,
   o23x119, o23x147])
 (.leaf [o23x211,o23x157])
 (.leaf [o23x211,o23x168,o23x169])
 (.leaf [o23x119,o23x147])))
 (.split [o23x215, o23x80, o23x127, o23x128, o23x7, o23x131, o23x132, o23x134, o23x84, o23x85,
   o23x233, o23x86, o23x89, o23x90, o23x191, o23x136, o23x137, o23x93, o23x192, o23x139, o23x94,
   o23x140, o23x141, o23x234, o23x97, o23x98, o23x177, o23x100, o23x214, o23x198, o23x235,
   o23x236, o23x114, o23x144, o23x237, o23x167, o23x117, o23x185, o23x197, o23x122, o23x152,
   o23x238, o23x188, o23x124, o23x239, o23x147, o23x240] (.leaf [o23x31])
 (.split [o23x241, o23x242, o23x129, o23x213, o23x149, o23x87, o23x243, o23x150, o23x138,
   o23x178, o23x118] (.leaf [o23x31])
 (.leaf [o23x199])
 (.leaf [o23x200,o23x96,o23x189])
 (.leaf [o23x200,o23x96,o23x244]))
 (.leaf [o23x31])
 (.leaf [o23x31])))
 (.split [o23x1, o23x245, o23x4, o23x130, o23x157, o23x246, o23x83, o23x85, o23x86, o23x135,
   o23x87, o23x88, o23x41, o23x247, o23x248, o23x12, o23x96, o23x102, o23x18, o23x249, o23x250,
   o23x251, o23x107, o23x20, o23x109, o23x252, o23x253, o23x254, o23x255, o23x113, o23x256,
   o23x144, o23x183, o23x203, o23x117, o23x118, o23x257, o23x57, o23x121, o23x59, o23x63, o23x65,
   o23x164, o23x228, o23x258, o23x259, o23x231, o23x260, o23x261, o23x262] (.leaf [o23x31])
 (.split [o23x211, o23x78, o23x168, o23x33, o23x169, o23x129, o23x34, o23x5, o23x170, o23x263,
   o23x37, o23x264, o23x136, o23x43, o23x265, o23x266, o23x267, o23x222, o23x110, o23x182,
   o23x224, o23x225, o23x61, o23x226, o23x268, o23x230, o23x125, o23x75] (.split [o23x2, o23x269,
   o23x270, o23x158, o23x101] (.leaf [o23x271, o23x155])
 (.leaf [o23x271,o23x70,o23x272])
 (.leaf [o23x271,o23x273,o23x274,o23x272])
 (.leaf [o23x155,o23x13]))
 (.split [o23x174, o23x193, o23x140, o23x176, o23x275, o23x221, o23x143, o23x58, o23x62, o23x272]
   (.leaf [o23x271, o23x99])
 (.leaf [o23x271,o23x172])
 (.leaf [o23x271,o23x276])
 (.leaf [o23x99]))
 (.split [o23x271,o23x269,o23x273,o23x140,o23x277,o23x274,o23x276,o23x272] (.leaf [])
 (.leaf [o23x278])
 (.leaf [o23x278])
 (.leaf [o23x2]))
 (.split [o23x273,o23x13,o23x99,o23x100,o23x101,o23x62,o23x70] (.leaf [o23x2])
 (.leaf [o23x176,o23x177,o23x143])
 (.leaf [o23x2,o23x272])
 (.leaf [o23x155,o23x143])))
 (.split [o23x211, o23x168, o23x271, o23x269, o23x169, o23x270, o23x34, o23x170, o23x279,
   o23x263, o23x280, o23x264, o23x11, o23x281, o23x282, o23x158, o23x43, o23x283, o23x140,
   o23x277, o23x265, o23x101, o23x274, o23x284, o23x285, o23x225, o23x286, o23x171, o23x287,
   o23x125, o23x288, o23x289] (.leaf [o23x31])
 (.split [o23x278,o23x290,o23x110,o23x291,o23x272] (.leaf [o23x78,o23x127,o23x292,o23x268])
 (.leaf [o23x33])
 (.leaf [o23x127,o23x293,o23x294])
 (.leaf [o23x33]))
 (.leaf [o23x31])
 (.split [o23x78,o23x2,o23x5,o23x268] (.leaf [o23x31])
 (.leaf [o23x33,o23x272])
 (.leaf [o23x31])
 (.leaf [o23x155,o23x295])))
 (.split [o23x78, o23x2, o23x296, o23x155, o23x34, o23x5, o23x279, o23x7, o23x297, o23x84,
   o23x36, o23x37, o23x13, o23x158, o23x43, o23x95, o23x99, o23x101, o23x151, o23x298, o23x48,
   o23x51, o23x299, o23x123, o23x124, o23x268, o23x75] (.split [o23x0, o23x148, o23x166, o23x14,
   o23x300] (.leaf [o23x31])
 (.leaf [o23x301,o23x108,o23x110,o23x225])
 (.leaf [o23x31])
 (.leaf [o23x6]))
 (.split [o23x33, o23x169, o23x156, o23x138, o23x301, o23x110, o23x50, o23x224, o23x225] (.leaf
   [o23x0, o23x148, o23x302])
 (.leaf [o23x211,o23x168])
 (.leaf [o23x211,o23x168])
 (.leaf [o23x148,o23x302]))
 (.split [o23x211,o23x168,o23x169,o23x295,o23x110,o23x224] (.leaf [o23x0])
 (.leaf [])
 (.leaf [o23x0])
 (.leaf [o23x0]))
 (.split [o23x0,o23x148,o23x17,o23x100,o23x301,o23x108] (.leaf [o23x31])
 (.leaf [o23x166,o23x93])
 (.leaf [o23x166,o23x110,o23x225])
 (.leaf [o23x31]))))
 (.leaf [o23x31]))
theorem okq23x0f0 : (covered 23 dirs23 (0, 1, 3) (1, 0, 0) (0, 1, 1) q23x0f0 |||
  (sunMask% [
      "80088z25/1z114/84z582/8z145/4z349/2z93/48z50/8z85/4z72/1z116/2z45/2z40/2001z60",
      "/200048000000009z41/8z23/2001z19/5z21/1z14/1z16/1040004z586/8z70/4z66/8z28/4z4",
      "6/2z61/8z72/42z14/2z684/4z86/12z13/8z53/1002z136/32z26/4z15/4002z19/1248z11/9z",
      "251/18z14/2z1284/130100000000080000000008z66/4z398/202z19/2z24/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
