/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.DetFortySixCompactTransfer19Frames
public import LeanPool.Freely290.DetFortySixCompactTransfer19Classes
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Det forty six compact transfer 19 q19 data -/


@[expose] public section
namespace Freely290

/-- The det forty six compact transfer 19 q 19 n data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19N (i : Fin 21) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 3, 8], ![1, 3, 14], ![1, 16, 5], ![1, 16, 11], ![1, 12, 17],
          ![1, 12, 14], ![1, 7, 5], ![1, 7, 2], ![1, 18, 3], ![1, 18, 15], ![1, 8, 11],
          ![1, 8, 16], ![1, 11, 3], ![1, 11, 8], ![1, 1, 4], ![1, 1, 16], ![1, 13, 17],
          ![1, 13, 15], ![1, 6, 4], ![1, 6, 2]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The det forty six compact transfer 19 q 19 w data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19W (i : Fin 22) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![14, 7, 3], ![14, 7, 3], ![14, 7, 3], ![14, 7, 3],
          ![1, 7, 5], ![1, 7, 5], ![1, 7, 5], ![1, 7, 5], ![7, 18, 4], ![7, 18, 4],
          ![7, 11, 16], ![7, 11, 16], ![7, 11, 16], ![7, 11, 16], ![7, 18, 4],
          ![7, 18, 4], ![15, 17, 10], ![15, 17, 10], ![15, 17, 10], ![15, 17, 10]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The det forty six compact transfer 19 q 19 labels data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q19Labels (j : ℕ) : ℕ :=
  (#[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] :
        Array ℕ).getD
    j 0

/-- The indexed forms or coordinate frames used in det forty six compact transfer 19 q 19 kind. -/
def detFortySixCompactTransfer19Q19Kind (i : Fin 22) : Fin 21 :=
  ⟨detFortySixCompactTransfer19Q19Labels i.val % 21, Nat.mod_lt _ (by decide)⟩

/-- The det forty six compact transfer 19 q 19 cols data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q19Cols (i : Fin 21) : ℕ :=
  (#[0x3, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000,
          0x4000, 0x8000, 0x10000, 0x20000, 0x40000, 0x80000, 0x100000, 0x200000] :
        Array (ℕ)).getD
    i.val 0

/-- The det forty six compact transfer 19 q 19 k data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19K :
    GroupedFrameKernels 19 21 detFortySixCompactTransfer19Frames
    where
  normal := detFortySixCompactTransfer19Q19N
  weight := detFortySixCompactTransfer19Q19W
  kind := detFortySixCompactTransfer19Q19Kind
  column := detFortySixCompactTransfer19Q19Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The det forty six compact transfer 19 q 19 val data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q19Val (i : Fin 211) : ℕ :=
  (#[0x0, 0x7, 0xb, 0xf, 0x13, 0x17, 0x1b, 0x23, 0x27, 0x2b, 0x33, 0x43, 0x47, 0x4b, 0x53,
          0x63, 0x83, 0x87, 0x8b, 0x93, 0xa3, 0xc3, 0x103, 0x107, 0x10b, 0x113, 0x123,
          0x143, 0x183, 0x203, 0x207, 0x20b, 0x213, 0x223, 0x243, 0x283, 0x303, 0x403,
          0x407, 0x40b, 0x413, 0x423, 0x443, 0x483, 0x503, 0x603, 0x803, 0x807, 0x80b,
          0x813, 0x823, 0x843, 0x883, 0x903, 0xa03, 0xc03, 0x1003, 0x1007, 0x100b, 0x1013,
          0x1023, 0x1043, 0x1083, 0x1103, 0x1203, 0x1403, 0x1803, 0x2003, 0x2007, 0x200b,
          0x2013, 0x2023, 0x2043, 0x2083, 0x2103, 0x2203, 0x2403, 0x2803, 0x3003, 0x4003,
          0x4007, 0x400b, 0x4013, 0x4023, 0x4043, 0x4083, 0x4103, 0x4203, 0x4403, 0x4803,
          0x5003, 0x6003, 0x8003, 0x8007, 0x800b, 0x8013, 0x8023, 0x8043, 0x8083, 0x8103,
          0x8203, 0x8403, 0x8803, 0x9003, 0xa003, 0xc003, 0x10003, 0x10007, 0x1000b,
          0x10013, 0x10023, 0x10043, 0x10083, 0x10103, 0x10203, 0x10403, 0x10803, 0x11003,
          0x12003, 0x14003, 0x18003, 0x20003, 0x20007, 0x2000b, 0x20013, 0x20023, 0x20043,
          0x20083, 0x20103, 0x20203, 0x20403, 0x20803, 0x21003, 0x22003, 0x24003, 0x28003,
          0x30003, 0x40003, 0x40007, 0x4000b, 0x40013, 0x40023, 0x40043, 0x40083, 0x40103,
          0x40203, 0x40403, 0x40803, 0x41003, 0x42003, 0x44003, 0x48003, 0x50003, 0x60003,
          0x80003, 0x80007, 0x8000b, 0x80013, 0x80023, 0x80043, 0x80083, 0x80103, 0x80203,
          0x80403, 0x80803, 0x81003, 0x82003, 0x84003, 0x88003, 0x90003, 0xa0003, 0xc0003,
          0x100003, 0x100007, 0x10000b, 0x100013, 0x100023, 0x100043, 0x100083, 0x100103,
          0x100203, 0x100403, 0x100803, 0x101003, 0x102003, 0x104003, 0x108003, 0x110003,
          0x120003, 0x140003, 0x180003, 0x200003, 0x200007, 0x20000b, 0x200013, 0x200023,
          0x200043, 0x200083, 0x200103, 0x200203, 0x200403, 0x200803, 0x201003, 0x202003,
          0x204003, 0x208003, 0x210003, 0x220003, 0x240003, 0x280003, 0x300003] :
        Array (ℕ)).getD
    i.val 0

/-- The det forty six compact transfer 19 q 19 active data used in the quadratic-form certificates.
-/
def detFortySixCompactTransfer19Q19Active (i : Fin 211) : List (Fin 21) :=
  (#[[], [0, 1], [0, 2], [0, 1, 2], [0, 3], [0, 1, 3], [0, 2, 3], [0, 4], [0, 1, 4],
          [0, 2, 4], [0, 3, 4], [0, 5], [0, 1, 5], [0, 2, 5], [0, 3, 5], [0, 4, 5],
          [0, 6], [0, 1, 6], [0, 2, 6], [0, 3, 6], [0, 4, 6], [0, 5, 6], [0, 7],
          [0, 1, 7], [0, 2, 7], [0, 3, 7], [0, 4, 7], [0, 5, 7], [0, 6, 7], [0, 8],
          [0, 1, 8], [0, 2, 8], [0, 3, 8], [0, 4, 8], [0, 5, 8], [0, 6, 8], [0, 7, 8],
          [0, 9], [0, 1, 9], [0, 2, 9], [0, 3, 9], [0, 4, 9], [0, 5, 9], [0, 6, 9],
          [0, 7, 9], [0, 8, 9], [0, 10], [0, 1, 10], [0, 2, 10], [0, 3, 10], [0, 4, 10],
          [0, 5, 10], [0, 6, 10], [0, 7, 10], [0, 8, 10], [0, 9, 10], [0, 11], [0, 1, 11],
          [0, 2, 11], [0, 3, 11], [0, 4, 11], [0, 5, 11], [0, 6, 11], [0, 7, 11],
          [0, 8, 11], [0, 9, 11], [0, 10, 11], [0, 12], [0, 1, 12], [0, 2, 12],
          [0, 3, 12], [0, 4, 12], [0, 5, 12], [0, 6, 12], [0, 7, 12], [0, 8, 12],
          [0, 9, 12], [0, 10, 12], [0, 11, 12], [0, 13], [0, 1, 13], [0, 2, 13],
          [0, 3, 13], [0, 4, 13], [0, 5, 13], [0, 6, 13], [0, 7, 13], [0, 8, 13],
          [0, 9, 13], [0, 10, 13], [0, 11, 13], [0, 12, 13], [0, 14], [0, 1, 14],
          [0, 2, 14], [0, 3, 14], [0, 4, 14], [0, 5, 14], [0, 6, 14], [0, 7, 14],
          [0, 8, 14], [0, 9, 14], [0, 10, 14], [0, 11, 14], [0, 12, 14], [0, 13, 14],
          [0, 15], [0, 1, 15], [0, 2, 15], [0, 3, 15], [0, 4, 15], [0, 5, 15], [0, 6, 15],
          [0, 7, 15], [0, 8, 15], [0, 9, 15], [0, 10, 15], [0, 11, 15], [0, 12, 15],
          [0, 13, 15], [0, 14, 15], [0, 16], [0, 1, 16], [0, 2, 16], [0, 3, 16],
          [0, 4, 16], [0, 5, 16], [0, 6, 16], [0, 7, 16], [0, 8, 16], [0, 9, 16],
          [0, 10, 16], [0, 11, 16], [0, 12, 16], [0, 13, 16], [0, 14, 16], [0, 15, 16],
          [0, 17], [0, 1, 17], [0, 2, 17], [0, 3, 17], [0, 4, 17], [0, 5, 17], [0, 6, 17],
          [0, 7, 17], [0, 8, 17], [0, 9, 17], [0, 10, 17], [0, 11, 17], [0, 12, 17],
          [0, 13, 17], [0, 14, 17], [0, 15, 17], [0, 16, 17], [0, 18], [0, 1, 18],
          [0, 2, 18], [0, 3, 18], [0, 4, 18], [0, 5, 18], [0, 6, 18], [0, 7, 18],
          [0, 8, 18], [0, 9, 18], [0, 10, 18], [0, 11, 18], [0, 12, 18], [0, 13, 18],
          [0, 14, 18], [0, 15, 18], [0, 16, 18], [0, 17, 18], [0, 19], [0, 1, 19],
          [0, 2, 19], [0, 3, 19], [0, 4, 19], [0, 5, 19], [0, 6, 19], [0, 7, 19],
          [0, 8, 19], [0, 9, 19], [0, 10, 19], [0, 11, 19], [0, 12, 19], [0, 13, 19],
          [0, 14, 19], [0, 15, 19], [0, 16, 19], [0, 17, 19], [0, 18, 19], [0, 20],
          [0, 1, 20], [0, 2, 20], [0, 3, 20], [0, 4, 20], [0, 5, 20], [0, 6, 20],
          [0, 7, 20], [0, 8, 20], [0, 9, 20], [0, 10, 20], [0, 11, 20], [0, 12, 20],
          [0, 13, 20], [0, 14, 20], [0, 15, 20], [0, 16, 20], [0, 17, 20], [0, 18, 20],
          [0, 19, 20]] :
        Array (List (Fin 21))).getD
    i.val []

/-- The det forty six compact transfer 19 q 19 m data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19M :
    GroupedKernelMasks detFortySixCompactTransfer19Q19K 211
    where
  mask := detFortySixCompactTransfer19Q19Val
  active := detFortySixCompactTransfer19Q19Active
  covered := by decide +kernel

/-- The packed integer data used for det forty six compact transfer 19 q 19 words. -/
def detFortySixCompactTransfer19Q19Words (j : ℕ) : ℕ :=
  (#[2894782219816699313875893764035076911882846936340178377594670160019456,
          7323244113210481978983772428948862884608320246093491522478603179173,
          273093746635706290695146837630120335380576016877148470735403068320411491628,
          46136882272868229769588157216990434743059625648603543039416213477742147501643,
          964532924077024853480985679852240347120642252033229530485193468962449920,
          38899410113938824509756307712701512520623487391538292679194636952487828932368,
          87748693226697490497656102725766312171772426113243213895832079058224243818861,
          87297187299954512859424759698944183556221049871134883986278161362095907959693,
          89409531135420345156128114308028787610276960361080822876067199890963929563286,
          3425118852886032027352216114377696534633879914637171680434998865699223,
          5017001933302458056161812317142912831816743450318630946815280462909952,
          6901746681036533758799878212674270450005467328124332089692192424606258] :
        Array ℕ).getD
    j 0

/-- The det forty six compact transfer 19 q 19 at data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19At (n : ℕ) : Fin 211 :=
  ⟨(((detFortySixCompactTransfer19Q19Words (n / 32)) >>> (8 * (n % 32))) % 256) % 211,
    Nat.mod_lt _ (by decide)⟩

/-- The det forty six compact transfer 19 q 19 id data used in the quadratic-form certificates. -/
def detFortySixCompactTransfer19Q19Id : SplitPrimeChart 19 → Fin 211
  | .inl (a, b) => detFortySixCompactTransfer19Q19At (19 * a.val + b.val)
  | .inr (.inl z) => detFortySixCompactTransfer19Q19At (361 + z.val)
  | .inr (.inr b) => detFortySixCompactTransfer19Q19At (if b then 380 else 381)

end Freely290
