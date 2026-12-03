/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.C27ResidualGenus520Member0Frames
public import LeanPool.Freely290.C27ResidualGenus520Member0Classes
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # C27 residual genus 520 member 0 q13 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 n genus
certificate.
-/
def c27ResidualGenus520Member0Q13N (i : Fin 15) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 3, 11], ![1, 10, 1], ![1, 2, 10], ![1, 11, 2], ![1, 10, 6],
          ![1, 3, 6], ![1, 4, 0], ![1, 9, 12], ![1, 0, 0], ![1, 0, 12], ![1, 4, 10],
          ![1, 9, 2], ![1, 11, 11], ![1, 2, 1]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 w genus
certificate.
-/
def c27ResidualGenus520Member0Q13W (i : Fin 34) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![12, 3, 1],
          ![12, 3, 1], ![6, 2, 4], ![6, 2, 4], ![11, 1, 9], ![11, 1, 9], ![9, 2, 5],
          ![9, 2, 5], ![11, 6, 2], ![11, 6, 2], ![5, 1, 12], ![5, 1, 12], ![4, 4, 9],
          ![4, 4, 9], ![10, 0, 6], ![10, 0, 6], ![6, 12, 11], ![6, 12, 11], ![6, 9, 4],
          ![6, 9, 4], ![9, 9, 10], ![9, 9, 10], ![3, 11, 6], ![3, 11, 6], ![3, 12, 8],
          ![3, 12, 8], ![2, 4, 1], ![2, 4, 1]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 labels genus
certificate.
-/
def c27ResidualGenus520Member0Q13Labels (j : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 8, 7, 11, 12, 12, 11, 5, 6, 4,
          3, 9, 10, 13, 14, 14, 13] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 kind genus
certificate.
-/
def c27ResidualGenus520Member0Q13Kind (i : Fin 34) : Fin 15 :=
  ⟨c27ResidualGenus520Member0Q13Labels i.val % 15, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 cols genus
certificate.
-/
def c27ResidualGenus520Member0Q13Cols (i : Fin 15) : ℕ :=
  (#[0x3f, 0x240, 0x180, 0x8000400, 0x4000800, 0x1001000, 0x2002000, 0x84000, 0x48000,
          0x10010000, 0x20020000, 0x900000, 0x600000, 0x240000000, 0x180000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 k genus
certificate.
-/
def c27ResidualGenus520Member0Q13K :
    GroupedFrameKernels 13 15 c27ResidualGenus520Member0Frames
    where
  normal := c27ResidualGenus520Member0Q13N
  weight := c27ResidualGenus520Member0Q13W
  kind := c27ResidualGenus520Member0Q13Kind
  column := c27ResidualGenus520Member0Q13Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 val genus
certificate.
-/
def c27ResidualGenus520Member0Q13Val (i : Fin 106) : ℕ :=
  (#[0x0, 0x1bf, 0x27f, 0x3ff, 0x4803f, 0x481bf, 0x4827f, 0x8403f, 0x841bf, 0x8427f,
          0xcc03f, 0x60003f, 0x6001bf, 0x60027f, 0x64803f, 0x68403f, 0x90003f, 0x9001bf,
          0x90027f, 0x94803f, 0x98403f, 0xf0003f, 0x100103f, 0x10011bf, 0x100127f,
          0x104903f, 0x108503f, 0x160103f, 0x190103f, 0x200203f, 0x20021bf, 0x200227f,
          0x204a03f, 0x208603f, 0x260203f, 0x290203f, 0x300303f, 0x400083f, 0x40009bf,
          0x4000a7f, 0x404883f, 0x408483f, 0x460083f, 0x490083f, 0x500183f, 0x600283f,
          0x800043f, 0x80005bf, 0x800067f, 0x804843f, 0x808443f, 0x860043f, 0x890043f,
          0x900143f, 0xa00243f, 0xc000c3f, 0x1001003f, 0x100101bf, 0x1001027f, 0x1005803f,
          0x1009403f, 0x1061003f, 0x1091003f, 0x1101103f, 0x1201203f, 0x1401083f,
          0x1801043f, 0x2002003f, 0x200201bf, 0x2002027f, 0x2006803f, 0x200a403f,
          0x2062003f, 0x2092003f, 0x2102103f, 0x2202203f, 0x2402083f, 0x2802043f,
          0x3003003f, 0x18000003f, 0x1800001bf, 0x18000027f, 0x18004803f, 0x18008403f,
          0x18060003f, 0x18090003f, 0x18100103f, 0x18200203f, 0x18400083f, 0x18800043f,
          0x19001003f, 0x1a002003f, 0x24000003f, 0x2400001bf, 0x24000027f, 0x24004803f,
          0x24008403f, 0x24060003f, 0x24090003f, 0x24100103f, 0x24200203f, 0x24400083f,
          0x24800043f, 0x25001003f, 0x26002003f, 0x3c000003f] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 active genus
certificate.
-/
def c27ResidualGenus520Member0Q13Active (i : Fin 106) : List (Fin 15) :=
  (#[[], [0, 2], [0, 1], [0, 1, 2], [0, 8], [0, 2, 8], [0, 1, 8], [0, 7], [0, 2, 7],
          [0, 1, 7], [0, 7, 8], [0, 12], [0, 2, 12], [0, 1, 12], [0, 8, 12], [0, 7, 12],
          [0, 11], [0, 2, 11], [0, 1, 11], [0, 8, 11], [0, 7, 11], [0, 11, 12], [0, 5],
          [0, 2, 5], [0, 1, 5], [0, 5, 8], [0, 5, 7], [0, 5, 12], [0, 5, 11], [0, 6],
          [0, 2, 6], [0, 1, 6], [0, 6, 8], [0, 6, 7], [0, 6, 12], [0, 6, 11], [0, 5, 6],
          [0, 4], [0, 2, 4], [0, 1, 4], [0, 4, 8], [0, 4, 7], [0, 4, 12], [0, 4, 11],
          [0, 4, 5], [0, 4, 6], [0, 3], [0, 2, 3], [0, 1, 3], [0, 3, 8], [0, 3, 7],
          [0, 3, 12], [0, 3, 11], [0, 3, 5], [0, 3, 6], [0, 3, 4], [0, 9], [0, 2, 9],
          [0, 1, 9], [0, 8, 9], [0, 7, 9], [0, 9, 12], [0, 9, 11], [0, 5, 9], [0, 6, 9],
          [0, 4, 9], [0, 3, 9], [0, 10], [0, 2, 10], [0, 1, 10], [0, 8, 10], [0, 7, 10],
          [0, 10, 12], [0, 10, 11], [0, 5, 10], [0, 6, 10], [0, 4, 10], [0, 3, 10],
          [0, 9, 10], [0, 14], [0, 2, 14], [0, 1, 14], [0, 8, 14], [0, 7, 14],
          [0, 12, 14], [0, 11, 14], [0, 5, 14], [0, 6, 14], [0, 4, 14], [0, 3, 14],
          [0, 9, 14], [0, 10, 14], [0, 13], [0, 2, 13], [0, 1, 13], [0, 8, 13],
          [0, 7, 13], [0, 12, 13], [0, 11, 13], [0, 5, 13], [0, 6, 13], [0, 4, 13],
          [0, 3, 13], [0, 9, 13], [0, 10, 13], [0, 13, 14]] :
        Array (List (Fin 15))).getD
    i.val []

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 m genus
certificate.
-/
def c27ResidualGenus520Member0Q13M : GroupedKernelMasks c27ResidualGenus520Member0Q13K 106
    where
  mask := c27ResidualGenus520Member0Q13Val
  active := c27ResidualGenus520Member0Q13Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 words genus
certificate.
-/
def c27ResidualGenus520Member0Q13Words (j : ℕ) : ℕ :=
  (#[19588446263321379749079384860025261879567967635342610297786349462272,
          1123879612650416201371114048884247564653007698828498683053064192049,
          7411179085538255837093587547249477668312435152327033865961472,
          213622327791337405714259162547962553819048866767651652168253494,
          1169886989591067114007666067449030205803762678870795714761556065,
          4311662995573116517457150159696432184761000137779] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 at genus
certificate.
-/
def c27ResidualGenus520Member0Q13At (n : ℕ) : Fin 106 :=
  ⟨(((c27ResidualGenus520Member0Q13Words (n / 32)) >>> (7 * (n % 32))) % 128) % 106,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 13 id genus
certificate.
-/
def c27ResidualGenus520Member0Q13Id : SplitPrimeChart 13 → Fin 106
  | .inl (a, b) => c27ResidualGenus520Member0Q13At (13 * a.val + b.val)
  | .inr (.inl z) => c27ResidualGenus520Member0Q13At (169 + z.val)
  | .inr (.inr b) => c27ResidualGenus520Member0Q13At (if b then 182 else 183)

end Freely290
