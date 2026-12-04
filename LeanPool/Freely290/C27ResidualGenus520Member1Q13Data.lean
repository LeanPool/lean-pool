/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.C27ResidualGenus520Member1Frames
public import LeanPool.Freely290.C27ResidualGenus520Member1Classes
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # C27 residual genus 520 member 1 q13 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 n genus
certificate.
-/
def c27ResidualGenus520Member1Q13N (i : Fin 15) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 5, 3], ![1, 2, 11], ![1, 5, 8], ![0, 1, 1], ![1, 12, 11],
          ![1, 8, 3], ![1, 2, 6], ![1, 12, 12], ![1, 8, 2], ![0, 1, 10], ![1, 0, 6],
          ![1, 7, 8], ![1, 0, 2], ![1, 7, 12]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 w genus
certificate.
-/
def c27ResidualGenus520Member1Q13W (i : Fin 19) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![2, 0, 9], ![2, 0, 9],
          ![4, 8, 3], ![3, 11, 6], ![10, 9, 6], ![10, 9, 6], ![9, 9, 4], ![7, 7, 2],
          ![7, 7, 2], ![10, 7, 5], ![5, 5, 7], ![5, 5, 7], ![9, 12, 8], ![9, 12, 8]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 labels genus
certificate.
-/
def c27ResidualGenus520Member1Q13Labels (j : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 kind genus
certificate.
-/
def c27ResidualGenus520Member1Q13Kind (i : Fin 19) : Fin 15 :=
  ⟨c27ResidualGenus520Member1Q13Labels i.val % 15, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 cols genus
certificate.
-/
def c27ResidualGenus520Member1Q13Cols (i : Fin 15) : ℕ :=
  (#[0x1f, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000, 0x8000,
          0x10000, 0x20000, 0x40000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 k genus
certificate.
-/
def c27ResidualGenus520Member1Q13K :
    GroupedFrameKernels 13 15 c27ResidualGenus520Member1Frames
    where
  normal := c27ResidualGenus520Member1Q13N
  weight := c27ResidualGenus520Member1Q13W
  kind := c27ResidualGenus520Member1Q13Kind
  column := c27ResidualGenus520Member1Q13Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 val genus
certificate.
-/
def c27ResidualGenus520Member1Q13Val (i : Fin 106) : ℕ :=
  (#[0x0, 0x3f, 0x5f, 0x7f, 0x9f, 0xbf, 0xdf, 0x11f, 0x13f, 0x15f, 0x19f, 0x21f, 0x23f,
          0x25f, 0x29f, 0x31f, 0x41f, 0x43f, 0x45f, 0x49f, 0x51f, 0x61f, 0x81f, 0x83f,
          0x85f, 0x89f, 0x91f, 0xa1f, 0xc1f, 0x101f, 0x103f, 0x105f, 0x109f, 0x111f,
          0x121f, 0x141f, 0x181f, 0x201f, 0x203f, 0x205f, 0x209f, 0x211f, 0x221f, 0x241f,
          0x281f, 0x301f, 0x401f, 0x403f, 0x405f, 0x409f, 0x411f, 0x421f, 0x441f, 0x481f,
          0x501f, 0x601f, 0x801f, 0x803f, 0x805f, 0x809f, 0x811f, 0x821f, 0x841f, 0x881f,
          0x901f, 0xa01f, 0xc01f, 0x1001f, 0x1003f, 0x1005f, 0x1009f, 0x1011f, 0x1021f,
          0x1041f, 0x1081f, 0x1101f, 0x1201f, 0x1401f, 0x1801f, 0x2001f, 0x2003f, 0x2005f,
          0x2009f, 0x2011f, 0x2021f, 0x2041f, 0x2081f, 0x2101f, 0x2201f, 0x2401f, 0x2801f,
          0x3001f, 0x4001f, 0x4003f, 0x4005f, 0x4009f, 0x4011f, 0x4021f, 0x4041f, 0x4081f,
          0x4101f, 0x4201f, 0x4401f, 0x4801f, 0x5001f, 0x6001f] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 active genus
certificate.
-/
def c27ResidualGenus520Member1Q13Active (i : Fin 106) : List (Fin 15) :=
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
          [0, 8, 14], [0, 9, 14], [0, 10, 14], [0, 11, 14], [0, 12, 14], [0, 13, 14]] :
        Array (List (Fin 15))).getD
    i.val []

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 m genus
certificate.
-/
def c27ResidualGenus520Member1Q13M : GroupedKernelMasks c27ResidualGenus520Member1Q13K 106
    where
  mask := c27ResidualGenus520Member1Q13Val
  active := c27ResidualGenus520Member1Q13Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 words genus
certificate.
-/
def c27ResidualGenus520Member1Q13Words (j : ℕ) : ℕ :=
  (#[9900304213329283363704610939640284326870198150462389939789045428786,
          14622043485378407306873337119884578503890747191144672439180447449172,
          9268240442890805972416691336569979971800964133429633339235495838340,
          69111258561942284913585247056525313099620215703130198392244332928,
          105505124233868415121195638500122284456466396112972617226546852224,
          2928890676073584201731901193745462618910560108621] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 at genus
certificate.
-/
def c27ResidualGenus520Member1Q13At (n : ℕ) : Fin 106 :=
  ⟨(((c27ResidualGenus520Member1Q13Words (n / 32)) >>> (7 * (n % 32))) % 128) % 106,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 1 q 13 id genus
certificate.
-/
def c27ResidualGenus520Member1Q13Id : SplitPrimeChart 13 → Fin 106
  | .inl (a, b) => c27ResidualGenus520Member1Q13At (13 * a.val + b.val)
  | .inr (.inl z) => c27ResidualGenus520Member1Q13At (169 + z.val)
  | .inr (.inr b) => c27ResidualGenus520Member1Q13At (if b then 182 else 183)

end Freely290
