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

/-! # C27 residual genus 520 member 0 q5 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 n genus
certificate.
-/
def c27ResidualGenus520Member0Q5N (i : Fin 1) : Fin 3 → ℤ :=
  (#[![0, 0, 0]] : Array (Fin 3 → ℤ)).getD i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 w genus
certificate.
-/
def c27ResidualGenus520Member0Q5W (i : Fin 34) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 labels genus
certificate.
-/
def c27ResidualGenus520Member0Q5Labels (j : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 kind genus
certificate.
-/
def c27ResidualGenus520Member0Q5Kind (i : Fin 34) : Fin 1 :=
  ⟨c27ResidualGenus520Member0Q5Labels i.val % 1, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 cols genus
certificate.
-/
def c27ResidualGenus520Member0Q5Cols (i : Fin 1) : ℕ :=
  (#[0x3ffffffff] : Array (ℕ)).getD i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 k genus
certificate.
-/
def c27ResidualGenus520Member0Q5K :
    GroupedFrameKernels 5 1 c27ResidualGenus520Member0Frames
    where
  normal := c27ResidualGenus520Member0Q5N
  weight := c27ResidualGenus520Member0Q5W
  kind := c27ResidualGenus520Member0Q5Kind
  column := c27ResidualGenus520Member0Q5Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 val genus
certificate.
-/
def c27ResidualGenus520Member0Q5Val (i : Fin 2) : ℕ :=
  (#[0x0, 0x3ffffffff] : Array (ℕ)).getD i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 active genus
certificate.
-/
def c27ResidualGenus520Member0Q5Active (i : Fin 2) : List (Fin 1) :=
  (#[[], [0]] : Array (List (Fin 1))).getD i.val []

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 m genus
certificate.
-/
def c27ResidualGenus520Member0Q5M : GroupedKernelMasks c27ResidualGenus520Member0Q5K 2
    where
  mask := c27ResidualGenus520Member0Q5Val
  active := c27ResidualGenus520Member0Q5Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 words genus
certificate.
-/
def c27ResidualGenus520Member0Q5Words (j : ℕ) : ℕ :=
  (#[3691228871] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 at genus
certificate.
-/
def c27ResidualGenus520Member0Q5At (n : ℕ) : Fin 2 :=
  ⟨(((c27ResidualGenus520Member0Q5Words (n / 32)) >>> (1 * (n % 32))) % 2) % 2,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 5 id genus
certificate.
-/
def c27ResidualGenus520Member0Q5Id : SplitPrimeChart 5 → Fin 2
  | .inl (a, b) => c27ResidualGenus520Member0Q5At (5 * a.val + b.val)
  | .inr (.inl z) => c27ResidualGenus520Member0Q5At (25 + z.val)
  | .inr (.inr b) => c27ResidualGenus520Member0Q5At (if b then 30 else 31)

end Freely290
