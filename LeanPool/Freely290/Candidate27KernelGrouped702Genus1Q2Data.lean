/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped702Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped702Genus1Frames
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Candidate 27 kernel grouped 702 genus 1 q2 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 n genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2N (i : Fin 4) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 0]] : Array (Fin 3 → ℤ)).getD i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 w genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2W (i : Fin 36) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 1, 1], ![1, 1, 1], ![0, 0, 0], ![0, 0, 0], ![1, 1, 1], ![0, 0, 0],
          ![0, 0, 0], ![0, 1, 1], ![0, 0, 0], ![1, 1, 1], ![0, 1, 0], ![0, 1, 1],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 1, 1], ![0, 1, 1],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 1, 0], ![1, 1, 1],
          ![0, 1, 1], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![1, 1, 1]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 labels
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q2Labels (j : ℕ) : ℕ :=
  (#[0, 1, 2, 0, 0, 3, 0, 0, 2, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0,
          3, 2, 3, 3, 0, 2, 0, 3] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 kind
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q2Kind (i : Fin 36) : Fin 4 :=
  ⟨candidate27KernelGrouped702Genus1Q2Labels i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 cols
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q2Cols (i : Fin 4) : ℕ :=
  (#[0x50e7fe2d9, 0x2, 0x220000104, 0x8d1801c20] : Array (ℕ)).getD i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 k genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2K :
    GroupedFrameKernels 2 4 candidate27KernelGrouped702Genus1Frames
    where
  normal := candidate27KernelGrouped702Genus1Q2N
  weight := candidate27KernelGrouped702Genus1Q2W
  kind := candidate27KernelGrouped702Genus1Q2Kind
  column := candidate27KernelGrouped702Genus1Q2Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 val genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2Val (i : Fin 4) : ℕ :=
  (#[0x0, 0x50e7fe2db, 0x72e7fe3dd, 0xddffffef9] : Array (ℕ)).getD i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 active
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q2Active (i : Fin 4) : List (Fin 4) :=
  (#[[], [0, 1], [0, 2], [0, 3]] : Array (List (Fin 4))).getD i.val []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 m genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2M :
    GroupedKernelMasks candidate27KernelGrouped702Genus1Q2K 4
    where
  mask := candidate27KernelGrouped702Genus1Q2Val
  active := candidate27KernelGrouped702Genus1Q2Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 words
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q2Words (j : ℕ) : ℕ :=
  (#[23135] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 at genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2At (n : ℕ) : Fin 4 :=
  ⟨(((candidate27KernelGrouped702Genus1Q2Words (n / 32)) >>> (2 * (n % 32))) % 4) % 4,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 2 id genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q2Id : SplitPrimeChart 2 → Fin 4
  | .inl (a, b) => candidate27KernelGrouped702Genus1Q2At (2 * a.val + b.val)
  | .inr (.inl z) => candidate27KernelGrouped702Genus1Q2At (4 + z.val)
  | .inr (.inr b) => candidate27KernelGrouped702Genus1Q2At (if b then 6 else 7)

end Freely290
