/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel parity grouped 048 genus 0 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor
16 classes index.
-/
def candidate27KernelParityGrouped048Genus0Factor16ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor
16 classes set 0.
-/
def candidate27KernelParityGrouped048Genus0Factor16ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor
16 classes set 1.
-/
def candidate27KernelParityGrouped048Genus0Factor16ClassesSet1 : List ℕ :=
  [32, 7, 276, 522, 1044, 2058, 275, 525, 1043, 2061, 793, 1561, 2329, 3097]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor
16 classes group.
-/
def candidate27KernelParityGrouped048Genus0Factor16ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped048Genus0Factor16ClassesSet0
  | 1 => candidate27KernelParityGrouped048Genus0Factor16ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor
16 classes.
-/
def candidate27KernelParityGrouped048Genus0Factor16Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped048Genus0Factor16ClassesGroup
    (candidate27KernelParityGrouped048Genus0Factor16ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 3
classes index.
-/
def candidate27KernelParityGrouped048Genus0Factor3ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 3
classes set 0.
-/
def candidate27KernelParityGrouped048Genus0Factor3ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 3
classes set 1.
-/
def candidate27KernelParityGrouped048Genus0Factor3ClassesSet1 : List ℕ :=
  [63, 1709, 1715, 2413, 2419, 4065]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 3
classes group.
-/
def candidate27KernelParityGrouped048Genus0Factor3ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped048Genus0Factor3ClassesSet0
  | 1 => candidate27KernelParityGrouped048Genus0Factor3ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 3
classes.
-/
def candidate27KernelParityGrouped048Genus0Factor3Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped048Genus0Factor3ClassesGroup
    (candidate27KernelParityGrouped048Genus0Factor3ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 1
classes index.
-/
def candidate27KernelParityGrouped048Genus0Factor1ClassesIndex (j : ℕ) : ℕ :=
  (#[0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 1
classes set 0.
-/
def candidate27KernelParityGrouped048Genus0Factor1ClassesSet0 : List ℕ :=
  [4095]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 1
classes group.
-/
def candidate27KernelParityGrouped048Genus0Factor1ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped048Genus0Factor1ClassesSet0
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 048 genus 0 factor 1
classes.
-/
def candidate27KernelParityGrouped048Genus0Factor1Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped048Genus0Factor1ClassesGroup
    (candidate27KernelParityGrouped048Genus0Factor1ClassesIndex r)

end Freely290
