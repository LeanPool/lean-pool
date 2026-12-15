/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel parity grouped 056 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 8
classes index.
-/
def candidate27KernelParityGrouped056Genus1Factor8ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 0, 1, 0, 0, 0, 0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 8
classes set 0.
-/
def candidate27KernelParityGrouped056Genus1Factor8ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 8
classes set 1.
-/
def candidate27KernelParityGrouped056Genus1Factor8ClassesSet1 : List ℕ :=
  [256, 141, 562, 235, 238, 761, 764]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 8
classes group.
-/
def candidate27KernelParityGrouped056Genus1Factor8ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped056Genus1Factor8ClassesSet0
  | 1 => candidate27KernelParityGrouped056Genus1Factor8ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 8
classes.
-/
def candidate27KernelParityGrouped056Genus1Factor8Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped056Genus1Factor8ClassesGroup
    (candidate27KernelParityGrouped056Genus1Factor8ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 7
classes index.
-/
def candidate27KernelParityGrouped056Genus1Factor7ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 0, 1, 0, 1, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 7
classes set 0.
-/
def candidate27KernelParityGrouped056Genus1Factor7ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 7
classes set 1.
-/
def candidate27KernelParityGrouped056Genus1Factor7ClassesSet1 : List ℕ :=
  [263, 267, 275, 291, 323, 387, 771]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 7
classes group.
-/
def candidate27KernelParityGrouped056Genus1Factor7ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped056Genus1Factor7ClassesSet0
  | 1 => candidate27KernelParityGrouped056Genus1Factor7ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 7
classes.
-/
def candidate27KernelParityGrouped056Genus1Factor7Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped056Genus1Factor7ClassesGroup
    (candidate27KernelParityGrouped056Genus1Factor7ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 1
classes index.
-/
def candidate27KernelParityGrouped056Genus1Factor1ClassesIndex (j : ℕ) : ℕ :=
  (#[0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 1
classes set 0.
-/
def candidate27KernelParityGrouped056Genus1Factor1ClassesSet0 : List ℕ :=
  [1023]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 1
classes group.
-/
def candidate27KernelParityGrouped056Genus1Factor1ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped056Genus1Factor1ClassesSet0
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 056 genus 1 factor 1
classes.
-/
def candidate27KernelParityGrouped056Genus1Factor1Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped056Genus1Factor1ClassesGroup
    (candidate27KernelParityGrouped056Genus1Factor1ClassesIndex r)

end Freely290
