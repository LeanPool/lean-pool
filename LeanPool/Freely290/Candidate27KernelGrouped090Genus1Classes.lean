/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 090 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 2
classes index.
-/
def candidate27KernelGrouped090Genus1Factor2ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 2
classes set 0.
-/
def candidate27KernelGrouped090Genus1Factor2ClassesSet0 : List ℕ :=
  [3791, 4077, 7901]

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 2
classes group.
-/
def candidate27KernelGrouped090Genus1Factor2ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped090Genus1Factor2ClassesSet0
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 2
classes.
-/
def candidate27KernelGrouped090Genus1Factor2Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped090Genus1Factor2ClassesGroup
    (candidate27KernelGrouped090Genus1Factor2ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes index.
-/
def candidate27KernelGrouped090Genus1Factor9ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 1, 1, 2, 1, 1, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes set 0.
-/
def candidate27KernelGrouped090Genus1Factor9ClassesSet0 : List ℕ :=
  [303, 942, 2366, 5486]
/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes set 1.
-/
def candidate27KernelGrouped090Genus1Factor9ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes set 2.
-/
def candidate27KernelGrouped090Genus1Factor9ClassesSet2 : List ℕ :=
  [319, 431, 446, 4463, 4478, 4590]

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes group.
-/
def candidate27KernelGrouped090Genus1Factor9ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped090Genus1Factor9ClassesSet0
  | 1 => candidate27KernelGrouped090Genus1Factor9ClassesSet1
  | 2 => candidate27KernelGrouped090Genus1Factor9ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 9
classes.
-/
def candidate27KernelGrouped090Genus1Factor9Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped090Genus1Factor9ClassesGroup
    (candidate27KernelGrouped090Genus1Factor9ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes index.
-/
def candidate27KernelGrouped090Genus1Factor5ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes set 0.
-/
def candidate27KernelGrouped090Genus1Factor5ClassesSet0 : List ℕ :=
  [3607, 3611, 3667, 3731, 3859, 7731]
/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes set 1.
-/
def candidate27KernelGrouped090Genus1Factor5ClassesSet1 : List ℕ :=
  [3603]
/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes set 2.
-/
def candidate27KernelGrouped090Genus1Factor5ClassesSet2 : List ℕ :=
  [3615, 3671, 3675, 3735, 3739, 3795, 3863, 3867, 3923, 3987, 7735, 7739, 7795, 7859,
    7987]

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes group.
-/
def candidate27KernelGrouped090Genus1Factor5ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped090Genus1Factor5ClassesSet0
  | 1 => candidate27KernelGrouped090Genus1Factor5ClassesSet1
  | 2 => candidate27KernelGrouped090Genus1Factor5ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 090 genus 1 factor 5
classes.
-/
def candidate27KernelGrouped090Genus1Factor5Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped090Genus1Factor5ClassesGroup
    (candidate27KernelGrouped090Genus1Factor5ClassesIndex r)

end Freely290
