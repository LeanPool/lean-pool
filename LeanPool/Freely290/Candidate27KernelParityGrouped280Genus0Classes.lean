/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel parity grouped 280 genus 0 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 8
classes index.
-/
def candidate27KernelParityGrouped280Genus0Factor8ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 0, 1, 0, 0, 0, 0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 8
classes set 0.
-/
def candidate27KernelParityGrouped280Genus0Factor8ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 8
classes set 1.
-/
def candidate27KernelParityGrouped280Genus0Factor8ClassesSet1 : List ℕ :=
  [2, 111847076, 156588376, 267439345, 259714773, 263577065, 255852493]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 8
classes group.
-/
def candidate27KernelParityGrouped280Genus0Factor8ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped280Genus0Factor8ClassesSet0
  | 1 => candidate27KernelParityGrouped280Genus0Factor8ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 8
classes.
-/
def candidate27KernelParityGrouped280Genus0Factor8Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped280Genus0Factor8ClassesGroup
    (candidate27KernelParityGrouped280Genus0Factor8ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes index.
-/
def candidate27KernelParityGrouped280Genus0Factor5ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes set 0.
-/
def candidate27KernelParityGrouped280Genus0Factor5ClassesSet0 : List ℕ :=
  [67104839, 67104907, 67105059, 67105299, 134215683, 201323523]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes set 1.
-/
def candidate27KernelParityGrouped280Genus0Factor5ClassesSet1 : List ℕ :=
  [67104771]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes set 2.
-/
def candidate27KernelParityGrouped280Genus0Factor5ClassesSet2 : List ℕ :=
  [67104975, 67105127, 67105195, 67105367, 67105435, 67105587, 134215751, 134215819,
    134215971, 134216211, 201323591, 201323659, 201323811, 201324051, 268434435]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes group.
-/
def candidate27KernelParityGrouped280Genus0Factor5ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped280Genus0Factor5ClassesSet0
  | 1 => candidate27KernelParityGrouped280Genus0Factor5ClassesSet1
  | 2 => candidate27KernelParityGrouped280Genus0Factor5ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 5
classes.
-/
def candidate27KernelParityGrouped280Genus0Factor5Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped280Genus0Factor5ClassesGroup
    (candidate27KernelParityGrouped280Genus0Factor5ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes index.
-/
def candidate27KernelParityGrouped280Genus0Factor7ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes set 0.
-/
def candidate27KernelParityGrouped280Genus0Factor7ClassesSet0 : List ℕ :=
  [299007, 544767, 1060863, 2105343, 4329471, 8458239, 83890175, 167776255]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes set 1.
-/
def candidate27KernelParityGrouped280Genus0Factor7ClassesSet1 : List ℕ :=
  [4095]
/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes set 2.
-/
def candidate27KernelParityGrouped280Genus0Factor7ClassesSet2 : List ℕ :=
  [839679, 1355775, 1601535, 2400255, 2646015, 3162111, 4624383, 4870143, 5386239,
    6430719, 8753151, 8998911, 9515007, 10559487, 12783615, 84185087, 84430847, 84946943,
    85991423, 88215551, 92344319, 168071167, 168316927, 168833023, 169877503, 172101631,
    176230399, 251662335]

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes group.
-/
def candidate27KernelParityGrouped280Genus0Factor7ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelParityGrouped280Genus0Factor7ClassesSet0
  | 1 => candidate27KernelParityGrouped280Genus0Factor7ClassesSet1
  | 2 => candidate27KernelParityGrouped280Genus0Factor7ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel parity grouped 280 genus 0 factor 7
classes.
-/
def candidate27KernelParityGrouped280Genus0Factor7Classes (r : ℕ) : List ℕ :=
  candidate27KernelParityGrouped280Genus0Factor7ClassesGroup
    (candidate27KernelParityGrouped280Genus0Factor7ClassesIndex r)

end Freely290
