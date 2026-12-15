/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 546 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes index.
-/
def candidate27KernelGrouped546Genus1Factor6ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 0, 1, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes set 0.
-/
def candidate27KernelGrouped546Genus1Factor6ClassesSet0 : List ℕ :=
  [36311099850879007, 36319900238868510, 55451466986681374, 45511813219743774,
    180496656714953181, 36315541540172317, 36324341928161852, 200199973804176860,
    252563188848259548, 55457025367733788, 47768054722722332, 194203168734443996]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes set 1.
-/
def candidate27KernelGrouped546Genus1Factor6ClassesSet1 : List ℕ :=
  [36311099850879006, 180496656714953180, 36315541540172316]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes set 2.
-/
def candidate27KernelGrouped546Genus1Factor6ClassesSet2 : List ℕ :=
  [36319900238868511, 55451466986681375, 55460267374670878, 45511813219743775,
    45520613607733278, 64652180355546142, 36324341928161853, 200199973804176861,
    252563188848259549, 55457025367733789, 47768054722722333, 194203168734443997,
    272266505937483228, 55465825755723324, 47776855110711868, 213906485823667676,
    266269700867750364, 66909538550283804]

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes group.
-/
def candidate27KernelGrouped546Genus1Factor6ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped546Genus1Factor6ClassesSet0
  | 1 => candidate27KernelGrouped546Genus1Factor6ClassesSet1
  | 2 => candidate27KernelGrouped546Genus1Factor6ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 6
classes.
-/
def candidate27KernelGrouped546Genus1Factor6Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped546Genus1Factor6ClassesGroup
    (candidate27KernelGrouped546Genus1Factor6ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes index.
-/
def candidate27KernelGrouped546Genus1Factor7ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes set 0.
-/
def candidate27KernelGrouped546Genus1Factor7ClassesSet0 : List ℕ :=
  [10699489920413735, 10699489920413739, 10699489920413747, 10985380123506787,
    30965690927935651, 46745913485422883, 15308712457269795, 227022638839231523]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes set 1.
-/
def candidate27KernelGrouped546Genus1Factor7ClassesSet1 : List ℕ :=
  [10699489920413731]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes set 2.
-/
def candidate27KernelGrouped546Genus1Factor7ClassesSet2 : List ℕ :=
  [10699489920413743, 10699489920413751, 10699489920413755, 10985380123506791,
    10985380123506795, 10985380123506803, 30965690927935655, 30965690927935659,
    30965690927935667, 46745913485422887, 46745913485422891, 46745913485422899,
    15308712457269799, 15308712457269803, 15308712457269811, 227022638839231527,
    227022638839231531, 227022638839231539, 31251581131028707, 47031803688515939,
    67012114492944803, 15594602660362851, 35574913464791715, 51355136022278947,
    227308529042324579, 247288839846753443, 263069062404240675, 231631861376087587]

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes group.
-/
def candidate27KernelGrouped546Genus1Factor7ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped546Genus1Factor7ClassesSet0
  | 1 => candidate27KernelGrouped546Genus1Factor7ClassesSet1
  | 2 => candidate27KernelGrouped546Genus1Factor7ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 7
classes.
-/
def candidate27KernelGrouped546Genus1Factor7Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped546Genus1Factor7ClassesGroup
    (candidate27KernelGrouped546Genus1Factor7ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes index.
-/
def candidate27KernelGrouped546Genus1Factor13ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes set 0.
-/
def candidate27KernelGrouped546Genus1Factor13ClassesSet0 : List ℕ :=
  [18014484409098239, 18014484409102335, 18014484409110527, 18014484409126911,
    18014484409159679, 18014484409225215, 18014621982789631, 18155258406768639,
    90074278545068031, 162164861168783359, 20284984543940607, 23644259093843967,
    27303708941619199, 54689794332299263]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes set 1.
-/
def candidate27KernelGrouped546Genus1Factor13ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes set 2.
-/
def candidate27KernelGrouped546Genus1Factor13ClassesSet2 : List ℕ :=
  [18014484409106431, 18014484409114623, 18014484409118719, 18014484409131007,
    18014484409135103, 18014484409143295, 18014484409163775, 18014484409167871,
    18014484409176063, 18014484409192447, 18014484409229311, 18014484409233407,
    18014484409241599, 18014484409257983, 18014484409290751, 18014621982793727,
    18014621982797823, 18014621982806015, 18014621982822399, 18014621982855167,
    18014621982920703, 18155258406772735, 18155258406776831, 18155258406785023,
    18155258406801407, 18155258406834175, 18155258406899711, 90074278545072127,
    90074278545076223, 90074278545084415, 90074278545100799, 90074278545133567,
    90074278545199103, 162164861168787455, 162164861168791551, 162164861168799743,
    162164861168816127, 162164861168848895, 162164861168914431, 20284984543944703,
    20284984543948799, 20284984543956991, 20284984543973375, 20284984544006143,
    20284984544071679, 23644259093848063, 23644259093852159, 23644259093860351,
    23644259093876735, 23644259093909503, 23644259093975039, 27303708941623295,
    27303708941627391, 27303708941635583, 27303708941651967, 27303708941684735,
    27303708941750271, 18155395980464127, 54689794332303359, 54689794332307455,
    54689794332315647, 54689794332332031, 54689794332364799, 54689794332430335,
    90074416118763519, 162164998742478847, 20285122117636095, 23644396667539455,
    27303846515314687, 90215052542742527, 162305635166457855, 234224655304757247,
    20425758541615103, 23785033091518463, 27444482939293695, 54689931905994751,
    92344778679914495, 95704053229817855, 99363503077593087, 164435361303629823,
    167794635853533183, 171454085701308415, 25914759228690431, 29574209076465663,
    32933483626369023, 54830568329973759, 126749588468273151, 198840171091988479,
    56960294467145727, 60319569017049087, 63979018864824319]

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes group.
-/
def candidate27KernelGrouped546Genus1Factor13ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped546Genus1Factor13ClassesSet0
  | 1 => candidate27KernelGrouped546Genus1Factor13ClassesSet1
  | 2 => candidate27KernelGrouped546Genus1Factor13ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 546 genus 1 factor 13
classes.
-/
def candidate27KernelGrouped546Genus1Factor13Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped546Genus1Factor13ClassesGroup
    (candidate27KernelGrouped546Genus1Factor13ClassesIndex r)

end Freely290
