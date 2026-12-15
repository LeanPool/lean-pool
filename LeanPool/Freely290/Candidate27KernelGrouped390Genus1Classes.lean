/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 390 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes index.
-/
def candidate27KernelGrouped390Genus1Factor5ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 2, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes set 0.
-/
def candidate27KernelGrouped390Genus1Factor5ClassesSet0 : List ℕ :=
  [2854927105521687, 2854927105521691, 2863864932465715, 7360726427236435,
    3154012790323859, 4193376421280019]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes set 1.
-/
def candidate27KernelGrouped390Genus1Factor5ClassesSet1 : List ℕ :=
  [2854927105521683]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes set 2.
-/
def candidate27KernelGrouped390Genus1Factor5ClassesSet2 : List ℕ :=
  [2854927105521695, 2863864932465719, 2863864932465723, 7360726427236439,
    7360726427236443, 3154012790323863, 3154012790323867, 4193376421280023,
    4193376421280027, 7369664254180467, 3162950617267891, 7659812112038611,
    4202314248224051, 8699175742994771, 4492462106082195]

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes group.
-/
def candidate27KernelGrouped390Genus1Factor5ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped390Genus1Factor5ClassesSet0
  | 1 => candidate27KernelGrouped390Genus1Factor5ClassesSet1
  | 2 => candidate27KernelGrouped390Genus1Factor5ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 5
classes.
-/
def candidate27KernelGrouped390Genus1Factor5Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped390Genus1Factor5ClassesGroup
    (candidate27KernelGrouped390Genus1Factor5ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes index.
-/
def candidate27KernelGrouped390Genus1Factor6ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 0, 1, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes set 0.
-/
def candidate27KernelGrouped390Genus1Factor6ClassesSet0 : List ℕ :=
  [18833901484047, 18836048967694, 18842491419150, 2305818120812814, 1144820803434605,
    1149220997691500, 4674441559406733, 1778148090968684, 4674443706890396,
    3713829755287916, 4674484509081228, 6961425778735500]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes set 1.
-/
def candidate27KernelGrouped390Genus1Factor6ClassesSet1 : List ℕ :=
  [18833901484046, 1144820803434604, 4674441559406732]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes set 2.
-/
def candidate27KernelGrouped390Genus1Factor6ClassesSet2 : List ℕ :=
  [18836048967695, 18842491419151, 18844638902798, 2305818120812815, 2305820268296462,
    2305826710747918, 1149220997691501, 1778148090968685, 4674443706890397,
    1782548285225580, 3713829755287917, 4674484509081229, 6961425778735501,
    4674486656564892, 6961427926219164, 3718229949544812, 4347157042821996,
    6961468728409996]

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes group.
-/
def candidate27KernelGrouped390Genus1Factor6ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped390Genus1Factor6ClassesSet0
  | 1 => candidate27KernelGrouped390Genus1Factor6ClassesSet1
  | 2 => candidate27KernelGrouped390Genus1Factor6ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 6
classes.
-/
def candidate27KernelGrouped390Genus1Factor6Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped390Genus1Factor6ClassesGroup
    (candidate27KernelGrouped390Genus1Factor6ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes index.
-/
def candidate27KernelGrouped390Genus1Factor13ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes set 0.
-/
def candidate27KernelGrouped390Genus1Factor13ClassesSet0 : List ℕ :=
  [266239, 268287, 272383, 280575, 296959, 329727, 1666449672191, 2237679273983,
    35459401254911, 140875468638207, 281545852323839, 1125909570914303, 2326566873597951,
    5092937960785919]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes set 1.
-/
def candidate27KernelGrouped390Genus1Factor13ClassesSet1 : List ℕ :=
  [264191]
/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes set 2.
-/
def candidate27KernelGrouped390Genus1Factor13ClassesSet2 : List ℕ :=
  [270335, 274431, 276479, 282623, 284671, 288767, 299007, 301055, 305151, 313343, 331775,
    333823, 337919, 346111, 362495, 1666449674239, 1666449676287, 1666449680383,
    1666449688575, 1666449704959, 1666449737727, 2237679276031, 2237679278079,
    2237679282175, 2237679290367, 2237679306751, 2237679339519, 35459401256959,
    35459401259007, 35459401263103, 35459401271295, 35459401287679, 35459401320447,
    140875468640255, 140875468642303, 140875468646399, 140875468654591, 140875468670975,
    140875468703743, 281545852325887, 281545852327935, 281545852332031, 281545852340223,
    281545852356607, 281545852389375, 1125909570916351, 1125909570918399,
    1125909570922495, 1125909570930687, 1125909570947071, 1125909570979839,
    2326566873599999, 2326566873602047, 2326566873606143, 2326566873614335,
    2326566873630719, 2326566873663487, 5092937960787967, 5092937960790015,
    5092937960794111, 5092937960802303, 5092937960818687, 5092937960851455, 3904128681983,
    37125850662911, 37697080264703, 142541918046207, 143113147647999, 176334869628927,
    283212301731839, 283783531333631, 317005253314559, 422421320697855, 1127576020322303,
    1128147249924095, 1161368971905023, 1266785039288319, 1407455422973951,
    2328233323005951, 2328804552607743, 2362026274588671, 2467442341971967,
    2608112725657599, 3452476444248063, 5094604410193919, 5095175639795711,
    5128397361776639, 5233813429159935, 5374483812845567, 6218847531436031,
    7419504834119679]

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes group.
-/
def candidate27KernelGrouped390Genus1Factor13ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped390Genus1Factor13ClassesSet0
  | 1 => candidate27KernelGrouped390Genus1Factor13ClassesSet1
  | 2 => candidate27KernelGrouped390Genus1Factor13ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 390 genus 1 factor 13
classes.
-/
def candidate27KernelGrouped390Genus1Factor13Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped390Genus1Factor13ClassesGroup
    (candidate27KernelGrouped390Genus1Factor13ClassesIndex r)

end Freely290
