/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 1190 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes index.
-/
def candidate27KernelGrouped1190Genus1Factor7ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes set 0.
-/
def candidate27KernelGrouped1190Genus1Factor7ClassesSet0 : List ℕ :=
  [34359214207, 34359214271, 34359214399, 34359248959, 34359477311, 34359414847,
    343596859967, 240517668927]
/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes set 1.
-/
def candidate27KernelGrouped1190Genus1Factor7ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes set 2.
-/
def candidate27KernelGrouped1190Genus1Factor7ClassesSet2 : List ℕ :=
  [34359214335, 34359214463, 34359214527, 34359249023, 34359249087, 34359249215,
    34359477375, 34359477439, 34359477567, 34359414911, 34359414975, 34359415103,
    34359512127, 343596860031, 343596860095, 343596860223, 34359449663, 34359678015,
    240517668991, 240517669055, 240517669183, 343596894783, 343597123135, 240517703743,
    240517932095, 343597060671, 240517869631, 549755314751]

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes group.
-/
def candidate27KernelGrouped1190Genus1Factor7ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped1190Genus1Factor7ClassesSet0
  | 1 => candidate27KernelGrouped1190Genus1Factor7ClassesSet1
  | 2 => candidate27KernelGrouped1190Genus1Factor7ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 7
classes.
-/
def candidate27KernelGrouped1190Genus1Factor7Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped1190Genus1Factor7ClassesGroup
    (candidate27KernelGrouped1190Genus1Factor7ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 10
classes index.
-/
def candidate27KernelGrouped1190Genus1Factor10ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 0, 1, 1, 0, 0, 0, 1, 1, 0] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 10
classes set 0.
-/
def candidate27KernelGrouped1190Genus1Factor10ClassesSet0 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 10
classes set 1.
-/
def candidate27KernelGrouped1190Genus1Factor10ClassesSet1 : List ℕ :=
  [34393293253, 34393293254, 34393295812, 34393309635, 34393375169, 34393375170,
    52378468804, 34393574337, 34393574338, 34393639872, 52378485217, 52378485218,
    52378550752, 103184074179, 103184074193, 103184074194, 177204105668, 52378749920,
    103184216001, 103184216002, 103184216016, 177204122057, 177204122058, 177204187592,
    177204386760, 195189297640, 404653901249, 404653901250, 404653901264, 248285500865,
    248285500866, 248285500880, 404654043072, 248285642688, 549755327936]

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 10
classes group.
-/
def candidate27KernelGrouped1190Genus1Factor10ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped1190Genus1Factor10ClassesSet0
  | 1 => candidate27KernelGrouped1190Genus1Factor10ClassesSet1
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 10
classes.
-/
def candidate27KernelGrouped1190Genus1Factor10Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped1190Genus1Factor10ClassesGroup
    (candidate27KernelGrouped1190Genus1Factor10ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes index.
-/
def candidate27KernelGrouped1190Genus1Factor17ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes set 0.
-/
def candidate27KernelGrouped1190Genus1Factor17ClassesSet0 : List ℕ :=
  [1048575, 1572863, 2621439, 4718591, 8912895, 17301503, 34078719, 67633151, 134742015,
    268959743, 537395199, 1074266111, 2148007935, 4295491583, 8590458879, 17180393471,
    171799216127, 343597907967]
/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes set 1.
-/
def candidate27KernelGrouped1190Genus1Factor17ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes set 2.
-/
def candidate27KernelGrouped1190Genus1Factor17ClassesSet2 : List ℕ :=
  [2097151, 3145727, 3670015, 5242879, 5767167, 6815743, 9437183, 9961471, 11010047,
    13107199, 17825791, 18350079, 19398655, 21495807, 25690111, 34603007, 35127295,
    36175871, 38273023, 42467327, 50855935, 68157439, 68681727, 69730303, 71827455,
    76021759, 84410367, 101187583, 135266303, 135790591, 136839167, 138936319, 143130623,
    151519231, 168296447, 201850879, 269484031, 270008319, 271056895, 273154047,
    277348351, 285736959, 302514175, 336068607, 403177471, 537919487, 538443775,
    539492351, 541589503, 545783807, 554172415, 570949631, 604504063, 671612927,
    805830655, 1074790399, 1075314687, 1076363263, 1078460415, 1082654719, 1091043327,
    1107820543, 1141374975, 1208483839, 1342701567, 1611137023, 2148532223, 2149056511,
    2150105087, 2152202239, 2156396543, 2164785151, 2181562367, 2215116799, 2282225663,
    2416443391, 2684878847, 3221749759, 4296015871, 4296540159, 4297588735, 4299685887,
    4303880191, 4312268799, 4329046015, 4362600447, 4429709311, 4563927039, 4832362495,
    5369233407, 6442975231, 8590983167, 8591507455, 8592556031, 8594653183, 8598847487,
    8607236095, 8624013311, 8657567743, 8724676607, 8858894335, 9127329791, 9664200703,
    10737942527, 12885426175, 17180917759, 17181442047, 17182490623, 17184587775,
    17188782079, 17197170687, 17213947903, 17247502335, 17314611199, 17448828927,
    17717264383, 18254135295, 19327877119, 21475360767, 25770328063, 171799740415,
    171800264703, 171801313279, 171803410431, 171807604735, 171815993343, 171832770559,
    171866324991, 171933433855, 172067651583, 172336087039, 172872957951, 173946699775,
    176094183423, 180389150719, 188979085311, 343598432255, 343598956543, 343600005119,
    343602102271, 343606296575, 343614685183, 343631462399, 343665016831, 343732125695,
    343866343423, 344134778879, 344671649791, 345745391615, 347892875263, 352187842559,
    360777777151, 515396599807]

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes group.
-/
def candidate27KernelGrouped1190Genus1Factor17ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped1190Genus1Factor17ClassesSet0
  | 1 => candidate27KernelGrouped1190Genus1Factor17ClassesSet1
  | 2 => candidate27KernelGrouped1190Genus1Factor17ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 1190 genus 1 factor 17
classes.
-/
def candidate27KernelGrouped1190Genus1Factor17Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped1190Genus1Factor17ClassesGroup
    (candidate27KernelGrouped1190Genus1Factor17ClassesIndex r)

end Freely290
