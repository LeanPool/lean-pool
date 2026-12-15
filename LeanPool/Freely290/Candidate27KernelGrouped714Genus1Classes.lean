/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedCosetSignatures

/-! # Candidate 27 kernel grouped 714 genus 1 classes

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes index.
-/
def candidate27KernelGrouped714Genus1Factor6ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 2, 0, 1, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes set 0.
-/
def candidate27KernelGrouped714Genus1Factor6ClassesSet0 : List ℕ :=
  [40270184775739, 40270184792890, 18054671982592058, 36210908498722873,
    151192401399973946, 36210908498744120, 49066442425593, 54225310296539196,
    49066442442744, 91880280882611448, 187382882462836792, 160208680648641784]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes set 1.
-/
def candidate27KernelGrouped714Genus1Factor6ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes set 2.
-/
def candidate27KernelGrouped714Genus1Factor6ClassesSet2 : List ℕ :=
  [40270184792891, 18054671982592059, 18054671982609210, 151192401399973947,
    36210908498744121, 54225310296539197, 151192401399991098, 169206803197790266,
    49066442442745, 54225310296560444, 91880280882611449, 187382882462836793,
    91880280882628600, 160208680648641785, 187382882462858040, 205397284260653116,
    160208680648658936, 252039895088827640]

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes group.
-/
def candidate27KernelGrouped714Genus1Factor6ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped714Genus1Factor6ClassesSet0
  | 1 => candidate27KernelGrouped714Genus1Factor6ClassesSet1
  | 2 => candidate27KernelGrouped714Genus1Factor6ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 6
classes.
-/
def candidate27KernelGrouped714Genus1Factor6Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped714Genus1Factor6ClassesGroup
    (candidate27KernelGrouped714Genus1Factor6ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes index.
-/
def candidate27KernelGrouped714Genus1Factor7ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes set 0.
-/
def candidate27KernelGrouped714Genus1Factor7ClassesSet0 : List ℕ :=
  [36099504344072207, 36099504344072215, 36099504344072231, 36099504344074311,
    36117306983531527, 40752087797010567, 118606857446039815, 201052636957344263]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes set 1.
-/
def candidate27KernelGrouped714Genus1Factor7ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes set 2.
-/
def candidate27KernelGrouped714Genus1Factor7ClassesSet2 : List ℕ :=
  [36099504344072223, 36099504344072239, 36099504344072247, 36099504344074319,
    36099504344074327, 36099504344074343, 36117306983531535, 36117306983531543,
    36117306983531559, 36117306983533639, 40752087797010575, 40752087797010583,
    40752087797010599, 40752087797012679, 118606857446039823, 118606857446039831,
    118606857446039847, 201052636957344271, 201052636957344279, 201052636957344295,
    118606857446041927, 201052636957346375, 40769890436469895, 118624660085499143,
    201070439596803591, 123259440898978183, 205705220410282631, 283559990059311879]

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes group.
-/
def candidate27KernelGrouped714Genus1Factor7ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped714Genus1Factor7ClassesSet0
  | 1 => candidate27KernelGrouped714Genus1Factor7ClassesSet1
  | 2 => candidate27KernelGrouped714Genus1Factor7ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 7
classes.
-/
def candidate27KernelGrouped714Genus1Factor7Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped714Genus1Factor7ClassesGroup
    (candidate27KernelGrouped714Genus1Factor7ClassesIndex r)

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes index.
-/
def candidate27KernelGrouped714Genus1Factor17ClassesIndex (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1] : Array ℕ).getD j 0

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes set 0.
-/
def candidate27KernelGrouped714Genus1Factor17ClassesSet0 : List ℕ :=
  [131071, 196607, 327679, 589823, 4299227135, 34360852479, 70368746340351,
    140737496809471, 9346117337087, 35254165372927, 563087929311231, 1143500682887167,
    6755399508230143, 9007216468230143, 18015498037952511, 36310272129957887,
    72060067939155967, 144119588269916159]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes set 1.
-/
def candidate27KernelGrouped714Genus1Factor17ClassesSet1 : List ℕ :=
  [0]
/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes set 2.
-/
def candidate27KernelGrouped714Genus1Factor17ClassesSet2 : List ℕ :=
  [262143, 393215, 458751, 655359, 720895, 851967, 4299292671, 4299358207, 4299489279,
    4299751423, 34360918015, 34360983551, 34361114623, 34361376767, 70368746405887,
    70368746471423, 70368746602495, 70368746864639, 140737496875007, 140737496940543,
    140737497071615, 140737497333759, 38660014079, 9346117402623, 9346117468159,
    9346117599231, 9346117861375, 35254165438463, 35254165503999, 35254165635071,
    35254165897215, 70373045501951, 70403107127295, 140741795971071, 140771857596415,
    211106243084287, 563087929376767, 563087929442303, 563087929573375, 563087929835519,
    1143500682952703, 1143500683018239, 1143500683149311, 1143500683411455,
    6755399508295679, 6755399508361215, 6755399508492287, 6755399508754431,
    9007216468295679, 9007216468361215, 9007216468492287, 9007216468754431,
    18015498038018047, 18015498038083583, 18015498038214655, 18015498038476799,
    36310272130023423, 36310272130088959, 36310272130220031, 36310272130482175,
    72060067939221503, 72060067939287039, 72060067939418111, 72060067939680255,
    144119588269981695, 144119588270047231, 144119588270178303, 144119588270440447,
    9350416498687, 9380478124031, 35258464534527, 35288526159871, 79714863611903,
    105622911647743, 150083614081023, 175991662116863, 563092228472831, 563122290098175,
    633456675586047, 703825426055167, 1143504982048767, 1143535043674111,
    1213869429161983, 1284238179631103, 6755403807391743, 6755433869017087,
    6825768254504959, 6896137004974079, 9007220767391743, 9007250829017087,
    9077585214504959, 9147953964974079, 18015502337114111, 18015532398739455,
    18085866784227327, 18156235534696447, 36310276429119487, 36310306490744831,
    36380640876232703, 36451009626701823, 72060072238317567, 72060102299942911,
    72130436685430783, 72200805435899903, 144119592569077759, 144119622630703103,
    144189957016190975, 144260325766660095, 44600282644479, 572434046582783,
    598342094618623, 1152846800158719, 1178754848194559, 1706588612132863,
    6764745625501695, 6790653673537535, 7318487437475839, 7898900191051775,
    9016562585501695, 9042470633537535, 9570304397475839, 10150717151051775,
    15762615976394751, 18024844155224063, 18050752203259903, 18578585967198207,
    19158998720774143, 24770897546117119, 27022714506117119, 36319618247229439,
    36345526295265279, 36873360059203583, 37453772812779519, 43065671638122495,
    45317488598122495, 54325770167844863, 72069414056427519, 72095322104463359,
    72623155868401663, 73203568621977599, 78815467447320575, 81067284407320575,
    90075565977042943, 108370340069048319, 144128934387187711, 144154842435223551,
    144682676199161855, 145263088952737791, 150874987778080767, 153126804738080767,
    162135086307803135, 180429860399808511, 216179656209006591]

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes group.
-/
def candidate27KernelGrouped714Genus1Factor17ClassesGroup (k : ℕ) : List ℕ :=
  match k with
  | 0 => candidate27KernelGrouped714Genus1Factor17ClassesSet0
  | 1 => candidate27KernelGrouped714Genus1Factor17ClassesSet1
  | 2 => candidate27KernelGrouped714Genus1Factor17ClassesSet2
  | _ => []

/-- The residue classes or their indices for candidate 27 kernel grouped 714 genus 1 factor 17
classes.
-/
def candidate27KernelGrouped714Genus1Factor17Classes (r : ℕ) : List ℕ :=
  candidate27KernelGrouped714Genus1Factor17ClassesGroup
    (candidate27KernelGrouped714Genus1Factor17ClassesIndex r)

end Freely290
