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
public import LeanPool.Freely290.GroupedResidueOrbits027
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 702 genus 1 q27 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 n genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q27N (i : Fin 18) : Fin 3 → ℤ :=
  (#[![0, 9, 9], ![0, 0, 0], ![9, 18, 9], ![3, 9, 18], ![18, 0, 3], ![9, 18, 3],
          ![3, 6, 12], ![9, 21, 1], ![3, 18, 18], ![1, 0, 15], ![18, 3, 1], ![1, 15, 24],
          ![1, 18, 15], ![9, 0, 0], ![0, 0, 9], ![3, 0, 18], ![0, 12, 1], ![0, 9, 3]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 w genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q27W (i : Fin 36) : Fin 3 → ℤ :=
  (#[![0, 2, 2], ![0, 0, 0], ![0, 2, 2], ![7, 7, 4], ![3, 8, 5], ![6, 4, 7], ![7, 4, 4],
          ![24, 10, 16], ![1, 1, 7], ![24, 16, 10], ![3, 26, 20], ![19, 1, 16],
          ![20, 26, 5], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![1, 1, 1], ![0, 1, 1], ![1, 1, 1], ![0, 1, 1], ![0, 0, 0],
          ![0, 0, 0], ![0, 2, 2], ![0, 1, 1], ![3, 8, 5], ![11, 26, 23], ![8, 5, 2],
          ![0, 0, 0], ![1, 1, 1], ![8, 2, 2], ![0, 2, 2], ![1, 11, 24], ![6, 1, 4]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 labels
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Labels (j : ℕ) : ℕ :=
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 1, 1, 14,
          2, 15, 16, 15, 1, 2, 17, 14, 16, 8] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 kind
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Kind (i : Fin 36) : Fin 18 :=
  ⟨candidate27KernelGrouped702Genus1Q27Labels i.val % 18, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 cols
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Cols (i : Fin 18) : ℕ :=
  (#[0x1, 0x4187e002, 0x84000004, 0x8, 0x10, 0x20, 0x40, 0x80, 0x800000100, 0x200, 0x400,
          0x800, 0x1000, 0x780000, 0x202000000, 0x28000000, 0x410000000, 0x100000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 k genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q27K :
    GroupedFrameKernels 27 18 candidate27KernelGrouped702Genus1Frames
    where
  normal := candidate27KernelGrouped702Genus1Q27N
  weight := candidate27KernelGrouped702Genus1Q27W
  kind := candidate27KernelGrouped702Genus1Q27Kind
  column := candidate27KernelGrouped702Genus1Q27Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 val
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Val (i : Fin 39) : ℕ :=
  (#[0x0, 0x4187e003, 0x41ffe00b, 0x69ffe003, 0xc587e007, 0xc587e046, 0xc5ffe00e,
          0xedffe006, 0x24387e013, 0x24387e023, 0x243ffe01a, 0x243ffe02a, 0x26bffe012,
          0x26bffe022, 0x2c787e016, 0x2c787e026, 0x34387e032, 0x34387e083, 0x34387e403,
          0x343ffe08a, 0x343ffe40a, 0x36bffe082, 0x36bffe402, 0x3c787e086, 0x3c787e406,
          0x75387e003, 0x753ffe00a, 0x77bffe002, 0x7d787e006, 0x841ffe103, 0x869ffe10a,
          0x869ffe90a, 0x869fff30a, 0x8c5ffe106, 0xa43ffe112, 0xa43ffe122, 0xb43ffe182,
          0xb43ffe502, 0xf53ffe102] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 active
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Active (i : Fin 39) : List (Fin 18) :=
  (#[[], [0, 1], [0, 1, 3, 13], [0, 1, 13, 15], [0, 1, 2], [1, 2, 6], [1, 2, 3, 13],
          [1, 2, 13, 15], [0, 1, 4, 14], [0, 1, 5, 14], [1, 3, 4, 13, 14],
          [1, 3, 5, 13, 14], [1, 4, 13, 14, 15], [1, 5, 13, 14, 15], [1, 2, 4, 14],
          [1, 2, 5, 14], [1, 4, 5, 14, 17], [0, 1, 7, 14, 17], [0, 1, 10, 14, 17],
          [1, 3, 7, 13, 14, 17], [1, 3, 10, 13, 14, 17], [1, 7, 13, 14, 15, 17],
          [1, 10, 13, 14, 15, 17], [1, 2, 7, 14, 17], [1, 2, 10, 14, 17],
          [0, 1, 14, 16, 17], [1, 3, 13, 14, 16, 17], [1, 13, 14, 15, 16, 17],
          [1, 2, 14, 16, 17], [0, 1, 8, 13], [1, 3, 8, 13, 15], [1, 3, 8, 11, 13, 15],
          [1, 3, 8, 9, 12, 13, 15], [1, 2, 8, 13], [1, 4, 8, 13, 14], [1, 5, 8, 13, 14],
          [1, 7, 8, 13, 14, 17], [1, 8, 10, 13, 14, 17], [1, 8, 13, 14, 16, 17]] :
        Array (List (Fin 18))).getD
    i.val []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 m genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q27M :
    GroupedKernelMasks candidate27KernelGrouped702Genus1Q27K 39
    where
  mask := candidate27KernelGrouped702Genus1Q27Val
  active := candidate27KernelGrouped702Genus1Q27Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 words
genus certificate.
-/
def candidate27KernelGrouped702Genus1Q27Words (j : ℕ) : ℕ :=
  (#[142674158036161433057464213996432929880465067200754225153,
          27584972349825093698377302039684922326544278262888009728,
          2747769742815815763136954719085926804883747449049691718149,
          6130005547584531235257499516324448224379042560351465472,
          13912232850533061283425078922812353544566679791485321488,
          1569371214852228329946170111290726856743929306376013349824,
          490614080993275442936556256167149628593898036228378329092,
          21455025354077454534932764686922916332808983993003278361,
          95781359516884271560326034274267375249625337634752000,
          193434217552645380145749229741404594060237347845373956,
          392318993011474246224834142362150869239867296533442199561,
          890382902424126532666307529208435399740157353693892592640,
          98438895815440078717660569455875128303095973868935909376,
          392320448581157976311095436387379807319885898880470745102,
          784644480765757935689196582355689665403710630203645509632,
          98750182693364878188581359227598529349948678621139865600,
          12379836696930005434325709661881014176902260940039258368,
          1471204704563301163780992685005622982814471508737686241856,
          6513129432795428284815101545069219466836179706613653504,
          38312441592603834445162143379082508792639414688951566592,
          2353918394659288870332883067976346045110241617788114567680,
          407092512163477529825547336810012366868393199500525568,
          35247479284343388462139917325784199067715486608322199560,
          1569371215183351199259498560686313802710351388019831866305,
          207701416356199457312966007442100898179839691995690827780,
          311888065257314780422110249916933055008822691443525034467,
          99636532376625090997919846243182739935556268911128490657,
          3241468313861900881095729563875827095627654111696609222721,
          2943935538369224151936941053544572351747670379388847657171,
          3730274870602019896076962606818227526479955246012986298432,
          46011176824609766934749305689051571267586043555590480007,
          3042014878890164389249804610112888927170697270354128406401,
          98798448786382401461866556214563807106757900521049284672,
          606892559507487929771339953585377891330229139005486927903,
          1284935814929673870870927029847467916784798716586049692509,
          99636155490453006090492885953759996379183090792488288669,
          99636529544977864434488475760464747007969984126459842625] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 702 genus 1 q 27 id genus
certificate.
-/
def candidate27KernelGrouped702Genus1Q27Id (j : Fin 1184) : Fin 39 :=
  ⟨(((candidate27KernelGrouped702Genus1Q27Words (j.val / 32)) >>> (6 * (j.val % 32))) %
        64) %
      39,
    Nat.mod_lt _ (by decide)⟩

end Freely290
