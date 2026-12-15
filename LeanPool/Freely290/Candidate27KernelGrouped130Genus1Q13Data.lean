/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped130Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped130Genus1Frames
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer

/-! # Candidate 27 kernel grouped 130 genus 1 q13 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 n genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13N (i : Fin 15) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 2, 6], ![0, 1, 1], ![1, 7, 8], ![1, 5, 8], ![1, 7, 12], ![1, 8, 3],
          ![1, 2, 11], ![1, 5, 3], ![0, 1, 10], ![1, 8, 2], ![1, 0, 2], ![1, 0, 6],
          ![1, 12, 12], ![1, 12, 11]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 w genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13W (i : Fin 35) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 7, 12],
          ![5, 11, 5], ![10, 12, 5], ![8, 12, 12], ![9, 8, 2], ![10, 11, 8], ![4, 1, 4],
          ![10, 10, 12], ![10, 12, 2], ![1, 9, 7], ![8, 2, 8], ![10, 12, 5], ![1, 8, 8],
          ![10, 11, 8], ![7, 5, 7], ![2, 5, 1], ![12, 4, 5], ![10, 11, 8], ![1, 8, 8],
          ![10, 12, 5], ![9, 8, 2], ![6, 4, 5], ![10, 11, 8], ![1, 8, 8], ![5, 6, 9],
          ![11, 11, 8], ![10, 10, 12], ![10, 2, 2], ![9, 8, 2]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 labels
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Labels (j : ℕ) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 9, 14, 12, 7, 13, 8,
          10, 12, 8, 10, 11, 14, 7, 8, 11] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 kind
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Kind (i : Fin 35) : Fin 15 :=
  ⟨candidate27KernelGrouped130Genus1Q13Labels i.val % 15, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 cols
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Cols (i : Fin 15) : ℕ :=
  (#[0x3f, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x100801000, 0x212002000, 0x104000,
          0x24008000, 0x440010000, 0x8420000, 0x1040000, 0x80280000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 k genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13K :
    GroupedFrameKernels 13 15 candidate27KernelGrouped130Genus1Frames
    where
  normal := candidate27KernelGrouped130Genus1Q13N
  weight := candidate27KernelGrouped130Genus1Q13W
  kind := candidate27KernelGrouped130Genus1Q13Kind
  column := candidate27KernelGrouped130Genus1Q13Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 val
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Val (i : Fin 106) : ℕ :=
  (#[0x0, 0x7f, 0xbf, 0xff, 0x13f, 0x17f, 0x1bf, 0x23f, 0x27f, 0x2bf, 0x33f, 0x43f, 0x47f,
          0x4bf, 0x53f, 0x63f, 0x83f, 0x87f, 0x8bf, 0x93f, 0xa3f, 0xc3f, 0x10403f,
          0x10407f, 0x1040bf, 0x10413f, 0x10423f, 0x10443f, 0x10483f, 0x104003f,
          0x104007f, 0x10400bf, 0x104013f, 0x104023f, 0x104043f, 0x104083f, 0x114403f,
          0x842003f, 0x842007f, 0x84200bf, 0x842013f, 0x842023f, 0x842043f, 0x842083f,
          0x852403f, 0x946003f, 0x2400803f, 0x2400807f, 0x240080bf, 0x2400813f,
          0x2400823f, 0x2400843f, 0x2400883f, 0x2410c03f, 0x2504803f, 0x2c42803f,
          0x8028003f, 0x8028007f, 0x802800bf, 0x8028013f, 0x8028023f, 0x8028043f,
          0x8028083f, 0x8038403f, 0x812c003f, 0x886a003f, 0xa428803f, 0x10080103f,
          0x10080107f, 0x1008010bf, 0x10080113f, 0x10080123f, 0x10080143f, 0x10080183f,
          0x10090503f, 0x10184103f, 0x108c2103f, 0x12480903f, 0x180a8103f, 0x21200203f,
          0x21200207f, 0x2120020bf, 0x21200213f, 0x21200223f, 0x21200243f, 0x21200283f,
          0x21210603f, 0x21304203f, 0x21a42203f, 0x23600a03f, 0x29228203f, 0x31280303f,
          0x44001003f, 0x44001007f, 0x4400100bf, 0x44001013f, 0x44001023f, 0x44001043f,
          0x44001083f, 0x44011403f, 0x44105003f, 0x44843003f, 0x46401803f, 0x4c029003f,
          0x54081103f, 0x65201203f] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 active
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Active (i : Fin 106) : List (Fin 15) :=
  (#[[], [0, 1], [0, 2], [0, 1, 2], [0, 3], [0, 1, 3], [0, 2, 3], [0, 4], [0, 1, 4],
          [0, 2, 4], [0, 3, 4], [0, 5], [0, 1, 5], [0, 2, 5], [0, 3, 5], [0, 4, 5],
          [0, 6], [0, 1, 6], [0, 2, 6], [0, 3, 6], [0, 4, 6], [0, 5, 6], [0, 9],
          [0, 1, 9], [0, 2, 9], [0, 3, 9], [0, 4, 9], [0, 5, 9], [0, 6, 9], [0, 13],
          [0, 1, 13], [0, 2, 13], [0, 3, 13], [0, 4, 13], [0, 5, 13], [0, 6, 13],
          [0, 9, 13], [0, 12], [0, 1, 12], [0, 2, 12], [0, 3, 12], [0, 4, 12], [0, 5, 12],
          [0, 6, 12], [0, 9, 12], [0, 12, 13], [0, 10], [0, 1, 10], [0, 2, 10],
          [0, 3, 10], [0, 4, 10], [0, 5, 10], [0, 6, 10], [0, 9, 10], [0, 10, 13],
          [0, 10, 12], [0, 14], [0, 1, 14], [0, 2, 14], [0, 3, 14], [0, 4, 14],
          [0, 5, 14], [0, 6, 14], [0, 9, 14], [0, 13, 14], [0, 12, 14], [0, 10, 14],
          [0, 7], [0, 1, 7], [0, 2, 7], [0, 3, 7], [0, 4, 7], [0, 5, 7], [0, 6, 7],
          [0, 7, 9], [0, 7, 13], [0, 7, 12], [0, 7, 10], [0, 7, 14], [0, 8], [0, 1, 8],
          [0, 2, 8], [0, 3, 8], [0, 4, 8], [0, 5, 8], [0, 6, 8], [0, 8, 9], [0, 8, 13],
          [0, 8, 12], [0, 8, 10], [0, 8, 14], [0, 7, 8], [0, 11], [0, 1, 11], [0, 2, 11],
          [0, 3, 11], [0, 4, 11], [0, 5, 11], [0, 6, 11], [0, 9, 11], [0, 11, 13],
          [0, 11, 12], [0, 10, 11], [0, 11, 14], [0, 7, 11], [0, 8, 11]] :
        Array (List (Fin 15))).getD
    i.val []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 m genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13M :
    GroupedKernelMasks candidate27KernelGrouped130Genus1Q13K 106
    where
  mask := candidate27KernelGrouped130Genus1Q13Val
  active := candidate27KernelGrouped130Genus1Q13Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 words
genus certificate.
-/
def candidate27KernelGrouped130Genus1Q13Words (j : ℕ) : ℕ :=
  (#[18113962639787246606110915848490655072411085119265042858188548444440,
          14802984709316655733971466525919170892661153979337229701428981792871,
          9899891631983019222669589815991457575921304298255373318254743267719,
          108603377874314244782075395012699634551567249998284571117561114368,
          74793324331990627574096077292730787358543139515472755531790157312,
          2928533863980221460616192427928254923569997938713] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 at genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13At (n : ℕ) : Fin 106 :=
  ⟨(((candidate27KernelGrouped130Genus1Q13Words (n / 32)) >>> (7 * (n % 32))) % 128) %
      106,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 130 genus 1 q 13 id genus
certificate.
-/
def candidate27KernelGrouped130Genus1Q13Id : SplitPrimeChart 13 → Fin 106
  | .inl (a, b) => candidate27KernelGrouped130Genus1Q13At (13 * a.val + b.val)
  | .inr (.inl z) => candidate27KernelGrouped130Genus1Q13At (169 + z.val)
  | .inr (.inr b) => candidate27KernelGrouped130Genus1Q13At (if b then 182 else 183)

end Freely290
