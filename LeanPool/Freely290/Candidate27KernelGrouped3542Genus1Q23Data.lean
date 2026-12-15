/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped3542Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped3542Genus1FrameData
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedKernelLabelPlanes
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 3542 genus 1 q23 data

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 n genus
certificate.
-/
def candidate27KernelGrouped3542Genus1Q23N (i : Fin 25) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![1, 0, 1], ![1, 7, 13], ![1, 12, 4], ![1, 10, 17], ![1, 10, 9],
          ![1, 2, 15], ![0, 1, 4], ![0, 1, 8], ![1, 14, 15], ![1, 15, 20], ![1, 11, 7],
          ![1, 21, 11], ![1, 2, 7], ![1, 0, 20], ![1, 5, 1], ![1, 11, 8], ![1, 5, 11],
          ![1, 12, 0], ![1, 1, 17], ![1, 14, 13], ![1, 21, 9], ![1, 20, 4], ![1, 1, 16],
          ![1, 7, 0]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 w genus
certificate.
-/
def candidate27KernelGrouped3542Genus1Q23W (i : Fin 143) : Fin 3 → ℤ :=
  (#[![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![11, 17, 4],
          ![11, 17, 4], ![6, 15, 13], ![6, 15, 13], ![18, 6, 2], ![18, 6, 2], ![10, 6, 1],
          ![12, 21, 15], ![5, 1, 8], ![5, 1, 8], ![11, 8, 9], ![11, 8, 9], ![21, 15, 3],
          ![21, 15, 3], ![4, 12, 7], ![4, 12, 7], ![4, 2, 14], ![4, 2, 14], ![14, 10, 2],
          ![14, 10, 2], ![2, 5, 17], ![2, 5, 17], ![4, 10, 1], ![4, 10, 1], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![4, 16, 10], ![4, 16, 10], ![12, 1, 20],
          ![12, 1, 20], ![18, 22, 15], ![18, 22, 15], ![8, 4, 5], ![8, 4, 5], ![4, 5, 20],
          ![4, 5, 20], ![4, 8, 22], ![13, 17, 22], ![13, 17, 22], ![20, 17, 18],
          ![20, 17, 18], ![5, 1, 8], ![5, 1, 8], ![13, 4, 14], ![13, 4, 14], ![3, 12, 7],
          ![8, 4, 5], ![8, 4, 5], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![20, 4, 5], ![15, 14, 12], ![11, 17, 4], ![16, 18, 22],
          ![11, 17, 4], ![14, 10, 12], ![13, 21, 9], ![21, 18, 11], ![6, 1, 15],
          ![1, 7, 5], ![4, 10, 11], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![5, 15, 3], ![2, 6, 5], ![10, 19, 9], ![14, 19, 13], ![21, 9, 13], ![2, 8, 5],
          ![17, 20, 2], ![18, 20, 11], ![10, 20, 9], ![14, 19, 13], ![1, 18, 17],
          ![5, 15, 3], ![20, 15, 18], ![4, 10, 1], ![12, 13, 21], ![5, 15, 3],
          ![21, 9, 13], ![15, 9, 13], ![17, 1, 4], ![2, 16, 13], ![2, 16, 13],
          ![17, 7, 13], ![16, 17, 21], ![16, 17, 21], ![6, 18, 15], ![20, 14, 12],
          ![21, 10, 12], ![5, 21, 16], ![2, 5, 17], ![21, 9, 13], ![11, 10, 16],
          ![10, 2, 16], ![10, 2, 16], ![11, 19, 14], ![10, 19, 9], ![10, 19, 9],
          ![12, 13, 21], ![21, 15, 3], ![12, 15, 14], ![12, 9, 20], ![11, 14, 3],
          ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
          ![0, 0, 0], ![17, 8, 10], ![21, 15, 3], ![17, 5, 8], ![3, 9, 11], ![21, 8, 9],
          ![22, 4, 16], ![22, 5, 6]] :
        Array (Fin 3 → ℤ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 labels
part 0 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23LabelsPart0 : Array ℕ :=
  #[0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 18, 4, 13, 9, 21, 19, 11, 17, 2, 15,
    12, 20, 16, 23, 6, 5, 3, 14, 8, 10, 22, 0, 0, 0]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 labels
part 1 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23LabelsPart1 : Array ℕ :=
  #[0, 0, 0, 8, 4, 6, 11, 1, 15, 13, 21, 17, 19, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 20,
    11, 13, 10, 12, 3, 6, 19, 4, 15, 8, 11, 15, 14, 2, 22, 21, 22, 1, 18, 19, 16, 23, 14,
    1, 23, 2, 1, 1, 4, 23, 16, 21, 3, 14, 3, 23, 23, 8]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 labels
part 2 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23LabelsPart2 : Array ℕ :=
  #[8, 0, 0, 0, 0, 0, 0, 0, 2, 23, 14, 1, 1, 21, 21]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 labels
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Labels (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate27KernelGrouped3542Genus1Q23LabelsPart0
    | 1 => candidate27KernelGrouped3542Genus1Q23LabelsPart1
    | 2 => candidate27KernelGrouped3542Genus1Q23LabelsPart2
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 kind
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Kind (i : Fin 143) : Fin 25 :=
  ⟨candidate27KernelGrouped3542Genus1Q23Labels i.val % 25, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 cols
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Cols (i : Fin 25) : ℕ :=
  (#[0xfe0000000000ffc007e000007fe000001f, 0x180000320800000000800000008000000020,
          0x10000080080000000000001000000000040, 0x14000000400000000100000000000080,
          0x400002000000100000020000000100, 0x80000000000200, 0x800000200040000000000400,
          0x800, 0x180000008000000080400000000001000, 0x80000002000,
          0x100000000800000000004000, 0x10040000400000400000008000,
          0x200000000004000000010000, 0x80002000000040000020000,
          0x40008010040000000000200000000040000, 0x24000001000002000000080000,
          0x1004000000000000010000000100000, 0x10008000000800000200000,
          0x1000000000000000010000400000, 0x2001000010000000200000800000,
          0x20000000008000001000000, 0x600002000200000004000000100002000000,
          0x500000000001000000004000000, 0x20060848000000020000020000008000000,
          0x10000000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 tag
planes genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23TagPlanes : BitPlane.Words :=
  [0x7a0076b6aa354d003fc001a2fc800aaaaaa0, 0x7007c8db5f5d40031601b6361000cccccc0,
    0x66006ac58766aa00273012ee16000f0f0f00, 0x4018801007c3c0003480e064c00100ff000,
    0x62006384f70103003c001038b1001ff00000]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 factor
check genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23FactorCheck (i : Fin 143) : Bool :=
  decide
    (∀ a b : Fin 3,
      candidate27KernelGrouped3542Genus1Frames i a b % (23 : ℤ) =
        (candidate27KernelGrouped3542Genus1Q23W i a *
            candidate27KernelGrouped3542Genus1Q23N
              (candidate27KernelGrouped3542Genus1Q23Kind i) b) %
          (23 : ℤ))
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile0 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile1 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 8 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile2 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile3 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 24 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile4 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile5 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 40 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile6 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile7 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 56 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile8 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile9 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 72 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile10 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile11 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 88 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile12 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile13 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 104 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile14 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile15 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 120 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile16 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23FactorTile17 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23FactorCheck 3 136 = true := by
  decide +kernel
theorem candidate27KernelGrouped3542Genus1Q23FactorAll (i : Fin 143) :
    candidate27KernelGrouped3542Genus1Q23FactorCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped3542Genus1Q23FactorCheck)
      (depth := 3) (count := 18) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile0
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile1
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile2
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile3
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile4
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile5
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile6
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile7
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile8
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile9
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile10
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile11
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile12
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile13
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile14
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile15
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile16
  · exact candidate27KernelGrouped3542Genus1Q23FactorTile17

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 k genus
certificate.
-/
def candidate27KernelGrouped3542Genus1Q23K :
    GroupedFrameKernels 23 25 candidate27KernelGrouped3542Genus1Frames
    where
  normal := candidate27KernelGrouped3542Genus1Q23N
  weight := candidate27KernelGrouped3542Genus1Q23W
  kind := candidate27KernelGrouped3542Genus1Q23Kind
  column := candidate27KernelGrouped3542Genus1Q23Cols
  member :=
    groupedKernelMembers_of_label_planes candidate27KernelGrouped3542Genus1Q23TagPlanes
      candidate27KernelGrouped3542Genus1Q23Kind candidate27KernelGrouped3542Genus1Q23Cols
      (by decide +kernel) (by decide +kernel)
  factor i a b := of_decide_eq_true (candidate27KernelGrouped3542Genus1Q23FactorAll i) a b

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 000 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart000 : Array (ℕ) :=
  #[0x0, 0xfe0000000000ffc007e000007fe000081f, 0xfe0000000000ffc007e000007ff000001f,
    0xfe0000000000ffc007e000007ff000081f, 0xfe0000000000ffc007e000087fe000201f,
    0xfe0000000000ffc007e000087fe000281f, 0xfe0000000000ffc007e000087ff000201f,
    0xfe0000000000ffc007e080007fe000021f, 0xfe0000000000ffc007e080007fe0000a1f,
    0xfe0000000000ffc007e080007ff000021f, 0xfe0000000000ffc007e080087fe000221f,
    0xfe0000000001ffc807e000807fe020001f, 0xfe0000000001ffc807e000807fe020081f,
    0xfe0000000001ffc807e000807ff020001f, 0xfe0000000001ffc807e000887fe020201f,
    0xfe0000000001ffc807e080807fe020021f, 0xfe0000000002ffc007e008007fe100001f,
    0xfe0000000002ffc007e008007fe100081f, 0xfe0000000002ffc007e008007ff100001f,
    0xfe0000000002ffc007e008087fe100201f, 0xfe0000000002ffc007e088007fe100021f,
    0xfe0000000003ffc807e008807fe120001f, 0xfe0000000008ffc207e000047fe002001f,
    0xfe0000000008ffc207e000047fe002081f, 0xfe0000000008ffc207e000047ff002001f,
    0xfe0000000008ffc207e0000c7fe002201f, 0xfe0000000008ffc207e080047fe002021f,
    0xfe0000000009ffca07e000847fe022001f, 0xfe000000000affc207e008047fe102001f,
    0xfe0000000010ffc007e800007fe000401f, 0xfe0000000010ffc007e800007fe000481f,
    0xfe0000000010ffc007e800007ff000401f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 001 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart001 : Array (ℕ) :=
  #[0xfe0000000010ffc007e800087fe000601f, 0xfe0000000010ffc007e880007fe000421f,
    0xfe0000000011ffc807e800807fe020401f, 0xfe0000000012ffc007e808007fe100401f,
    0xfe0000000018ffc207e800047fe002401f, 0xfe0000000020ffc007e004007fe001001f,
    0xfe0000000020ffc007e004007fe001081f, 0xfe0000000020ffc007e004007ff001001f,
    0xfe0000000020ffc007e004087fe001201f, 0xfe0000000020ffc007e084007fe001021f,
    0xfe0000000021ffc807e004807fe021001f, 0xfe0000000022ffc007e00c007fe101001f,
    0xfe0000000028ffc207e004047fe003001f, 0xfe0000000030ffc007e804007fe001401f,
    0xfe0000000080ffc027e040007fe000041f, 0xfe0000000080ffc027e040007fe0000c1f,
    0xfe0000000080ffc027e040007ff000041f, 0xfe0000000080ffc027e040087fe000241f,
    0xfe0000000080ffc027e0c0007fe000061f, 0xfe0000000081ffc827e040807fe020041f,
    0xfe0000000082ffc027e048007fe100041f, 0xfe0000000088ffc227e040047fe002041f,
    0xfe0000000090ffc027e840007fe000441f, 0xfe00000000a0ffc027e044007fe001041f,
    0xfe0000001004ffc047e000407fe000801f, 0xfe0000001004ffc047e000407fe000881f,
    0xfe0000001004ffc047e000407ff000801f, 0xfe0000001004ffc047e000487fe000a01f,
    0xfe0000001004ffc047e080407fe000821f, 0xfe0000001005ffc847e000c07fe020801f,
    0xfe0000001006ffc047e008407fe100801f, 0xfe000000100cffc247e000447fe002801f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 002 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart002 : Array (ℕ) :=
  #[0xfe0000001014ffc047e800407fe000c01f, 0xfe0000001024ffc047e004407fe001801f,
    0xfe0000001084ffc067e040407fe000841f, 0xfe0000002400ffc107e002007fe008001f,
    0xfe0000002400ffc107e002007fe008081f, 0xfe0000002400ffc107e002007ff008001f,
    0xfe0000002400ffc107e002087fe008201f, 0xfe0000002400ffc107e082007fe008021f,
    0xfe0000002401ffc907e002807fe028001f, 0xfe0000002402ffc107e00a007fe108001f,
    0xfe0000002408ffc307e002047fe00a001f, 0xfe0000002410ffc107e802007fe008401f,
    0xfe0000002420ffc107e006007fe009001f, 0xfe0000002480ffc127e042007fe008041f,
    0xfe0000003404ffc147e002407fe008801f, 0xfe0000050000ffc007f000007fe400001f,
    0xfe0000050000ffc007f000007fe400081f, 0xfe0000050000ffc007f000007ff400001f,
    0xfe0000050000ffc007f000087fe400201f, 0xfe0000050000ffc007f080007fe400021f,
    0xfe0000050001ffc807f000807fe420001f, 0xfe0000050002ffc007f008007fe500001f,
    0xfe0000050008ffc207f000047fe402001f, 0xfe0000050010ffc007f800007fe400401f,
    0xfe0000050020ffc007f004007fe401001f, 0xfe0000050080ffc027f040007fe400041f,
    0xfe0000051004ffc047f000407fe400801f, 0xfe0000052400ffc107f002007fe408001f,
    0xfe0000100000ffc007e000017fe040001f, 0xfe0000100000ffc007e000017fe040081f,
    0xfe0000100000ffc007e000017ff040001f, 0xfe0000100000ffc007e000097fe040201f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 003 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart003 : Array (ℕ) :=
  #[0xfe0000100000ffc007e080017fe040021f, 0xfe0000100001ffc807e000817fe060001f,
    0xfe0000100002ffc007e008017fe140001f, 0xfe0000100008ffc207e000057fe042001f,
    0xfe0000100010ffc007e800017fe040401f, 0xfe0000100020ffc007e004017fe041001f,
    0xfe0000100080ffc027e040017fe040041f, 0xfe0000101004ffc047e000417fe040801f,
    0xfe0000102400ffc107e002017fe048001f, 0xfe0000150000ffc007f000017fe440001f,
    0xfe0000200100ffd007e000207fe080001f, 0xfe0000200100ffd007e000207fe080081f,
    0xfe0000200100ffd007e000207ff080001f, 0xfe0000200100ffd007e000287fe080201f,
    0xfe0000200100ffd007e080207fe080021f, 0xfe0000200101ffd807e000a07fe0a0001f,
    0xfe0000200102ffd007e008207fe180001f, 0xfe0000200108ffd207e000247fe082001f,
    0xfe0000200110ffd007e800207fe080401f, 0xfe0000200120ffd007e004207fe081001f,
    0xfe0000200180ffd027e040207fe080041f, 0xfe0000201104ffd047e000607fe080801f,
    0xfe0000202500ffd107e002207fe088001f, 0xfe0000250100ffd007f000207fe480001f,
    0xfe0000300100ffd007e000217fe0c0001f, 0xfe0040000200ffc017e000027fe000011f,
    0xfe0040000200ffc017e000027fe000091f, 0xfe0040000200ffc017e000027ff000011f,
    0xfe0040000200ffc017e0000a7fe000211f, 0xfe0040000200ffc017e080027fe000031f,
    0xfe0040000201ffc817e000827fe020011f, 0xfe0040000202ffc017e008027fe100011f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 004 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart004 : Array (ℕ) :=
  #[0xfe0040000208ffc217e000067fe002011f, 0xfe0040000210ffc017e800027fe000411f,
    0xfe0040000220ffc017e004027fe001011f, 0xfe0040000280ffc037e040027fe000051f,
    0xfe0040001204ffc057e000427fe000811f, 0xfe0040002600ffc117e002027fe008011f,
    0xfe0040050200ffc017f000027fe400011f, 0xfe0040100200ffc017e000037fe040011f,
    0xfe0040200300ffd017e000227fe080011f, 0xfe0100400000ffc007e010007fe010001f,
    0xfe0100400000ffc007e010007fe010081f, 0xfe0100400000ffc007e010007ff010001f,
    0xfe0100400000ffc007e010087fe010201f, 0xfe0100400000ffc007e090007fe010021f,
    0xfe0100400001ffc807e010807fe030001f, 0xfe0100400002ffc007e018007fe110001f,
    0xfe0100400008ffc207e010047fe012001f, 0xfe0100400010ffc007e810007fe010401f,
    0xfe0100400020ffc007e014007fe011001f, 0xfe0100400080ffc027e050007fe010041f,
    0xfe0100401004ffc047e010407fe010801f, 0xfe0100402400ffc107e012007fe018001f,
    0xfe0100450000ffc007f010007fe410001f, 0xfe0100500000ffc007e010017fe050001f,
    0xfe0100600100ffd007e010207fe090001f, 0xfe0140400200ffc017e010027fe010011f,
    0xfe1400000040ffc007e100007fe000009f, 0xfe1400000040ffc007e100007fe000089f,
    0xfe1400000040ffc007e100007ff000009f, 0xfe1400000040ffc007e100087fe000209f,
    0xfe1400000040ffc007e180007fe000029f, 0xfe1400000041ffc807e100807fe020009f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 005 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart005 : Array (ℕ) :=
  #[0xfe1400000042ffc007e108007fe100009f, 0xfe1400000048ffc207e100047fe002009f,
    0xfe1400000050ffc007e900007fe000409f, 0xfe1400000060ffc007e104007fe001009f,
    0xfe14000000c0ffc027e140007fe000049f, 0xfe1400001044ffc047e100407fe000809f,
    0xfe1400002440ffc107e102007fe008009f, 0xfe1400050040ffc007f100007fe400009f,
    0xfe1400100040ffc007e100017fe040009f, 0xfe1400200140ffd007e100207fe080009f,
    0xfe1440000240ffc017e100027fe000019f, 0xfe1500400040ffc007e110007fe010009f,
    0xff8000000800ffc00fe400007fe000101f, 0xff8000000800ffc00fe400007fe000181f,
    0xff8000000800ffc00fe400007ff000101f, 0xff8000000800ffc00fe400087fe000301f,
    0xff8000000800ffc00fe480007fe000121f, 0xff8000000801ffc80fe400807fe020101f,
    0xff8000000802ffc00fe408007fe100101f, 0xff8000000808ffc20fe400047fe002101f,
    0xff8000000810ffc00fec00007fe000501f, 0xff8000000820ffc00fe404007fe001101f,
    0xff8000000880ffc02fe440007fe000141f, 0xff8000001804ffc04fe400407fe000901f,
    0xff8000002c00ffc10fe402007fe008101f, 0xff8000050800ffc00ff400007fe400101f,
    0xff8000100800ffc00fe400017fe040101f, 0xff8000200900ffd00fe400207fe080101f,
    0xff8040000a00ffc01fe400027fe000111f, 0xff8100400800ffc00fe410007fe010101f,
    0xff9400000840ffc00fe500007fe000109f, 0x1fe0008008000ffc007e001007fe000005f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 006 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart006 : Array (ℕ) :=
  #[0x1fe0008008000ffc007e001007fe000085f, 0x1fe0008008000ffc007e001007ff000005f,
    0x1fe0008008000ffc007e001087fe000205f, 0x1fe0008008000ffc007e081007fe000025f,
    0x1fe0008008001ffc807e001807fe020005f, 0x1fe0008008002ffc007e009007fe100005f,
    0x1fe0008008008ffc207e001047fe002005f, 0x1fe0008008010ffc007e801007fe000405f,
    0x1fe0008008020ffc007e005007fe001005f, 0x1fe0008008080ffc027e041007fe000045f,
    0x1fe0008009004ffc047e001407fe000805f, 0x1fe000800a400ffc107e003007fe008005f,
    0x1fe0008058000ffc007f001007fe400005f, 0x1fe0008108000ffc007e001017fe040005f,
    0x1fe0008208100ffd007e001207fe080005f, 0x1fe0048008200ffc017e001027fe000015f,
    0x1fe0108408000ffc007e011007fe010005f, 0x1fe1408008040ffc007e101007fe00000df,
    0x1ff8008008800ffc00fe401007fe000105f, 0x2fe6084800000ffe007e020007fe800001f,
    0x2fe6084800000ffe007e020007fe800081f, 0x2fe6084800000ffe007e020007ff800001f,
    0x2fe6084800000ffe007e020087fe800201f, 0x2fe6084800000ffe007e0a0007fe800021f,
    0x2fe6084800001ffe807e020807fe820001f, 0x2fe6084800002ffe007e028007fe900001f,
    0x2fe6084800008ffe207e020047fe802001f, 0x2fe6084800010ffe007e820007fe800401f,
    0x2fe6084800020ffe007e024007fe801001f, 0x2fe6084800080ffe027e060007fe800041f,
    0x2fe6084801004ffe047e020407fe800801f, 0x2fe6084802400ffe107e022007fe808001f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 007 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart007 : Array (ℕ) :=
  #[0x2fe6084850000ffe007f020007fec00001f, 0x2fe6084900000ffe007e020017fe840001f,
    0x2fe6084a00100fff007e020207fe880001f, 0x2fe60c4800200ffe017e020027fe800011f,
    0x2fe6184c00000ffe007e030007fe810001f, 0x2fe7484800040ffe007e120007fe800009f,
    0x2ffe084800800ffe00fe420007fe800101f, 0x3fe608c808000ffe007e021007fe800005f,
    0x4fe0801004000ffc007e200007fe004001f, 0x4fe0801004000ffc007e200007fe004081f,
    0x4fe0801004000ffc007e200007ff004001f, 0x4fe0801004000ffc007e200087fe004201f,
    0x4fe0801004000ffc007e280007fe004021f, 0x4fe0801004001ffc807e200807fe024001f,
    0x4fe0801004002ffc007e208007fe104001f, 0x4fe0801004008ffc207e200047fe006001f,
    0x4fe0801004010ffc007ea00007fe004401f, 0x4fe0801004020ffc007e204007fe005001f,
    0x4fe0801004080ffc027e240007fe004041f, 0x4fe0801005004ffc047e200407fe004801f,
    0x4fe0801006400ffc107e202007fe00c001f, 0x4fe0801054000ffc007f200007fe404001f,
    0x4fe0801104000ffc007e200017fe044001f, 0x4fe0801204100ffd007e200207fe084001f,
    0x4fe0841004200ffc017e200027fe004011f, 0x4fe0901404000ffc007e210007fe014001f,
    0x4fe1c01004040ffc007e300007fe004009f, 0x4ff8801004800ffc00fe600007fe004101f,
    0x5fe080900c000ffc007e201007fe004005f, 0x6fe6885804000ffe007e220007fe804001f,
    0x18fe0032080000ffc087e00000ffe000003f, 0x18fe0032080000ffc087e00000ffe000083f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 008 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart008 : Array (ℕ) :=
  #[0x18fe0032080000ffc087e00000fff000003f, 0x18fe0032080000ffc087e00008ffe000203f,
    0x18fe0032080000ffc087e08000ffe000023f, 0x18fe0032080001ffc887e00080ffe020003f,
    0x18fe0032080002ffc087e00800ffe100003f, 0x18fe0032080008ffc287e00004ffe002003f,
    0x18fe0032080010ffc087e80000ffe000403f, 0x18fe0032080020ffc087e00400ffe001003f,
    0x18fe0032080080ffc0a7e04000ffe000043f, 0x18fe0032081004ffc0c7e00040ffe000803f,
    0x18fe0032082400ffc187e00200ffe008003f, 0x18fe00320d0000ffc087f00000ffe400003f,
    0x18fe0032180000ffc087e00001ffe040003f, 0x18fe0032280100ffd087e00020ffe080003f,
    0x18fe0072080200ffc097e00002ffe000013f, 0x18fe0132480000ffc087e01000ffe010003f,
    0x18fe1432080040ffc087e10000ffe00000bf, 0x18ff8032080800ffc08fe40000ffe000103f,
    0x19fe003a088000ffc087e00100ffe000007f, 0x1afe60b6880000ffe087e02000ffe800003f,
    0x1cfe0833084000ffc087e20000ffe004003f, 0x60fe0200020000ffc407e000107fe200001f,
    0x60fe0200020000ffc407e000107fe200081f, 0x60fe0200020000ffc407e000107ff200001f,
    0x60fe0200020000ffc407e000187fe200201f, 0x60fe0200020000ffc407e080107fe200021f,
    0x60fe0200020001ffcc07e000907fe220001f, 0x60fe0200020002ffc407e008107fe300001f,
    0x60fe0200020008ffc607e000147fe202001f, 0x60fe0200020010ffc407e800107fe200401f,
    0x60fe0200020020ffc407e004107fe201001f, 0x60fe0200020080ffc427e040107fe200041f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
part 009 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ValPart009 : Array (ℕ) :=
  #[0x60fe0200021004ffc447e000507fe200801f, 0x60fe0200022400ffc507e002107fe208001f,
    0x60fe0200070000ffc407f000107fe600001f, 0x60fe0200120000ffc407e000117fe240001f,
    0x60fe0200220100ffd407e000307fe280001f, 0x60fe0240020200ffc417e000127fe200011f,
    0x60fe0300420000ffc407e010107fe210001f, 0x60fe1600020040ffc407e100107fe200009f,
    0x60ff8200020800ffc40fe400107fe200101f, 0x61fe0208028000ffc407e001107fe200005f,
    0x62fe6284820000ffe407e020107fea00001f, 0x64fe0a01024000ffc407e200107fe204001f,
    0x78fe02320a0000ffc487e00010ffe200003f]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 val
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Val (i : Fin 301) : ℕ :=
  let block : Array (ℕ) :=
    if i.val < 160 then
      if i.val < 64 then
        if i.val < 32 then candidate27KernelGrouped3542Genus1Q23ValPart000
        else candidate27KernelGrouped3542Genus1Q23ValPart001
      else
        if i.val < 96 then candidate27KernelGrouped3542Genus1Q23ValPart002
        else
          if i.val < 128 then candidate27KernelGrouped3542Genus1Q23ValPart003
          else candidate27KernelGrouped3542Genus1Q23ValPart004
    else
      if i.val < 224 then
        if i.val < 192 then candidate27KernelGrouped3542Genus1Q23ValPart005
        else candidate27KernelGrouped3542Genus1Q23ValPart006
      else
        if i.val < 256 then candidate27KernelGrouped3542Genus1Q23ValPart007
        else
          if i.val < 288 then candidate27KernelGrouped3542Genus1Q23ValPart008
          else candidate27KernelGrouped3542Genus1Q23ValPart009
  block.getD (i.val % 32) 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 000 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart000 : Array (List (Fin 25)) :=
  #[[], [0, 7], [0, 24], [0, 7, 24], [0, 9], [0, 7, 9], [0, 9, 24], [0, 5], [0, 5, 7],
    [0, 5, 24], [0, 5, 9], [0, 17], [0, 7, 17], [0, 17, 24], [0, 9, 17], [0, 5, 17],
    [0, 20], [0, 7, 20], [0, 20, 24], [0, 9, 20], [0, 5, 20], [0, 17, 20], [0, 13],
    [0, 7, 13], [0, 13, 24], [0, 9, 13], [0, 5, 13], [0, 13, 17], [0, 13, 20], [0, 10],
    [0, 7, 10], [0, 10, 24]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 001 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart001 : Array (List (Fin 25)) :=
  #[[0, 9, 10], [0, 5, 10], [0, 10, 17], [0, 10, 20], [0, 10, 13], [0, 12], [0, 7, 12],
    [0, 12, 24], [0, 9, 12], [0, 5, 12], [0, 12, 17], [0, 12, 20], [0, 12, 13],
    [0, 10, 12], [0, 6], [0, 6, 7], [0, 6, 24], [0, 6, 9], [0, 5, 6], [0, 6, 17],
    [0, 6, 20], [0, 6, 13], [0, 6, 10], [0, 6, 12], [0, 11], [0, 7, 11], [0, 11, 24],
    [0, 9, 11], [0, 5, 11], [0, 11, 17], [0, 11, 20], [0, 11, 13]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 002 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart002 : Array (List (Fin 25)) :=
  #[[0, 10, 11], [0, 11, 12], [0, 6, 11], [0, 15], [0, 7, 15], [0, 15, 24], [0, 9, 15],
    [0, 5, 15], [0, 15, 17], [0, 15, 20], [0, 13, 15], [0, 10, 15], [0, 12, 15],
    [0, 6, 15], [0, 11, 15], [0, 22], [0, 7, 22], [0, 22, 24], [0, 9, 22], [0, 5, 22],
    [0, 17, 22], [0, 20, 22], [0, 13, 22], [0, 10, 22], [0, 12, 22], [0, 6, 22],
    [0, 11, 22], [0, 15, 22], [0, 18], [0, 7, 18], [0, 18, 24], [0, 9, 18]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 003 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart003 : Array (List (Fin 25)) :=
  #[[0, 5, 18], [0, 17, 18], [0, 18, 20], [0, 13, 18], [0, 10, 18], [0, 12, 18],
    [0, 6, 18], [0, 11, 18], [0, 15, 18], [0, 18, 22], [0, 19], [0, 7, 19], [0, 19, 24],
    [0, 9, 19], [0, 5, 19], [0, 17, 19], [0, 19, 20], [0, 13, 19], [0, 10, 19],
    [0, 12, 19], [0, 6, 19], [0, 11, 19], [0, 15, 19], [0, 19, 22], [0, 18, 19], [0, 4],
    [0, 4, 7], [0, 4, 24], [0, 4, 9], [0, 4, 5], [0, 4, 17], [0, 4, 20]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 004 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart004 : Array (List (Fin 25)) :=
  #[[0, 4, 13], [0, 4, 10], [0, 4, 12], [0, 4, 6], [0, 4, 11], [0, 4, 15], [0, 4, 22],
    [0, 4, 18], [0, 4, 19], [0, 16], [0, 7, 16], [0, 16, 24], [0, 9, 16], [0, 5, 16],
    [0, 16, 17], [0, 16, 20], [0, 13, 16], [0, 10, 16], [0, 12, 16], [0, 6, 16],
    [0, 11, 16], [0, 15, 16], [0, 16, 22], [0, 16, 18], [0, 16, 19], [0, 4, 16], [0, 3],
    [0, 3, 7], [0, 3, 24], [0, 3, 9], [0, 3, 5], [0, 3, 17]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 005 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart005 : Array (List (Fin 25)) :=
  #[[0, 3, 20], [0, 3, 13], [0, 3, 10], [0, 3, 12], [0, 3, 6], [0, 3, 11], [0, 3, 15],
    [0, 3, 22], [0, 3, 18], [0, 3, 19], [0, 3, 4], [0, 3, 16], [0, 8], [0, 7, 8],
    [0, 8, 24], [0, 8, 9], [0, 5, 8], [0, 8, 17], [0, 8, 20], [0, 8, 13], [0, 8, 10],
    [0, 8, 12], [0, 6, 8], [0, 8, 11], [0, 8, 15], [0, 8, 22], [0, 8, 18], [0, 8, 19],
    [0, 4, 8], [0, 8, 16], [0, 3, 8], [0, 2]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 006 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart006 : Array (List (Fin 25)) :=
  #[[0, 2, 7], [0, 2, 24], [0, 2, 9], [0, 2, 5], [0, 2, 17], [0, 2, 20], [0, 2, 13],
    [0, 2, 10], [0, 2, 12], [0, 2, 6], [0, 2, 11], [0, 2, 15], [0, 2, 22], [0, 2, 18],
    [0, 2, 19], [0, 2, 4], [0, 2, 16], [0, 2, 3], [0, 2, 8], [0, 23], [0, 7, 23],
    [0, 23, 24], [0, 9, 23], [0, 5, 23], [0, 17, 23], [0, 20, 23], [0, 13, 23],
    [0, 10, 23], [0, 12, 23], [0, 6, 23], [0, 11, 23], [0, 15, 23]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 007 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart007 : Array (List (Fin 25)) :=
  #[[0, 22, 23], [0, 18, 23], [0, 19, 23], [0, 4, 23], [0, 16, 23], [0, 3, 23],
    [0, 8, 23], [0, 2, 23], [0, 14], [0, 7, 14], [0, 14, 24], [0, 9, 14], [0, 5, 14],
    [0, 14, 17], [0, 14, 20], [0, 13, 14], [0, 10, 14], [0, 12, 14], [0, 6, 14],
    [0, 11, 14], [0, 14, 15], [0, 14, 22], [0, 14, 18], [0, 14, 19], [0, 4, 14],
    [0, 14, 16], [0, 3, 14], [0, 8, 14], [0, 2, 14], [0, 14, 23], [0, 1], [0, 1, 7]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 008 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart008 : Array (List (Fin 25)) :=
  #[[0, 1, 24], [0, 1, 9], [0, 1, 5], [0, 1, 17], [0, 1, 20], [0, 1, 13], [0, 1, 10],
    [0, 1, 12], [0, 1, 6], [0, 1, 11], [0, 1, 15], [0, 1, 22], [0, 1, 18], [0, 1, 19],
    [0, 1, 4], [0, 1, 16], [0, 1, 3], [0, 1, 8], [0, 1, 2], [0, 1, 23], [0, 1, 14],
    [0, 21], [0, 7, 21], [0, 21, 24], [0, 9, 21], [0, 5, 21], [0, 17, 21], [0, 20, 21],
    [0, 13, 21], [0, 10, 21], [0, 12, 21], [0, 6, 21]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
part 009 genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23ActivePart009 : Array (List (Fin 25)) :=
  #[[0, 11, 21], [0, 15, 21], [0, 21, 22], [0, 18, 21], [0, 19, 21], [0, 4, 21],
    [0, 16, 21], [0, 3, 21], [0, 8, 21], [0, 2, 21], [0, 21, 23], [0, 14, 21], [0, 1, 21]]

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 active
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Active (i : Fin 301) : List (Fin 25) :=
  let block : Array (List (Fin 25)) :=
    if i.val < 160 then
      if i.val < 64 then
        if i.val < 32 then candidate27KernelGrouped3542Genus1Q23ActivePart000
        else candidate27KernelGrouped3542Genus1Q23ActivePart001
      else
        if i.val < 96 then candidate27KernelGrouped3542Genus1Q23ActivePart002
        else
          if i.val < 128 then candidate27KernelGrouped3542Genus1Q23ActivePart003
          else candidate27KernelGrouped3542Genus1Q23ActivePart004
    else
      if i.val < 224 then
        if i.val < 192 then candidate27KernelGrouped3542Genus1Q23ActivePart005
        else candidate27KernelGrouped3542Genus1Q23ActivePart006
      else
        if i.val < 256 then candidate27KernelGrouped3542Genus1Q23ActivePart007
        else
          if i.val < 288 then candidate27KernelGrouped3542Genus1Q23ActivePart008
          else candidate27KernelGrouped3542Genus1Q23ActivePart009
  block.getD (i.val % 32) []

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23
coverage check genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23CoverageCheck (i : Fin 301) : Bool :=
  (candidate27KernelGrouped3542Genus1Q23Val i &&&
      groupedKernelUnion candidate27KernelGrouped3542Genus1Q23Cols
        (candidate27KernelGrouped3542Genus1Q23Active i)) ==
    candidate27KernelGrouped3542Genus1Q23Val i
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile0 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile1 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 16 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile2 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 32 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile3 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 48 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile4 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 64 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile5 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 80 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile6 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 96 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile7 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 112 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile8 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 128 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile9 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 144 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile10 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 160 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile11 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 176 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile12 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 192 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile13 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 208 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile14 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 224 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile15 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 240 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile16 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 256 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile17 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 272 = true := by
  decide +kernel
private theorem candidate27KernelGrouped3542Genus1Q23CoverageTile18 :
    finiteBoolTile candidate27KernelGrouped3542Genus1Q23CoverageCheck 4 288 = true := by
  decide +kernel
theorem candidate27KernelGrouped3542Genus1Q23CoverageAll (i : Fin 301) :
    candidate27KernelGrouped3542Genus1Q23CoverageCheck i = true :=
  by
  apply
    forall_fin_of_bool_tiles (p := candidate27KernelGrouped3542Genus1Q23CoverageCheck)
      (depth := 4) (count := 19) (by decide)
  intro t
  fin_cases t
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile0
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile1
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile2
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile3
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile4
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile5
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile6
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile7
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile8
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile9
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile10
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile11
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile12
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile13
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile14
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile15
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile16
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile17
  · exact candidate27KernelGrouped3542Genus1Q23CoverageTile18

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 m genus
certificate.
-/
def candidate27KernelGrouped3542Genus1Q23M :
    GroupedKernelMasks candidate27KernelGrouped3542Genus1Q23K 301
    where
  mask := candidate27KernelGrouped3542Genus1Q23Val
  active := candidate27KernelGrouped3542Genus1Q23Active
  covered i := beq_iff_eq.mp (candidate27KernelGrouped3542Genus1Q23CoverageAll i)

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 words
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x7b800000,
            0x0000000000004280089000014e00000007e000034c00f0628023288188a800ad],
          freelyPackedNat%[0x5a801060,
            0x0619d93600004adc0000000000000025202827300240440b00134232a001a032],
          freelyPackedNat%[0x4c928000,
            0x082c7c00000035d9c0057a480000001f9f443000e400002a8003b03000003820],
          freelyPackedNat%[0x6c0,
            0x07d8001c2c000013d24003fc0e77620000000000000000940ec4aee0000144dd],
          freelyPackedNat%[0xf8000,
            0x0000cc9725000000050003bc008d5d80000c26e002240042800000045169b200],
          freelyPackedNat%[0x1c0009a0,
            0x000204004f840105aab0000000000000000da239a9f000003322c155b8000110],
          freelyPackedNat%[0x44009,
            0xd20b2400007ec74000000000000024445a8000000230a300068de00000011efc],
          freelyPackedNat%[0x4c0006b0,
            0x23847000df212b000bf43244009f02bc40000000000000000021e00002f0a671],
          freelyPackedNat%[0x2c800f,
            0x4079d000a52b000f91e8480016000031c0000002e000008a801eaaa003585608],
          freelyPackedNat%[0x309cf60,
            0xd09008071718024d83a752b8308b0f915aa9c60c1800c0000000000720000000],
          freelyPackedNat%[0x67840000,
            0x000ad801045300000930014852750038c0000123a40000002c65200000020051],
          freelyPackedNat%[0x50800000,
            0x024801ceeb1bc880000000007a7d89800003c54802420011000325800001f200],
          freelyPackedNat%[0x4a84dfc0,
            0x0004a9667f00000002f68a380000740009c00051cc0057004357a000f0000000],
          freelyPackedNat%[0x1da0,
            0x0501e400001705c01070d800b20000001a40000001080093bb0d6db000000000],
          freelyPackedNat%[0x30002,
            0x136930011b0000172f200000009072800000096000004664001bc004b0016072],
          freelyPackedNat%[0x32d680,
            0x00a38a1864301e0c49743970cce12e97cca687b18d74613499e46cd544399400],
          freelyPackedNat%[0x498000,
            0x06c00000001a100dcc600002290b002900000000023400000000080003cd1826],
          2861754095306796721242112] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 at
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23At (n : ℕ) : Fin 301 :=
  ⟨(((candidate27KernelGrouped3542Genus1Q23Words (n / 32)) >>> (9 * (n % 32))) % 512) %
      301,
    Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the candidate 27 kernel grouped 3542 genus 1 q 23 id
genus certificate.
-/
def candidate27KernelGrouped3542Genus1Q23Id : SplitPrimeChart 23 → Fin 301
  | .inl (a, b) => candidate27KernelGrouped3542Genus1Q23At (23 * a.val + b.val)
  | .inr (.inl z) => candidate27KernelGrouped3542Genus1Q23At (529 + z.val)
  | .inr (.inr b) => candidate27KernelGrouped3542Genus1Q23At (if b then 552 else 553)

end Freely290
