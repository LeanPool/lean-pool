/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.C27ResidualGenus520Member0Frames
public import LeanPool.Freely290.C27ResidualGenus520Member0Classes
public import LeanPool.Freely290.GroupedFrameKernels
public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.GroupedFrameBases
public import LeanPool.Freely290.GroupedResidueOrbits016
public import LeanPool.Freely290.TiledFiniteBool

/-! # C27 residual genus 520 member 0 q16 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 basis genus
certificate.
-/
def c27ResidualGenus520Member0Q16Basis (r : Fin 16) : Matrix (Fin 3) (Fin 3) ℤ :=
  (#[![![0, 0, 0], ![8, 8, 8], ![0, 0, 8]], ![![0, 0, 8], ![8, 8, 12], ![0, 0, 8]],
          ![![10, 10, 2], ![5, 5, 9], ![13, 13, 1]],
          ![![10, 6, 4], ![5, 11, 2], ![13, 3, 2]],
          ![![2, 10, 10], ![6, 14, 14], ![15, 11, 3]],
          ![![2, 6, 4], ![6, 2, 12], ![15, 5, 14]], ![![8, 8, 8], ![8, 8, 8], ![4, 4, 4]],
          ![![8, 8, 0], ![8, 8, 0], ![4, 12, 8]],
          ![![10, 10, 2], ![1, 9, 13], ![1, 9, 13]],
          ![![10, 6, 4], ![1, 7, 2], ![1, 7, 2]],
          ![![14, 6, 6], ![10, 2, 2], ![15, 3, 11]],
          ![![14, 10, 12], ![10, 14, 4], ![15, 13, 6]],
          ![![4, 4, 4], ![14, 6, 6], ![12, 12, 12]],
          ![![4, 12, 8], ![14, 10, 12], ![12, 4, 8]],
          ![![4, 4, 4], ![14, 14, 6], ![12, 12, 12]],
          ![![4, 12, 8], ![14, 2, 12], ![12, 4, 8]]] :
        Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
    r.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 weight genus
certificate.
-/
def c27ResidualGenus520Member0Q16Weight (r : Fin 34) : Matrix (Fin 3) (Fin 3) ℤ :=
  (if r.val < 17 then
    (#[![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 1], ![0, 1, 0], ![0, 0, 1]],
            ![![0, 0, 2], ![0, 0, 9], ![0, 0, 1]], ![![0, 0, 2], ![0, 0, 9], ![0, 0, 1]],
            ![![0, 0, 14], ![0, 0, 10], ![0, 0, 1]],
            ![![0, 0, 14], ![0, 0, 10], ![0, 0, 1]],
            ![![0, 0, 2], ![0, 0, 2], ![0, 0, 1]], ![![0, 0, 2], ![0, 0, 2], ![0, 0, 1]],
            ![![0, 0, 10], ![0, 0, 1], ![0, 0, 1]],
            ![![0, 0, 10], ![0, 0, 1], ![0, 0, 1]], ![![0, 0, 2], ![0, 0, 6], ![0, 0, 1]],
            ![![0, 0, 2], ![0, 0, 6], ![0, 0, 1]], ![![0, 0, 6], ![0, 0, 15], ![0, 0, 2]],
            ![![0, 0, 6], ![0, 0, 15], ![0, 0, 2]], ![![0, 0, 3], ![0, 1, 0], ![0, 0, 1]],
            ![![0, 0, 3], ![0, 1, 0], ![0, 0, 1]],
            ![![0, 0, 6], ![0, 0, 9], ![0, 0, 10]]] :
          Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
      r.val 0
  else
    (#[![![0, 0, 6], ![0, 0, 9], ![0, 0, 10]], ![![0, 0, 14], ![0, 0, 5], ![0, 0, 2]],
            ![![0, 0, 14], ![0, 0, 5], ![0, 0, 2]], ![![0, 0, 3], ![0, 1, 0], ![0, 0, 1]],
            ![![0, 0, 3], ![0, 1, 0], ![0, 0, 1]],
            ![![0, 0, 10], ![0, 0, 15], ![0, 0, 15]],
            ![![0, 0, 10], ![0, 0, 15], ![0, 0, 15]],
            ![![0, 0, 3], ![0, 1, 3], ![0, 0, 1]], ![![0, 0, 3], ![0, 1, 3], ![0, 0, 1]],
            ![![0, 0, 2], ![0, 0, 1], ![0, 0, 2]], ![![0, 0, 2], ![0, 0, 1], ![0, 0, 2]],
            ![![0, 0, 2], ![0, 0, 2], ![0, 0, 3]], ![![0, 0, 2], ![0, 0, 2], ![0, 0, 3]],
            ![![0, 0, 14], ![0, 0, 9], ![0, 0, 10]],
            ![![0, 0, 14], ![0, 0, 9], ![0, 0, 10]],
            ![![0, 0, 6], ![0, 0, 9], ![0, 0, 9]],
            ![![0, 0, 6], ![0, 0, 9], ![0, 0, 9]]] :
          Array (Matrix (Fin 3) (Fin 3) ℤ)).getD
      (r.val - 17) 0)

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 labels genus
certificate.
-/
def c27ResidualGenus520Member0Q16Labels (j : ℕ) : ℕ :=
  (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 8, 9, 12, 13, 11, 10, 8, 9, 14, 15, 8, 9, 15,
          14, 6, 7, 6, 7, 8, 9, 10, 11] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 kind genus
certificate.
-/
def c27ResidualGenus520Member0Q16Kind (i : Fin 34) : Fin 16 :=
  ⟨c27ResidualGenus520Member0Q16Labels i.val % 16, Nat.mod_lt _ (by decide)⟩

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 cols genus
certificate.
-/
def c27ResidualGenus520Member0Q16Cols (i : Fin 16) : ℕ :=
  (#[0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x14000040, 0x28000080, 0x40441100, 0x80882200,
          0x100020400, 0x200010800, 0x4000, 0x8000, 0x2100000, 0x1200000] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 k genus
certificate.
-/
def c27ResidualGenus520Member0Q16K :
    GroupedFrameBases 16 16 c27ResidualGenus520Member0Frames
    where
  basis := c27ResidualGenus520Member0Q16Basis
  weight := c27ResidualGenus520Member0Q16Weight
  kind := c27ResidualGenus520Member0Q16Kind
  column := c27ResidualGenus520Member0Q16Cols
  member := by decide +kernel
  factor := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 val genus
certificate.
-/
def c27ResidualGenus520Member0Q16Val (i : Fin 26) : ℕ :=
  (#[0x0, 0x2, 0x16104054, 0x292080a8, 0x3c00c0f1, 0x3d2040d9, 0x3e1080e5, 0x3f3000cd,
          0x56545150, 0x7e5491e1, 0x7f7411c9, 0xa9a8a2a0, 0xbda862d1, 0xbfb822c5,
          0xfffc33c1, 0x116124444, 0x13c02c4e1, 0x13d2244c9, 0x156565540, 0x1bdaa66c1,
          0x229218888, 0x23c01c8d1, 0x23e1188c5, 0x27e5599c1, 0x2a9a9aa80, 0x33c03ccc1] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 active genus
certificate.
-/
def c27ResidualGenus520Member0Q16Active (i : Fin 26) : List (Fin 16) :=
  (#[[], [1], [2, 4, 6, 12, 14], [3, 5, 7, 13, 15], [0, 4, 5, 6, 7, 12, 13],
          [0, 3, 4, 6, 7, 12, 15], [0, 2, 5, 6, 7, 13, 14], [0, 2, 3, 6, 7, 14, 15],
          [4, 6, 8, 12, 14], [0, 5, 6, 7, 8, 13, 14], [0, 3, 6, 7, 8, 14, 15],
          [5, 7, 9, 13, 15], [0, 4, 6, 7, 9, 12, 15], [0, 2, 6, 7, 9, 14, 15],
          [0, 6, 7, 8, 9, 14, 15], [2, 6, 10, 12, 14], [0, 5, 6, 7, 10, 12, 13],
          [0, 3, 6, 7, 10, 12, 15], [6, 8, 10, 12, 14], [0, 6, 7, 9, 10, 12, 15],
          [3, 7, 11, 13, 15], [0, 4, 6, 7, 11, 12, 13], [0, 2, 6, 7, 11, 13, 14],
          [0, 6, 7, 8, 11, 13, 14], [7, 9, 11, 13, 15], [0, 6, 7, 10, 11, 12, 13]] :
        Array (List (Fin 16))).getD
    i.val []

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 m genus
certificate.
-/
def c27ResidualGenus520Member0Q16M : GroupedBasisMasks c27ResidualGenus520Member0Q16K 26
    where
  mask := c27ResidualGenus520Member0Q16Val
  active := c27ResidualGenus520Member0Q16Active
  covered := by decide +kernel

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 words genus
certificate.
-/
def c27ResidualGenus520Member0Q16Words (j : ℕ) : ℕ :=
  (#[4083419556832412770526266472159193858048,
          1427248034317554798363158624962546261464973312,
          1428641489363946062392469469419296425005548548,
          2096270049991431089644140743080276728018371584,
          1429425499854255234103214323266992494582170631,
          1427248332064625853913514771822776730108560384,
          1428641490028560060284322923361732559786476569,
          1784059617212286319397091810649134928452649984,
          1428728601566801785955341451950283803191149582,
          446213784992861303815412320830464, 0, 720576318336401408, 0,
          479118403392178722128852012143342988034400, 0, 885443821091174744064,
          113337660279999940263936, 4181389724724491839037947176121567782371328, 24] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the c 27 residual genus 520 member 0 q 16 id genus
certificate.
-/
def c27ResidualGenus520Member0Q16Id (j : Fin 596) : Fin 26 :=
  ⟨(((c27ResidualGenus520Member0Q16Words (j.val / 32)) >>> (5 * (j.val % 32))) % 32) % 26,
    Nat.mod_lt _ (by decide)⟩

end Freely290
