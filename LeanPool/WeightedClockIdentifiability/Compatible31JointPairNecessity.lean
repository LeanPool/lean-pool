/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.Compatible31NumeratorSources

/-!
# DRE20 (20.15): one common rank-one pair forces the joint residual

This is the polynomial pair identity before the source's elimination of `r`
and `v`.  The rank-one factorization and the exact extracted singleton/pair
invariants are premises.  A later physical wrapper must obtain them from the
actual positive connected two-port model.  No division by an elimination
coefficient, root rationality, sign, or fixture data is used here.
-/

@[expose] public section

namespace C109DRE20.Compatible31JointPairNecessity

open CXS6106n.ObservationSeparation

noncomputable section

/-- The difference between the two expressions in the pair comparison. -/
def gap (d : ObservationTable (Fin 5)) (i : Fin 5) : ℝ :=
  extractedDiagonalA d i - extractedDiagonalB d i

/-- The pair coefficient indexed by the retained observation cells. -/
def pairK (d : ObservationTable (Fin 5)) (i j : Fin 5) : ℝ :=
  extractedDiagonalB d i * gap d j +
    extractedDiagonalB d j * gap d i -
      (extractedMinorA d i j - extractedMinorB d i j)

theorem gap_of_rank_one (d : ObservationTable (Fin 5))
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (J H : Fin 5 → ℝ)
    (i : Fin 5)
    (hAB : A i i = B i i + J i * H i)
    (ha : A i i = extractedDiagonalA d i)
    (hb : B i i = extractedDiagonalB d i) :
    gap d i = J i * H i := by
  unfold gap
  rw [← ha, ← hb, hAB]
  ring

theorem pairK_of_rank_one (d : ObservationTable (Fin 5))
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (J H : Fin 5 → ℝ)
    (i j : Fin 5)
    (hAB : ∀ p q, A p q = B p q + J p * H q)
    (ha_i : A i i = extractedDiagonalA d i)
    (ha_j : A j j = extractedDiagonalA d j)
    (hb_i : B i i = extractedDiagonalB d i)
    (hb_j : B j j = extractedDiagonalB d j)
    (hma : principalMinor₂ A i j = extractedMinorA d i j)
    (hmb : principalMinor₂ B i j = extractedMinorB d i j) :
    pairK d i j = B i j * J j * H i + B j i * J i * H j := by
  unfold pairK gap
  rw [← ha_i, ← ha_j, ← hb_i, ← hb_j, ← hma, ← hmb]
  simp only [principalMinor₂]
  rw [hAB i i, hAB j j, hAB i j, hAB j i]
  ring

/-- Literal source Eq. (20.15), with an arbitrary real competitor and one
common rank-one factorization for the two selected indices.  The source's
nonzero signal guard is not needed after clearing `H i * H j`; it will be
needed only in later rational reconstruction. -/
theorem joint_pair_residual (d : ObservationTable (Fin 5))
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (J H : Fin 5 → ℝ)
    (i j : Fin 5)
    (hAB : ∀ p q, A p q = B p q + J p * H q)
    (ha_i : A i i = extractedDiagonalA d i)
    (ha_j : A j j = extractedDiagonalA d j)
    (hb_i : B i i = extractedDiagonalB d i)
    (hb_j : B j j = extractedDiagonalB d j)
    (hma : principalMinor₂ A i j = extractedMinorA d i j)
    (hmb : principalMinor₂ B i j = extractedMinorB d i j) :
    B i j * gap d j * (H i)^2 +
      B j i * gap d i * (H j)^2 -
      pairK d i j * H i * H j = 0 := by
  have hgi := gap_of_rank_one d A B J H i (hAB i i) ha_i hb_i
  have hgj := gap_of_rank_one d A B J H j (hAB j j) ha_j hb_j
  have hk := pairK_of_rank_one d A B J H i j hAB ha_i ha_j hb_i hb_j hma hmb
  rw [hgi, hgj, hk]
  ring


end
end C109DRE20.Compatible31JointPairNecessity
