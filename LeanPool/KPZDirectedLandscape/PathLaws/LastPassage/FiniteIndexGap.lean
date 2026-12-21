/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowLevel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLength
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.GapSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-! # Finite index gap -/

@[expose] public section

namespace PathLaws.DL

/-- The descending row enumeration is injective (DOV §2.1). -/
theorem rowLevel_injective_aux (k : ℕ) (ℓ : ℤ) :
    Function.Injective (rowLevel (k := k) ℓ) := by
  intro i j h
  -- Subtraction from the common initial level preserves distinct indices.
  have hval : i.val = j.val := by
    dsimp [rowLevel] at h
    omega
  exact Fin.ext hval

/-- The descending rows include exactly both prescribed end levels (DOV §2.1). -/
theorem range_rowLevel_aux (k : ℕ) (ℓ : ℤ) :
    Set.range (rowLevel (k := k) ℓ) = Set.Icc (ℓ - (k : ℤ)) ℓ := by
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    -- Every finite index lies between the first and last index.
    have hj := j.isLt
    dsimp [rowLevel]
    constructor <;> omega
  · intro hm
    -- The offset from the initial level supplies the inverse index.
    have hnonneg : 0 ≤ ℓ - m := by have := hm.2; omega
    have hbound : (ℓ - m).toNat < k + 1 := by
      have := hm.1
      omega
    refine ⟨⟨(ℓ - m).toNat, hbound⟩, ?_⟩
    dsimp [rowLevel]
    omega

/-- Adjacent row increments telescope to the endpoint difference minus gaps
(DOV, equation E:lp-gaps). -/
theorem pathLength_eq_endpoints_sub_gapSum_aux {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (t : jumpSimplex k xy) :
    pathLength f xy t = f (Fin.last k) xy.val.2 - f 0 xy.val.1 - gapSum f t := by
  -- Separate the terminal positive term and the initial negative term.
  have hright := Fin.sum_univ_castSucc (fun j : Fin (k + 1) =>
    f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.succ))
  have hleft := Fin.sum_univ_succ (fun j : Fin (k + 1) =>
    f j (PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val j.castSucc))
  -- At every interior jump both adjacent rows are evaluated at the same time.
  simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.castSucc_zero, Fin.cons_zero,
    ← Fin.succ_castSucc] at hright hleft
  simp only [Fin.snoc_last] at hright
  -- Subtracting the two interior sums leaves exactly the negative gap sum.
  unfold pathLength gapSum gap
  rw [Finset.sum_sub_distrib]
  simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ]
  rw [hright, hleft, Finset.sum_sub_distrib]
  ring

end PathLaws.DL

end
