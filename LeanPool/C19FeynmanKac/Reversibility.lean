/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Kernel

/-! # Reverse C19 bonds and reciprocity of the killed kernel -/

@[expose] public section

open Matrix LeanDirac

namespace C19FeynmanKac

noncomputable section

/-- A reverse C19 move has the same native face or edge rate. -/
theorem jumpRate_reverse (d : C19Neighbor) :
    jumpRate (c19Reverse d) = jumpRate d := by
  simp only [jumpRate, c19_reverse_weight]

/-- Reversing a nearest-neighbor step reverses its endpoints even on a
periodic cell where several directions have the same destination. -/
theorem periodic_step_reverse_iff (L : ℕ) (x y : Site L)
    (d : C19Neighbor) :
    periodicC19Neighbor L x d = y ↔
      periodicC19Neighbor L y (c19Reverse d) = x := by
  constructor
  · intro h
    subst y
    exact periodic_c19_neighbor_reverse L x d
  · intro h
    have hr := periodic_c19_neighbor_reverse L y (c19Reverse d)
    simpa only [h, c19_reverse_involutive] using hr

/-- The C19 jump matrix is symmetric by pairing every directed bond
with its reversed bond. This includes the face/edge multiplicities and
period-one self-jumps. -/
theorem jumps_symmetric (L : ℕ)
    (x y : Site L) : jumps L x y = jumps L y x := by
  unfold jumps
  refine Finset.sum_bij (fun d _ => c19Reverse d)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro d _ e _ he
    have := congrArg c19Reverse he
    simpa only [c19_reverse_involutive] using this
  · intro e _
    refine ⟨c19Reverse e, Finset.mem_univ _, ?_⟩
    simp only [c19_reverse_involutive]
  · intro d _
    by_cases h : periodicC19Neighbor L x d = y
    · have hr := (periodic_step_reverse_iff L x y d).mp h
      simp [h, hr, jumpRate_reverse]
    · have hr : periodicC19Neighbor L y (c19Reverse d) ≠ x := by
        intro hrev
        exact h ((periodic_step_reverse_iff L x y d).mpr hrev)
      simp [h, hr]

/-- The free hopping plus arbitrary real diagonal static killing remains
symmetric. This is a property of the finite operator, not a Markov postulate. -/
theorem generator_symmetric (L : ℕ)
    (V : Site L → ℝ) : (generator L V).IsSymm := by
  have hj : (jumps L).IsSymm := by
    change (jumps L)ᵀ = jumps L
    ext x y
    exact jumps_symmetric L y x
  exact hj.sub (Matrix.isSymm_diagonal _)

/-- Reciprocity of the finite-volume heat kernel follows from the native
reversal pairing and the matrix exponential. -/
theorem killedKernel_symmetric (L : ℕ) [NeZero L]
    (V : Site L → ℝ) (t : ℝ) (x y : Site L) :
    killedKernel L V t x y = killedKernel L V t y x := by
  have hs := ((generator_symmetric L V).smul t).exp
  exact congrFun (congrFun hs y) x

end
end C19FeynmanKac
