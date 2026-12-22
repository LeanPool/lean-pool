/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Geometry.Polar
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarFaces
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# The polar shore

* `CentralAt.polar_shore_facts`: for a full-dimensional polytope `P` centred at `0` in a
  five-dimensional space, `polar P` is a full-dimensional polytope centred at `0` in the
  five-dimensional dual, and rank duality gives `f[Q, 1] = f[P, 5]`, `f[Q, 2] = f[P, 4]` and
  `f[Q, 5] = f[P, 1]` for `Q = polar P`.

This is a public form of the private helpers `polar_shore_te`, `polar_shore_row`,
`polar_shore_eighteen`, .... The file is low in the import graph so that later rows can import it.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- The polar shore: for a full-dimensional polytope `P` centred at `0` in a five-dimensional
space, `polar P` is one too (in `Module.Dual ℝ E`), and rank duality gives its vertex, ridge and
facet numbers. One public form of the private helpers `polar_shore_te`, `polar_shore_row`,
`polar_shore_eighteen`, ..., under a name none of them uses. -/
theorem polar_shore_facts [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    PolytopeSet (polar P) ∧ FullDim (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (Module.Dual ℝ E) = 5 ∧ fv (polar P) 1 = fv P 5 ∧ fv (polar P) 2 = fv P 4 ∧
      fv (polar P) 5 = fv P 1 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨hP.polytopeSet_polar h0, hP.fullDim_polar, centralAt_polar hc,
    by rw [Subspace.dual_finrank_eq, h5], ?_, ?_, ?_⟩
  · exact_mod_cast natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega)
  · exact_mod_cast natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)

end CentralAt

end KalaiD5
