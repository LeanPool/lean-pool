/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Basic
public import LeanPool.KalaiD5.Geometry.Face
public import LeanPool.KalaiD5.Hanner.Standard
public import LeanPool.KalaiD5.Endpoints.StrictContracts
public import LeanPool.KalaiD5.Endpoints.EqContracts

/-!
# The main theorems

For a centrally symmetric, full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`:

* `kalai_d5_bound`: `243 ≤ faceCount P`. It follows from the bound assembly
  `kalai_d5_bound_of_strictContracts` (`KalaiD5/Endpoints/Assembly.lean`) applied to
  `strictContracts` (`KalaiD5/Endpoints/StrictContracts.lean`);
* `kalai_d5_equality`: `faceCount P = 243` iff `P - c` is a geometric Hanner polytope (the
  intrinsic `Hanner`). It follows from the equality assembly `kalai_d5_equality_of_eqContracts`
  (`KalaiD5/Endpoints/EqAssembly.lean`) applied to `residualOfEq` and `eqContracts`
  (`KalaiD5/Endpoints/EqContracts.lean`);
* `kalai_d5_equality_std`: the same with the standard family, i.e. `P - c` is the image of a
  standard Hanner polytope in `Fin 5 → ℝ` under a linear equivalence. It is derived from
  `kalai_d5_equality` by the agreement lemma `hanner_iff_exists_stdHanner_five`.
-/

@[expose] public section

namespace KalaiD5

/-- **Kalai's bound in dimension five.** Every centrally symmetric, full-dimensional
polytope `P ⊆ ℝ⁵` with centre `c` has at least `243` nonempty faces, counting `P` itself.
The proof applies the bound assembly `kalai_d5_bound_of_strictContracts` to `strictContracts`. -/
theorem kalai_d5_bound (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : 243 ≤ faceCount P :=
  kalai_d5_bound_of_strictContracts strictContracts P c hP hfull hc

/-- **Equality case.** For a centrally symmetric,
full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty faces iff the
centred copy `P - c` is a geometric Hanner polytope (intrinsic form `Hanner`).
The proof applies the equality assembly `kalai_d5_equality_of_eqContracts` to `residualOfEq` and
`eqContracts`. -/
theorem kalai_d5_equality (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P) :=
  kalai_d5_equality_of_eqContracts residualOfEq eqContracts P c hP hfull hc

/-- **Equality case, standard form.** For a centrally
symmetric, full-dimensional polytope `P ⊆ ℝ⁵` with centre `c`, `P` has exactly `243` nonempty
faces iff `P - c` is the image of a standard Hanner polytope `H ⊆ ℝ⁵` under an invertible linear
map. The proof derives this from `kalai_d5_equality` by the agreement lemma
`hanner_iff_exists_stdHanner_five`. -/
theorem kalai_d5_equality_std (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) :
    faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H :=
  (kalai_d5_equality P c hP hfull hc).trans hanner_iff_exists_stdHanner_five

end KalaiD5
