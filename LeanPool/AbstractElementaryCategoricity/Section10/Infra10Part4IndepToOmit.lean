/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5OmitUnion

/-!
For a finite independent set S ⊆ P(M) and x ∈ P(M), S fails to force x if and only if S ∪ {x} is
independent with x ∉ S. First suppose that a coupling contains a model D over M₀ and S but omits x.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- If `S ∪ {x}` is independent, Theorem 7.9 and Proposition 7.5 supply an all-dominated model
over `M₀ + S` that retains `S` and omits `x` (Lemma 10.1). -/
theorem infra_10_4_indep_to_omit (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hincl : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs}) :
    ¬ Forces D M incl {y | y ∈ xs} x := by
  have hnot := infra_10_5_omit_union K D hD M incl hM hincl hcard hls0 xs x hI hx hindep
    (∅ : Set M.carrier) Set.finite_empty (by intro _ h; simp at h) (by simp)
    (by intro _ h; simp at h)
  simpa [Set.empty_union] using hnot

end
end AEC
