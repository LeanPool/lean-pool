/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5RelClosed

/-!
Strong maps over M₀ preserve and reflect finite closure, and P(A) is relatively closed in P(M).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_5_maps (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) := by
  intro P cl
  refine ⟨?_, ?_⟩
  · simpa [P, cl] using infra_10_5_pres K D hD M incl hM hstrong hcard hls0
  · intro A fA g hA hfA hg hcomp hAcard x hx
    exact infra_10_5_rel_closed K D hD M incl hM hstrong hcard hls0 A fA g hA hfA hg hcomp
      hAcard (by simpa [cl] using hx)

end
end AEC
