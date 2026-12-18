/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomExt
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomIdem
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomExch

/-!
On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding finite independence is the
independence relation of a finitary pregeometry.

Monotonicity is proved here. Extensivity, idempotence, and exchange are separate tips.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_5_pregeom_mono (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (_hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (_hM : K.Mem M) (_hstrong : K.Strong incl) (_hcard : D.lam0 ≤ Model.card M) :
    ∀ F G : Set M.carrier, F ⊆ G → pointClosure D M incl F ⊆ pointClosure D M incl G := by
  intro F G hFG x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) F x := by
    simpa [pointClosure] using hx
  have hcl : InClosure (pointIndep D M incl) G x := InClosure.mono hFG hx'.2
  simpa [pointClosure] using And.intro hx'.1 hcl

theorem infra_10_5_pregeom (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    let P := {x | InPointSet D M incl x}
    let cl := pointClosure D M incl
    (∀ F : Set M.carrier, F ⊆ P → F ⊆ cl F) ∧
    (∀ F G : Set M.carrier, F ⊆ G → cl F ⊆ cl G) ∧
    (∀ F : Set M.carrier, F ⊆ P → cl (cl F) ⊆ cl F) ∧
    (∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ P →
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) := by
  intro P cl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [P, cl] using
      infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard
  · simpa [P, cl] using
      infra_10_5_pregeom_mono K D hD M incl hM hstrong hcard
  · simpa [P, cl] using
      infra_10_5_pregeom_idem K D hD M incl hM hstrong hcard hls0
  · simpa [P, cl] using
      infra_10_5_pregeom_exch K D hD M incl hM hstrong hcard hls0

end
end AEC
