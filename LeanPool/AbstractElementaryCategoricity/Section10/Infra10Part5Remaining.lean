/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pregeom
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Maps
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Card

/-!
# Theorem 10.5

Assemble the pregeometry, the forcing characterization, preservation, and the closure bounds.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_5_assemble`. -/
theorem infra_10_5_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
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
      x ∈ cl (insert y F) → x ∉ cl F → y ∈ cl (insert x F)) ∧
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P → (x ∈ cl F ↔ Forces D M incl F x)) ∧
    (∀ (M' : Model K.τ) (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
        (f : Language.Embedding K.τ M.carrier M'.carrier),
        K.Mem M' → K.Strong incl' → K.Strong f → f.comp incl = incl' →
        ∀ F : Set M.carrier, F.Finite → F ⊆ P → ∀ x, x ∈ P →
          (x ∈ cl F ↔ f x ∈ pointClosure D M' incl' (f '' F))) ∧
    (∀ (A : Model K.τ) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
        (g : Language.Embedding K.τ A.carrier M.carrier),
        K.Mem A → K.Strong fA → K.Strong g → g.comp fA = incl → D.lam0 ≤ Model.card A →
        ∀ x, x ∈ cl (g '' {a | InPointSet D A fA a}) → ∃ a, InPointSet D A fA a ∧ g a = x) ∧
    (∀ F : Set M.carrier, F.Finite → F ⊆ P → #(cl F) ≤ D.lam0) ∧
    (∀ F : Set M.carrier, F ⊆ P → #(cl F) ≤ #F + D.lam0) := by
  obtain ⟨hext, hmono, hidem, hexch⟩ := infra_10_5_pregeom K D hD M incl hM hstrong hcard hls0
  obtain ⟨hpres, hrel⟩ := infra_10_5_maps K D hD M incl hM hstrong hcard hls0
  obtain ⟨hfin, hinf⟩ := infra_10_5_card K D hD M incl hM hstrong hcard hls0
  exact ⟨hext, hmono, hidem, hexch, infra_10_5_forces K D hD M incl hM hstrong hcard hls0,
    hpres, hrel, hfin, hinf⟩

end
end AEC
