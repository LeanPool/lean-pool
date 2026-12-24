/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Bounds
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part8Prescription

/-!
# Lemma 10.8

The length bound is chosen first. The prescription, its freeness, and its recurrence are then
packaged at every sufficiently closed pointed model.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_10_8_assemble`. -/
theorem infra_10_8_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (SD : StableDiagram K) :
    ∃ β : Cardinal.{u}, aleph0 ≤ β ∧ D.lam0 ≤ β ∧ ∃ lam : Cardinal.{u}, ∃ hlam : SD.t β ≤ lam,
      ∃ τ : Cardinal.{u}, aleph0 ≤ τ ∧ τ < D.lam0 ∧ ∃ T : Set Cardinal.{u},
      (∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ T) ∧ CountablySupClosed T ∧ (∀ μ ∈ T, lam ≤ μ) ∧
      ∀ (A : PointedModel K D) (A' : Model K.τ)
        (gA : Language.Embedding K.τ A.M.carrier A'.carrier) (a : A'.carrier)
        (hA : K.Mem A.M) (hAcard : lam ≤ Model.card A.M) (_hAT : Model.card A.M ∈ T),
        K.Mem A' → K.Strong gA → (∀ x, gA x ≠ a) →
        ∃ (ι : Type u) (c : ι → A.M.carrier) (hι : #(ι ⊕ D.M0.carrier) ≤ β),
          τ < #ι ∧
          -- (2) the prescription at `A` is `r = tp(a/A)`
          MajorityPrescribed K D.lam0 τ c gA a ∧
          -- (1) a unique nonalgebraic prescribed type over every matching `B`
          (∀ (B : PointedModel K D) (cB : ι → B.M.carrier) (hB : K.Mem B.M)
              (hBcard : lam ≤ Model.card B.M) (_hBT : Model.card B.M ∈ T),
              SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
                (Sum.elim c A.copy) (Sum.elim cB B.copy) →
              (∃ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N ∧ Model.card N = Model.card B.M ∧ K.Strong g ∧ (∀ x, g x ≠ b) ∧
                MajorityPrescribed K D.lam0 τ cB g b) ∧
              (∀ (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier) (b : N.carrier),
                K.Mem N → MajorityPrescribed K D.lam0 τ cB g b → ∀ x, g x ≠ b) ∧
              ∀ (N1 N2 : Model K.τ) (g1 : Language.Embedding K.τ B.M.carrier N1.carrier)
                (g2 : Language.Embedding K.τ B.M.carrier N2.carrier) (b1 : N1.carrier)
                (b2 : N2.carrier),
                K.Mem N1 → K.Mem N2 → Model.card N1 = Model.card B.M →
                  Model.card N2 = Model.card B.M →
                K.Strong g1 → K.Strong g2 →
                MajorityPrescribed K D.lam0 τ cB g1 b1 → MajorityPrescribed K D.lam0 τ cB g2 b2 →
                ∃ (N : Model K.τ) (h1 : Language.Embedding K.τ N1.carrier N.carrier)
                  (h2 : Language.Embedding K.τ N2.carrier N.carrier),
                  K.Mem N ∧ K.Strong h1 ∧ K.Strong h2 ∧ Model.card N = Model.card B.M ∧
                  h1 b1 = h2 b2 ∧ ∀ x, h1 (g1 x) = h2 (g2 x)) ∧
          -- (2) restriction along name-preserving arrows
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (h : Language.Embedding K.τ B.M.carrier B'.M.carrier),
            Model.card B.M ∈ T → Model.card B'.M ∈ T →
            K.Strong h → h.comp B.copy = B'.copy → (∀ i, h (cB i) = cB' i) →
            ∀ (N : Model K.τ) (g : Language.Embedding K.τ B'.M.carrier N.carrier) (b : N.carrier),
              MajorityPrescribed K D.lam0 τ cB' g b →
                MajorityPrescribed K D.lam0 τ cB (g.comp h) b) ∧
          -- (2) free lifting: queries matching over the names get the same prescribed answers
          (∀ (B B' : PointedModel K D) (cB : ι → B.M.carrier) (cB' : ι → B'.M.carrier)
            (N N' : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier)
            (g' : Language.Embedding K.τ B'.M.carrier N'.carrier) (b : N.carrier) (b' : N'.carrier),
            K.Mem B.M → K.Mem B'.M → K.Mem N → K.Mem N' →
            D.lam0 ≤ Model.card B.M → D.lam0 ≤ Model.card B'.M → K.Strong g → K.Strong g' →
            MajorityPrescribed K D.lam0 τ cB g b → MajorityPrescribed K D.lam0 τ cB' g' b' →
            ∀ (γ : Type u), #γ ≤ τ → ∀ (Z : γ → B.M.carrier) (Z' : γ → B'.M.carrier),
              (∀ i, JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => cB i) (fun _ : Fin 1 => cB' i) Z Z') →
              JointAgree (singleModelDataOfCategorical K).D D.lam0
                (fun _ : Fin 1 => b) (fun _ : Fin 1 => b') (g ∘ Z) (g' ∘ Z')) ∧
          -- (3) the named diagram recurs at arbitrarily large closed levels
          ∀ (κ : Cardinal.{u}), ∃ (B : PointedModel K D) (cB : ι → B.M.carrier)
            (hB : K.Mem B.M) (hBcard : lam ≤ Model.card B.M),
            Model.card B.M ∈ T ∧ κ ≤ Model.card B.M ∧
            SD.same hι hA hB (hlam.trans hAcard) (hlam.trans hBcard)
              (Sum.elim c A.copy) (Sum.elim cB B.copy) := by
  obtain ⟨β, hβ, hβ0, lam, hlam⟩ := infra_10_8_bounds K D hD SD
  exact ⟨β, hβ, hβ0, lam, hlam, infra_10_8_prescription K D hD hD0 SD hβ hβ0 hlam⟩

end
end AEC
