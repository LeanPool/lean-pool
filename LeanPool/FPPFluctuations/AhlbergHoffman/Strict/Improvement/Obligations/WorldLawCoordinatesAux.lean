/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinatesAuxBasic

/-!
# The mixing law of a world, the location case and enlargement of invariance
(`worldLaw_coordinates`)

* `measurePreserving_mixWorld`: for every set `A` of sites, `(x, y) ↦ mixWorld A x y` carries two
independent
  worlds to a world (coordinatewise selection from the two factors of the product law, as for
  `mergeWorld`).
* `mixWorld_location`: merging along a region of the plane is mixing along the set of sites located
in it.
* `mixWorld_mixWorld`: for `A ⊆ A'`, mixing `A` into `mixWorld A' x y` is mixing `A` into `x`.
* `ae_invariant_enlarge`: almost sure invariance under the mixing on `A` implies that on every `A' ⊇
A`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.WorldLawIndep

namespace AhlbergHoffman.Strict.Improvement.WorldLawCoordinatesAux

variable {U : PrivateField} {Λ : Type}

/-- Mixing two independent worlds along a set of sites has the world law. -/
theorem measurePreserving_mixWorld
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (A : Set (Site U Λ)) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (fun z : World U Λ × World U Λ => mixWorld A z.1 z.2)
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) (worldLaw P U Λ) := by
  classical
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hP : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hPF.1 hPF.2
  have hconfig : ∀ p : Edge → Prop,
      MeasurePreserving (fun a : Config × Config => fun e : Edge => if p e then a.1 e else a.2 e)
        (P.prod P) P := by
    intro p
    rw [hP]
    exact measurePreserving_infinitePi_merge (fun _ : Edge => F)
      (fun e a => if p e then a.1 else a.2) (fun e => measurePreserving_select F (p e))
  have hlabel : ∀ ℓ : Λ, MeasurePreserving
      (fun z : LabelInput U × LabelInput U =>
        ((fun i : U.Index => if (Sum.inr (ℓ, Sum.inl i) : Site U Λ) ∈ A then z.1.1 i else z.2.1 i),
          (fun e : Edge => if (Sum.inr (ℓ, Sum.inr e) : Site U Λ) ∈ A then z.1.2 e else z.2.2 e)))
      (((Measure.infinitePi U.law).prod P).prod ((Measure.infinitePi U.law).prod P))
      ((Measure.infinitePi U.law).prod P) := by
    intro ℓ
    have hpriv := measurePreserving_infinitePi_merge U.law
      (fun i a => if (Sum.inr (ℓ, Sum.inl i) : Site U Λ) ∈ A then a.1 else a.2)
      (fun i => measurePreserving_select (U.law i) _)
    exact measurePreserving_prod_merge (Measure.infinitePi U.law) P _ _ hpriv
      (hconfig fun e => (Sum.inr (ℓ, Sum.inr e) : Site U Λ) ∈ A)
  have hΛ := measurePreserving_infinitePi_merge
    (fun _ : Λ => (Measure.infinitePi U.law).prod P)
    (fun ℓ z => ((fun i : U.Index => if (Sum.inr (ℓ, Sum.inl i) : Site U Λ) ∈ A then z.1.1 i else
      z.2.1 i),
      (fun e : Edge => if (Sum.inr (ℓ, Sum.inr e) : Site U Λ) ∈ A then z.1.2 e else z.2.2 e)))
    hlabel
  exact measurePreserving_prod_merge P (Measure.infinitePi fun _ : Λ => (Measure.infinitePi
    U.law).prod P) _
    _ (hconfig fun e => (Sum.inl e : Site U Λ) ∈ A) hΛ

/-- Merging along a region of the plane is mixing along the set of sites located in it. -/
theorem mixWorld_location (I : Set Plane) (x y : World U Λ) :
    mixWorld {c : Site U Λ | Sum.elim edgeMidpoint (fun p => Sum.elim U.location edgeMidpoint p.2)
      c ∈ I} x y =
      mergeWorld I x y := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases hc : edgeMidpoint e ∈ I <;> simp [mixWorld, mergeWorld, hc]
  · by_cases hc : U.location i ∈ I <;> simp [mixWorld, mergeWorld, hc]
  · by_cases hc : edgeMidpoint e ∈ I <;> simp [mixWorld, mergeWorld, hc]

/-- Mixing `A ⊆ A'` into a world already mixed along `A'` is mixing `A` into its first factor. -/
theorem mixWorld_mixWorld {A A' : Set (Site U Λ)} (h : A ⊆ A') (x y z : World U Λ) :
    mixWorld A (mixWorld A' x y) z = mixWorld A x z := by
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases hc : (Sum.inl e : Site U Λ) ∈ A
    · simp [mixWorld, hc, h hc]
    · simp [mixWorld, hc]
  · by_cases hc : (Sum.inr (ℓ, Sum.inl i) : Site U Λ) ∈ A
    · simp [mixWorld, hc, h hc]
    · simp [mixWorld, hc]
  · by_cases hc : (Sum.inr (ℓ, Sum.inr e) : Site U Λ) ∈ A
    · simp [mixWorld, hc, h hc]
    · simp [mixWorld, hc]

/-- Almost sure invariance under the mixing on `A` implies it on every larger set of sites. -/
theorem ae_invariant_enlarge
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} {A A' : Set (Site U Λ)} (hA : A ⊆ A')
    {β : Type*} (G : World U Λ → β)
    (hG : ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G (mixWorld A x y) = G x) :
    ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G (mixWorld A' x y) = G x := by
  let := worldMeasurableSpace U Λ
  have hprob := isProbabilityMeasure_worldLaw P U Λ
  have hmp := measurePreserving_mixWorld P F hPF U A'
  -- the invariance at the mixed world `u = mixWorld A' x y`
  have h1 : ∀ᵐ z ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), ∀ᵐ w ∂(worldLaw P U Λ),
      G (mixWorld A (mixWorld A' z.1 z.2) w) = G (mixWorld A' z.1 z.2) :=
    hmp.quasiMeasurePreserving.ae hG
  have h2 : ∀ᵐ z ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), ∀ᵐ w ∂(worldLaw P U Λ),
      G (mixWorld A z.1 w) = G z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hG
  have h3 : ∀ᵐ z ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), G (mixWorld A' z.1 z.2) = G z.1 := by
    filter_upwards [h1, h2] with z hz1 hz2
    obtain ⟨w, hw1, hw2⟩ := (hz1.and hz2).exists
    rw [mixWorld_mixWorld hA] at hw1
    rw [← hw1, hw2]
  exact Measure.ae_ae_of_ae_prod h3

end AhlbergHoffman.Strict.Improvement.WorldLawCoordinatesAux
