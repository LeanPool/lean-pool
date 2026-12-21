/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelThermal
public import LeanPool.NoisyCubicShell.U1.CubicDetectorReadback

/-! # Cubic Opposite Panel Reindex -/

@[expose] public section

namespace U1.N5
open Finset U1.Chi U1.OpenFace
noncomputable section

/-- Every reading word on the distinct physical support is precisely a pair of indexed words.
-/
def oppositePanelWordEquiv (R : ℕ) (hR : 0 < R) (B : Type*) :
    (↥(oppositePanelNativeSites R) → B) ≃
      (OppositePanelIndex R → B) × (OppositePanelIndex R → B) :=
  ((Equiv.arrowCongr (oppositePanelSiteEquiv R hR).symm (Equiv.refl B)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _))

theorem oppositePanelWordEquiv_apply (R : ℕ) (hR : 0 < R) (B : Type*)
    (v : ↥(oppositePanelNativeSites R) → B) :
    oppositePanelWordEquiv R hR B v =
      (v ∘ oppositePanelSiteEquiv R hR ∘ Sum.inl,
        v ∘ oppositePanelSiteEquiv R hR ∘ Sum.inr) :=
  rfl

/-- The detector remains an exact product after reindexing by the two distinct panels. -/
theorem oppositePanelDetector_split (R : ℕ) (hR : 0 < R) (δ : ℝ)
    (v : ↥(oppositePanelNativeSites R) → Bool) :
    physicalDetectorMass δ v =
      physicalDetectorMass δ (oppositePanelWordEquiv R hR Bool v).1 *
        physicalDetectorMass δ (oppositePanelWordEquiv R hR Bool v).2 :=
  by
  rw [oppositePanelWordEquiv_apply]
  unfold physicalDetectorMass
  calc
    _ =
        ∏ i : OppositePanelIndex R ⊕ OppositePanelIndex R,
          bsc δ (v (oppositePanelSiteEquiv R hR i)) :=
      ((oppositePanelSiteEquiv R hR).prod_comp (fun i => bsc δ (v i))).symm
    _ = _ := Fintype.prod_sum_type (fun i => bsc δ (v (oppositePanelSiteEquiv R hR i)))

/-- A finite reindexing of the actual observations and latent configurations
preserves every decision risk after transport. -/
theorem bitRisk_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (μ : A → ℝ)
    (ν : B → ℝ) (he : ∀ a, μ a = ν (e a)) (d t : B → Bit) :
    bitRisk μ (d ∘ e) (t ∘ e) = bitRisk ν d t := by
  classical
  unfold bitRisk finiteEventMass
  let f (b : B) := @ite ℝ (d b ≠ t b) (Classical.propDecidable _) (ν b) 0
  refine Eq.trans ?_ (e.sum_comp f)
  apply sum_congr rfl
  intro a _
  by_cases h : d (e a) ≠ t (e a) <;> simp [f, h, he a]

theorem finiteBitMinimum_reindex {A B O V : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (E : O ≃ V) (μ : A → ℝ) (ν : B → ℝ) (he : ∀ a, μ a = ν (e a))
    (obs : A → O) (obs' : B → V) (ho : ∀ a, E (obs a) = obs' (e a)) (t : A → Bit)
    (t' : B → Bit) (ht : ∀ a, t a = t' (e a)) :
    finiteBitMinimum (fun d => bitRisk μ (d ∘ obs) t) =
      finiteBitMinimum (fun d => bitRisk ν (d ∘ obs') t') :=
  by
  have hd (d : V → Bit) : bitRisk μ ((d ∘ E) ∘ obs) t = bitRisk ν (d ∘ obs') t' :=
    by
    have hread : (d ∘ E) ∘ obs = (d ∘ obs') ∘ e := funext fun a => congrArg d (ho a)
    rw [hread, funext ht]
    exact bitRisk_reindex e μ ν he _ _
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨d ∘ E.symm, ?_⟩
    dsimp only
    rw [← hd]
    have hfun : ((d ∘ E.symm) ∘ E) ∘ obs = d ∘ obs :=
      by
      funext a
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hfun]
  · rintro ⟨d, rfl⟩
    exact ⟨d ∘ E, hd d⟩

end
end U1.N5
