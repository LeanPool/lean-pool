/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatCut
public import LeanPool.LiYau.Form.Elliptic

/-! # Elliptic continuity from kernel Li–Yau

The only Poisson identification used is Definition hub(b) applied to
global representatives of form elements on balls. No boundedness of
either member of a Poisson pair is required.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The kernel's weak Poisson predicate accepts the integrated spatial test
identity, in the direction needed for its cutoff product rule. -/
def FormData.AcceptsPoisson {μ : Measure X} (D : FormData μ F) (S : SolClass X) : Prop :=
  ∀ (o : X) (r : ℝ), 0 < r → ∀ a b : F,
    (∀ φ, D.Test (ball o r) φ → D.mass φ b + D.energy a φ = 0) →
    S.Poisson (ball o r) (D.j a) (D.j b)

namespace LinkKernel

variable [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  (G : LinkKernel X) {D : FormData G.μ F} {A Λ δ : ℝ}
  (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)

include hA hΛ hδ hLY

theorem poisson_chain_continuous {O : Set X} (ho : IsOpen O) {f : ℕ → X → ℝ}
    (hf : ∀ k, G.SquareData (f k)) (hi : ∀ k, Integrable (G.Γ (f k)) G.μ)
    (hp : ∀ o : X, ∀ r : ℝ, 0 < r → ball o r ⊆ O →
      ∀ k, G.S.Poisson (ball o r) (f k) (f (k+1))) :
    ∃ v, ContinuousOn v O ∧ f 0 =ᵐ[G.μ.restrict O] v := by
  have := G.isOpenPosMeasure
  apply continuous_of_essential_oscillation
  intro o h ε hε
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp ho o h
  let ρ := min R 1
  have hρ : 0 < ρ := lt_min hR one_pos
  have hsub : ball o ρ ⊆ O := (ball_subset_ball (min_le_left _ _)).trans hs
  obtain ⟨u,e,hu,he,herr,hl,heq⟩ := G.localize_chain hA hΛ hδ hLY hρ
    (min_le_right _ _) hf hi (hp o ρ hρ hsub)
  obtain ⟨N,hN⟩ := exists_nat_gt (A/δ)
  have hg := iterate_growth hu he herr hl
    (fun k => (hu k).growth hΛ hδ hLY hN.le o (ρ/4))
  have hg' := (hg 1).add_bounded (herr 0) (hu 1) (he 0)
  obtain ⟨V,hv,hx,hsub',a,b,hab,ha⟩ :=
    hg'.oscillation (hu 0) (hl 0) (by positivity) hε
  refine ⟨V,hv,hx,hsub'.trans ((ball_subset_ball (by linarith : ρ/4 ≤ ρ)).trans hsub),
    a,b,hab,?_⟩
  filter_upwards [ha] with y hy hy'
  rw [← heq (hsub' hy')]
  exact hy hy'

/-- The elliptic input to regular-to-weak Harnack transfer follows from
kernel LY and the identifications of the energy and weak Poisson equation. -/
theorem elliptic_of_LY (hc : FormData.Compatible G.toEnergyStructure D)
    (hp : D.AcceptsPoisson G.S) : D.EllipticContinuity := by
  intro z R _ a ha
  apply G.poisson_chain_continuous hA hΛ hδ hLY isOpen_ball
    (f := fun k => ⇑(D.j (a k)))
  · intro k
    exact ⟨(Lp.stronglyMeasurable _).measurable,
      (FormData.sq_L2 (D.j (a k)) EventuallyEq.rfl).1⟩
  · exact fun k => (hc.1 (a k) _ EventuallyEq.rfl).2.1
  intro o r hr hs k
  apply hp o r hr
  rintro φ ⟨K,hK,hKs,hφ⟩
  exact ha k φ ⟨K,hK,hKs.trans hs,hφ⟩

end LinkKernel
end LiYau
