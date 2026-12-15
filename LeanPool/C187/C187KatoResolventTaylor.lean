/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalResolventTaylor
public import LeanPool.C187.C187CompactKatoWeakResolvent
public import LeanPool.C187.C187GroundBranchTaylor

/-! The physical first-order compact resolvent for the full measurable planar Kato class. -/

@[expose] public section

open Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace

namespace C187.PassB


private theorem quadraticExpansion_of_interval_bound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ → V} {D : V} {C G : ℝ}
    (hG : 0 < G) (h : ∀ g, |g| ≤ G → ‖R g - R 0 - g • D‖ ≤ C * g ^ 2) :
    C187.HasQuadraticExpansion R (R 0) D := by
  unfold C187.HasQuadraticExpansion
  refine IsBigO.of_bound C ?_
  have hsmall : ∀ᶠ g : ℝ in 𝓝 0, |g| < G :=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hG) (by
      intro g hg
      change |g| < G
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg)
  filter_upwards [hsmall] with g hg
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
  exact h g hg.le

private theorem transport_weak_resolvent_expansion {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {G : ℝ} (hG : 0 < G)
    (coercive coercive' : ℝ → ℝ → X → Prop)
    (weak weak' : ℝ → ℝ → (H →L[ℝ] H) → Prop)
    (hc : ∀ s g z, coercive s g z → coercive' s g z)
    (hw : ∀ s g R, weak s g R → weak' s g R)
    (h : ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      (∀ g, |g| ≤ G → ∀ z, coercive s g z) ∧ ∀ g, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧ (∀ f, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        weak s g (R g) ∧ ‖R g - R 0 - g • D‖ ≤ C * g ^ 2) :
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H),
      C187.HasQuadraticExpansion R (R 0) D ∧
      (∀ g, |g| ≤ G → ∀ z, coercive' s g z) ∧ ∀ g, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧ (∀ f, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        weak' s g (R g) := by
  obtain ⟨s, hs, R, D, C, _, hCoerc, hR⟩ := h
  have hNorm (g : ℝ) (hg : |g| ≤ G) : ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 :=
    (hR g hg).2.2.2.2
  refine ⟨s, hs, R, D, quadraticExpansion_of_interval_bound hG hNorm,
    fun g hg z => hc s g z (hCoerc g hg z), fun g hg => ?_⟩
  obtain ⟨hc', hs', hp, hTest, _⟩ := hR g hg
  exact ⟨hc', hs', hp, hw s g (R g) hTest⟩

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- The actual measurable planar Kato weak resolvent is positive, compact and
self-adjoint at a common shift and has a quadratic operator-norm remainder. -/
theorem exists_firstOrder_physicalKatoWeakResolvent_withCoercivity {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 < G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H),
      C187.HasQuadraticExpansion R (R 0) D ∧
      (∀ g, |g| ≤ G → ∀ z : oscillatorHilbertGraph N M ωx ωy,
        (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
          shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) := by
  let v := hw.mk w
  have hv : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    rwa [← planarKato_congr_ae hw.ae_eq_mk]
  have hDom := physicalFormDomain_congr_ae (N := N) (M := M) hw.ae_eq_mk ωx ωy
  have hForm (g : ℝ) : physicalForm (N := N) (M := M) ωx ωy g w =
      physicalForm ωx ωy g v := funext fun u₁ => funext fun u₂ =>
    physicalForm_congr_ae hw.ae_eq_mk ωx ωy g u₁ u₂
  have hRel : PhysicalRelativePairBound N M v :=
    physicalRelativePairBound_of_kato hw.measurable_mk hv
  let H : Type := ConfigurationL2 N M
  let X : Type := oscillatorHilbertGraph N M ωx ωy
  let J : X →L[ℝ] H := oscillatorHilbertState N M ωx ωy
  let coercive (u : KatoPlane → ℝ) (s g : ℝ) (z : X) : Prop :=
    (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g u s (J z)
  let weak (u : KatoPlane → ℝ) (s g : ℝ) (R : H →L[ℝ] H) : Prop :=
    ∀ f, R f ∈ physicalFormDomain ωx ωy u ∧
      (∀ y ∈ physicalFormDomain ωx ωy u,
        physicalForm ωx ωy g u (R f) y + s * ⟪R f, y⟫_ℝ = ⟪f, y⟫_ℝ) ∧
      (∀ z ∈ physicalFormDomain ωx ωy u,
        (∀ y ∈ physicalFormDomain ωx ωy u,
          physicalForm ωx ωy g u z y + s * ⟪z, y⟫_ℝ = ⟪f, y⟫_ℝ) → z = R f)
  have hc (s g : ℝ) (z : X) : coercive v s g z → coercive w s g z := by
    intro h
    have he : shiftedPhysicalEnergy ωx ωy g w s (J z) =
        shiftedPhysicalEnergy ωx ωy g v s (J z) :=
      congrArg (fun a : ℝ => a + s * ‖J z‖ ^ 2) (congrFun (congrFun (hForm g) (J z)) (J z))
    exact h.trans_eq he.symm
  have hWeak (s g : ℝ) (R : H →L[ℝ] H) : weak v s g R → weak w s g R := by
    dsimp only [weak]
    rw [hDom, hForm g]
    exact id
  exact transport_weak_resolvent_expansion hG (coercive v) (coercive w) (weak v) (weak w)
    hc hWeak (@exists_firstOrder_physicalWeakResolvent_withCoercivity N M v
      hw.measurable_mk hRel ωx ωy hx hy G hG.le)

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- The actual measurable planar Kato weak resolvent is positive, compact and
self-adjoint at a common shift and has a quadratic operator-norm remainder. -/
theorem exists_firstOrder_physicalKatoWeakResolvent {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w volume) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 < G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H),
      C187.HasQuadraticExpansion R (R 0) D ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) := by
  obtain ⟨s, hs, R, D, hR, _, hRest⟩ :=
    exists_firstOrder_physicalKatoWeakResolvent_withCoercivity hw hKato hx hy hG
  exact ⟨s, hs, R, D, hR, hRest⟩

end C187.PassB
