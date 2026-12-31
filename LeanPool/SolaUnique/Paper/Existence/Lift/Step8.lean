/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Products.Bands
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-! # prop:lift#step8

The Jordan parts are expressed by their densities with respect to volume.
We take the signed height function to be either u or -u, as in (R5).
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff

namespace PLaplace.Paper.prop_lift

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem signed_narrow [LocallyCompactSpace X] [SecondCountableTopology X]
    (ρ : Measure X) (D : ℝ → X → ℝ) (hi : ∀ t, Integrable (D t) ρ)
    (μ : FiniteMeasure X)
    (hneg : Tendsto (fun t => ∫ x, max (-D t x) 0 ∂ρ) atTop (𝓝 0))
    (happrox : ∀ φ : C_c(X, ℝ), ∀ δ : ℝ, 0 < δ → ∃ ψ : X →ᵇ ℝ, (∀ x, |φ x - ψ x| ≤ δ) ∧
      Tendsto (fun t => ∫ x, ψ x * D t x ∂ρ) atTop (𝓝 (∫ x, ψ x ∂(μ : Measure X))))
    (hmass : Tendsto (fun t => ∫ x, D t x ∂ρ) atTop (𝓝 ((μ : Measure X).real Set.univ))) :
    Tendsto (fun t => ∫ x, max (D t x) 0 ∂ρ) atTop (𝓝 ((μ : Measure X).real Set.univ)) ∧
    ∀ φ : X →ᵇ ℝ,
      Tendsto (fun t => ∫ x, φ x * max (D t x) 0 ∂ρ) atTop (𝓝 (∫ x, φ x ∂(μ : Measure X))) ∧
      Tendsto (fun t => ∫ x, φ x * D t x ∂ρ) atTop (𝓝 (∫ x, φ x ∂(μ : Measure X))) := by
  let A := fun t x => max (D t x) 0
  let B := fun t x => max (-D t x) 0
  have ha (t) : Integrable (A t) ρ := (hi t).pos_part
  have hb (t) : Integrable (B t) ρ := (hi t).neg.pos_part
  have he (t x) : A t x = D t x + B t x := by unfold A B; grind
  have hm : Tendsto (fun t => ∫ x, A t x ∂ρ) atTop (𝓝 ((μ : Measure X).real Set.univ)) := by
    have h := hmass.add hneg
    rw [add_zero] at h
    refine h.congr fun t => ?_
    rw [← integral_add (hi t) (hb t)]
    exact integral_congr_ae (Eventually.of_forall fun x => (he t x).symm)
  have hsmall (φ : X →ᵇ ℝ) :
      Tendsto (fun t => ∫ x, φ x * B t x ∂ρ) atTop (𝓝 0) := by
    have h := hneg.const_mul ‖φ‖
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun t => ?_) h
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hb t).const_mul _) (Eventually.of_forall fun x => ?_)
    have hx : 0 ≤ B t x := le_max_right _ _
    rw [norm_mul, Real.norm_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) hx
  have hsplit (φ : X →ᵇ ℝ) (t : ℝ) :
      (∫ x, φ x * A t x ∂ρ) = (∫ x, φ x * D t x ∂ρ) + ∫ x, φ x * B t x ∂ρ := by
    rw [← integral_add ((hi t).bdd_mul φ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => φ.norm_coe_le_norm x))
      ((hb t).bdd_mul φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => φ.norm_coe_le_norm x))]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [he, mul_add])
  have ht := DMOP.DF3_narrow ρ A (fun _ => Eventually.of_forall fun _ => le_max_right _ _)
    ha μ (by
      intro φ δ hδ
      obtain ⟨ψ, hψ, hlim⟩ := happrox φ δ hδ
      have h := hlim.add (hsmall ψ)
      rw [add_zero] at h
      exact ⟨ψ, hψ, h.congr fun t => (hsplit ψ t).symm⟩) hm
  refine ⟨hm, fun φ => ⟨ht φ, ?_⟩⟩
  have h := (ht φ).sub (hsmall φ)
  rw [sub_zero] at h
  exact h.congr fun t => by rw [hsplit, add_sub_cancel_right]

variable {n : ℕ}

open Classical in
private theorem smooth_approx (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ (Ω : Set (Fin n → ℝ)) ∧
      ∃ ψ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ, (∀ x, ψ x = η x) ∧
        ∀ x, |φ x - ψ x| ≤ δ := by
  let K := Subtype.val '' tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hsub : K ⊆ (Ω : Set (Fin n → ℝ)) := by rintro _ ⟨x, -, rfl⟩; exact x.property
  let g : (Fin n → ℝ) → ℝ := fun x => if h : x ∈ Problem.dirichlet.carrier Ω then φ ⟨x,h⟩ else 0
  have hzero (x) (hx : x ∉ K) : g x = 0 := by
    unfold g
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun hy => hx ⟨_, hy, rfl⟩
    · rfl
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
    · have h : ContinuousOn g (Ω : Set (Fin n → ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have he : (Ω : Set (Fin n → ℝ)).domRestrict g = fun x => φ x := by
          funext y
          exact dite_eq_left y.property
        rw [he]
        exact φ.continuous
      exact h.continuousAt (Ω.isOpen.mem_nhds hx)
    · have hxK : x ∈ Kᶜ := fun h => hx (hsub h)
      have h : g =ᶠ[𝓝 x] fun _ => 0 :=
        (hK.isClosed.isOpen_compl.eventually_mem hxK).mono fun y hy => hzero y hy
      exact continuousAt_const.congr h.symm
  obtain ⟨η, hη, hc, hs, hd⟩ := M1_exists_smooth_approx Ω.isOpen hK hsub hcont hzero hδ
  obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  refine ⟨η, hη, hc, hs, ⟨⟨fun x => η x, hη.continuous.comp continuous_subtypeVal⟩,
    ⟨C + C, fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hC _) (hC _))⟩⟩,
    fun _ => rfl, fun x => ?_⟩
  have h := hd x
  rw [show g x = φ x from dite_eq_left x.property, dist_comm, Real.dist_eq] at h
  exact h

open Classical in
/-- prop:lift#step8. For either signed height function s = ±u,
the negative density has vanishing mass. The positive densities converge against
all bounded continuous tests, hence also vaguely, with the right masses. The last
clause is (R5) for this sign. -/
theorem step8 (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p c₀ C₀ : ℝ) (hc : 0 < c₀) (hC : 0 ≤ C₀)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hco : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z,
      c₀ * len z ^ p - C₀ ≤ dot (a x z) z)
    (s : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
    let B := fun N : ℝ => {y | N < s y ∧ s y < 2 * N}.indicator (fun y => dot (a y (G y)) (G y))
    let D := fun N x => N⁻¹ * B N x
    (∀ N : ℝ, 0 < N → Integrable (B N) (volume.restrict (Ω : Set (Fin n → ℝ)))) →
    (∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), η x * B N x) atTop
        (𝓝 (∫ x, η (x : Fin n → ℝ) ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω))))) →
    Tendsto (fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), B N x) atTop
      (𝓝 ((μ : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)) →
    (∀ N : ℝ, 0 < N →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), max (-D N x) 0 ≤ C₀ / N) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), max (-D N x) 0) ≤
        C₀ * volume.real (Ω : Set (Fin n → ℝ)) / N) ∧
    Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), max (-D N x) 0) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), max (D N x) 0) atTop
      (𝓝 ((μ : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ)) ∧
    ∀ φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ,
      let f := fun x => if hx : x ∈ Problem.dirichlet.carrier Ω then φ ⟨x, hx⟩ else 0
      Tendsto (fun N => ∫ x in (Ω : Set (Fin n → ℝ)), f x * max (D N x) 0) atTop
        (𝓝 (∫ x, φ x ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω)))) ∧
      (∀ N : ℝ, 0 < N → Integrable (fun x => B N x * f x)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      Tendsto (fun N => N⁻¹ * ∫ x in (Ω : Set (Fin n → ℝ)), B N x * f x) atTop
        (𝓝 (∫ x, φ x ∂(μ : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  intro B D hi htest hmass
  let V := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hD (N : ℝ) : Integrable (D N) V := by
    rcases lt_or_ge 0 N with hN | hN
    · exact (hi N hN).const_mul _
    have hz : D N = 0 := by
      funext x
      have h : x ∉ {y | N < s y ∧ s y < 2 * N} := by
        rintro ⟨h₁, h₂⟩
        linarith
      simp only [D, B, Set.indicator_of_notMem h, mul_zero, Pi.zero_apply]
    rw [hz]
    exact integrable_zero _ _ _
  have hn (N : ℝ) (hN : 0 < N) : (∀ᵐ x ∂V, max (-D N x) 0 ≤ C₀ / N) ∧
      (∫ x, max (-D N x) 0 ∂V) ≤ C₀ * volume.real (Ω : Set (Fin n → ℝ)) / N := by
    have hbound : ∀ᵐ x ∂V, max (-D N x) 0 ≤ C₀ / N := by
      filter_upwards [hco] with x hx
      refine max_le ?_ (div_nonneg hC hN.le)
      have hB : -B N x ≤ C₀ := by
        unfold B
        rw [Set.indicator]
        split
        · have hz := mul_nonneg hc.le (Real.rpow_nonneg (len_nonneg (G x)) p)
          linarith only [hx (G x), hz]
        · simpa only [neg_zero] using hC
      rw [show -D N x = (-B N x) / N by unfold D; ring]
      exact div_le_div_of_nonneg_right hB hN.le
    refine ⟨hbound, (integral_mono_ae (hD N).neg.pos_part (integrable_const _) hbound).trans_eq ?_⟩
    rw [integral_const, smul_eq_mul, show V.real Set.univ = volume.real (Ω : Set (Fin n → ℝ))
      by simp [V, measureReal_def]]
    ring
  have hn0 : Tendsto (fun N => ∫ x, max (-D N x) 0 ∂V) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun N hN => (hn N hN).2)
      (tendsto_const_nhds.div_atTop tendsto_id)
  let Y := ↥(Problem.dirichlet.carrier Ω)
  have hΩ : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have : LocallyCompactSpace Y := Ω.isOpen.locallyCompactSpace
  let ρ : Measure Y := Measure.comap Subtype.val volume
  let d := fun N (x : Y) => D N x
  have hdi (N) : Integrable (d N) ρ := (integrableOn_iff_comap_subtypeVal hΩ).mp (hD N)
  have hneg : Tendsto (fun N => ∫ x, max (-d N x) 0 ∂ρ) atTop (𝓝 0) :=
    hn0.congr fun N => (integral_subtype_comap hΩ (fun x => max (-D N x) 0)).symm
  have hm : Tendsto (fun N => ∫ x, d N x ∂ρ) atTop (𝓝 ((μ : Measure Y).real Set.univ)) := by
    refine hmass.congr fun N => ?_
    rw [← integral_const_mul]
    exact (integral_subtype_comap hΩ (D N)).symm
  obtain ⟨hpos, hlim⟩ := signed_narrow ρ d hdi μ hneg (by
    intro φ δ hδ
    obtain ⟨η, hη, hc, hs, ψ, he, hδ'⟩ := smooth_approx Ω φ δ hδ
    refine ⟨ψ, hδ', ?_⟩
    simp only [he]
    refine (htest η hη hc hs).congr fun N => ?_
    rw [← integral_const_mul, ← integral_subtype_comap hΩ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change N⁻¹ * (η x * B N x) = η x * (N⁻¹ * B N x)
    ring) hm
  refine ⟨hn, hn0, hpos.congr fun N => integral_subtype_comap hΩ (fun x => max (D N x) 0), ?_⟩
  intro φ f
  have he (x : Y) : f x = φ x := dite_eq_left x.property
  refine ⟨(hlim φ).1.congr fun N => ?_, fun N hN => ?_, (hlim φ).2.congr fun N => ?_⟩
  · rw [← integral_subtype_comap hΩ]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [he, d])
  · apply (integrableOn_iff_comap_subtypeVal hΩ).mpr
    have hi' : Integrable (fun x : Y => B N x) ρ :=
      (integrableOn_iff_comap_subtypeVal hΩ).mp (hi N hN)
    refine (hi'.bdd_mul φ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => φ.norm_coe_le_norm x)).congr ?_
    filter_upwards with x
    change φ x * B N x = B N x * f x
    rw [he, mul_comm]
  · rw [← integral_const_mul, ← integral_subtype_comap hΩ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change φ x * (N⁻¹ * B N x) = N⁻¹ * (B N x * f x)
    rw [he]
    ring

end PLaplace.Paper.prop_lift

end
