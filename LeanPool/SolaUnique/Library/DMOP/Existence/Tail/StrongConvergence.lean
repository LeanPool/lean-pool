/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergyLimsup
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Strong convergence of truncations

The energy limsup yields uniform integrability and strong Lᵖ convergence
of the truncated gradients by Scheffé and Vitali.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Strong convergence from the energy limsup (Scheffé, then Vitali): if `Dv_j → DV` a.e. and
`limsup ∫ a(Dv_j)·Dv_j ≤ ∫ a(DV)·DV`, the energy densities converge in `L¹` (they are `≥ 0` by
coercivity), hence are uniformly integrable, hence so is `|Dv_j|^p ≤ ν⁻¹ a(Dv_j)·Dv_j`, and
`Dv_j → DV` in `Lᵖ`. -/
theorem DE1_strong_of_limsup {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a) {ν : ℝ} (hν : 0 < ν)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z)
    (v : ℕ → SobolevSpace Ω p) (V : SobolevSpace Ω p)
    (hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (WithLp.ofLp (V.grad x))))
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((v j).grad x)))
        (WithLp.ofLp ((v j).grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (V.grad x)))
        (WithLp.ofLp (V.grad x))) + ε) :
    Tendsto (fun j => ‖(v j).grad - V.grad‖) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hD : ∀ y : SobolevSpace Ω p, AEStronglyMeasurable (fun x => WithLp.ofLp (y.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y =>
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hfm : ∀ y : SobolevSpace Ω p, AEStronglyMeasurable
      (fun x => dot (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y =>
    continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha (hD
        y)).prodMk (hD y))
  have hdot : ∀ y : SobolevSpace Ω p, Integrable (fun x => dot (a x (WithLp.ofLp (y.grad x)))
      (WithLp.ofLp (y.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y => by
    refine ((DE1_memLp_flux hp ha hk₀ hgrow y).integrable_mul (Lp.memLp y.grad).norm).mono'
      (hfm y) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_dot_le (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x))
    rw [← norm_ofLp_eq_len (y.grad x)] at h1
    exact h1
  have hnn : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ν * len (WithLp.ofLp (y.grad x)) ^ p ≤
        dot (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x)) := fun y =>
    hcoer.mono fun x hx => hx _
  have hnn' : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      0 ≤ dot (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x)) := fun y =>
    (hnn y).mono fun x hx =>
      le_trans (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)) hx
  obtain ⟨E, hE⟩ : ∃ E : ℕ → (Fin n → ℝ) → ℝ, E = fun j x =>
      dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x)) := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : (Fin n → ℝ) → ℝ, E0 = fun x =>
      dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)) := ⟨_, rfl⟩
  have hEi : ∀ j, Integrable (E j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    rw [hE]
    exact hdot (v j)
  have hE0i : Integrable E0 (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [hE0]
    exact hdot V
  have hEnn : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ E j x := fun j => by
    rw [hE]
    exact hnn' (v j)
  have hE0nn : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ E0 x := by
    rw [hE0]
    exact hnn' V
  have hEae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => E j x) atTop (𝓝 (E0 x)) := by
    rw [hE, hE0]
    filter_upwards [hae, ha.2] with x h1 h2
    exact (continuous_dot.tendsto _).comp (((h2.tendsto _).comp h1).prodMk_nhds h1)
  have hlim' : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∫ x in (Ω : Set (Fin n → ℝ)), E j x ≤ (∫ x in (Ω : Set (Fin n → ℝ)), E0 x) + ε := by
    rw [hE, hE0]
    exact hlim
  -- Scheffé: `∫ |E_j - E0| → 0`
  have hpos : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (E0 x - E j x)) atTop
      (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun j x => max 0 (E0 x - E j x))
      (f := fun _ => 0) E0
      (fun j => (continuous_const.max continuous_id).comp_aestronglyMeasurable
        (hE0i.aestronglyMeasurable.sub (hEi j).aestronglyMeasurable))
      hE0i
      (fun j => by
        filter_upwards [hEnn j, hE0nn] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le h2 (by linarith))
      (by
        filter_upwards [hEae] with x hx
        have h1 : Tendsto (fun j => max 0 (E0 x - E j x)) atTop (𝓝 (max 0 (E0 x - E0 x))) :=
          (continuous_const.max (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hx
        rwa [sub_self, max_self] at h1)
    simpa using h
  have hid : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |E j x - E0 x| =
      (∫ x in (Ω : Set (Fin n → ℝ)), E j x) - (∫ x in (Ω : Set (Fin n → ℝ)), E0 x) +
        2 * ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (E0 x - E j x) := fun j => by
    have hm : Integrable (fun x => max 0 (E0 x - E j x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (integrable_zero _ _ _).sup (hE0i.sub (hEi j))
    have i1 : Integrable (fun x => E j x - E0 x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hEi j).sub hE0i
    have i2 : Integrable (fun x => 2 * max 0 (E0 x - E j x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hm.const_mul 2
    have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), |E j x - E0 x| =
        ∫ x in (Ω : Set (Fin n → ℝ)), ((E j x - E0 x) + 2 * max 0 (E0 x - E j x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change |E j x - E0 x| = E j x - E0 x + 2 * max 0 (E0 x - E j x)
      rcases le_total (E0 x) (E j x) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
    rw [e1, integral_add i1 i2, integral_sub (hEi j) hE0i, integral_const_mul]
  have hS : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), |E j x - E0 x|) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun j =>
      lt_of_lt_of_le hb (integral_nonneg fun x => abs_nonneg _), fun b hb => ?_⟩
    filter_upwards [hlim' (b / 3) (by positivity),
      hpos.eventually (gt_mem_nhds (a := b / 4) (by positivity))] with j h1 h2
    rw [hid j]
    linarith
  -- uniform integrability of the energy densities
  have hL1 : Tendsto (fun j => eLpNorm (E j - E0) 1 (volume.restrict (Ω : Set (Fin n → ℝ))))
      atTop (𝓝 0) := by
    have e : ∀ j, eLpNorm (E j - E0) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) =
        ENNReal.ofReal (∫ x in (Ω : Set (Fin n → ℝ)), |E j x - E0 x|) := fun j => by
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm
        ((hEi j).sub hE0i)]
      · rfl
      · exact ((hEi j).sub hE0i).aestronglyMeasurable
    simp only [e]
    have := ENNReal.tendsto_ofReal hS
    rwa [ENNReal.ofReal_zero] at this
  have hUIE : UnifIntegrable E 1 (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun j => memLp_one_iff_integrable.2 (hEi j)) (memLp_one_iff_integrable.2 hE0i) hL1
  -- the scaled gradients `c Dv_j`, `c^p = ν`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ν ^ p⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcp : c ^ p = ν := by
    rw [hc, Real.rpow_inv_rpow hν.le hp0.ne']
  have hUI1 : UnifIntegrable (fun j x => ‖(c • (v j).grad) x‖ ^ p) 1
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine DE1_unifIntegrable_of_le hUIE (fun j =>
      ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const _).aestronglyMeasurable)
      (fun j => ?_)
    filter_upwards [Lp.coeFn_smul c (v j).grad, hnn (v j)] with x hsm hx
    rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc0.le, Real.mul_rpow hc0.le
      (norm_nonneg _), hcp, norm_ofLp_eq_len,
      Real.norm_of_nonneg (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)), hE,
      Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  have hUIp : UnifIntegrable (fun j => ⇑(c • (v j).grad)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [unifIntegrable_iff'] at hUI1 ⊢
    intro ε hε
    by_cases hεt : ε = ⊤
    · refine ⟨1, one_pos, fun j s _ _ => ?_⟩
      rw [hεt]
      exact le_top
    obtain ⟨δ, hδ, h⟩ := hUI1 (ε ^ p) (ENNReal.rpow_pos hε hεt)
    refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
    have h1 := h j s hs hμs
    rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable _).restrict hp0, one_mul] at h1
    exact (ENNReal.rpow_le_rpow_iff hp0).1 h1
  -- Vitali
  have hconv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (c • (v j).grad) x) atTop (𝓝 ((c • V.grad) x)) := by
    filter_upwards [hae, ae_all_iff.2 fun j => Lp.coeFn_smul c (v j).grad,
      Lp.coeFn_smul c V.grad] with x hx h1 h2
    simp only [h1, h2, Pi.smul_apply]
    have hc : Continuous fun y : Fin n → ℝ => c • WithLp.toLp 2 y :=
      (PiLp.continuous_toLp 2 _).const_smul c
    have := (hc.tendsto _).comp hx
    simpa only [Function.comp_def, WithLp.toLp_ofLp] using this
  have hv := tendsto_Lp_finite_of_tendsto_ae (ENNReal.one_le_ofReal.2 Fact.out)
    ENNReal.ofReal_ne_top (fun j => Lp.aestronglyMeasurable _) (Lp.memLp (c • V.grad)) hUIp hconv
  have e : ∀ j, eLpNorm (⇑(c • (v j).grad) - ⇑(c • V.grad)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) = ENNReal.ofReal (c * ‖(v j).grad - V.grad‖) := by
    intro j
    have h1 : ‖c • (v j).grad - c • V.grad‖ = c * ‖(v j).grad - V.grad‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le]
    rw [← h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
  simp only [e] at hv
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  rw [ENNReal.toReal_zero] at h2
  have h3 : Tendsto (fun j => c * ‖(v j).grad - V.grad‖) atTop (𝓝 0) :=
    h2.congr fun j => by
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (by positivity)]
  have h4 := h3.const_mul c⁻¹
  rw [mul_zero] at h4
  refine h4.congr fun j => ?_
  rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]

theorem DE1_trunc_strong_of_approx {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : ℕ → SobolevSpace Ω p)
    (h1 : Measurable f) (h2 : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h3 : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h4 : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (h5 : ∀ j, Measurable (ρP j) ∧ Measurable (ρM j))
    (h6 : ∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C)
    (h7 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ))
    (h8 : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (h9 : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    (h10 : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (h11 : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)),
          (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
            z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (h12 : ∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (U : (Fin n → ℝ) → EReal) (hσ : StrictMono σ)
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w (σ j)).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w (σ j)).grad x)) atTop (𝓝 (G x)))
    (hU : TruncationRep hn Ω hΩ p hp u G U)
    (hmom : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∀ M : ℝ, 0 < M → ∃ (v : ℕ → SobolevSpace Ω p) (V : SobolevSpace Ω p),
      (∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w (σ j)).value x| < M then (w (σ j)).grad x else 0)) ∧
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < M}.indicator G ∧
      Tendsto (fun j => ‖(v j).grad - V.grad‖) atTop (𝓝 0) := by
  have _u := And.intro h4 (And.intro h6 (And.intro h7 hmom))
  intro M hM
  obtain ⟨C, hC⟩ := h12
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z := hfield.mono fun x hx z => (hx.2.1 z).1
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)) :=
    hfield.mono fun x hx => ⟨hx.1, fun z => (hx.2.1 z).2⟩
  have hfjm : ∀ j, AEStronglyMeasurable
      (fun x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((continuous_trunc _ _).measurable.comp h1).aestronglyMeasurable
  have hfjle : ∀ j x, |trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)| ≤ |f x| :=
    fun j x => (abs_trunc_le_both _ _ _).1
  have hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) atTop
        (𝓝 (f x)) := Eventually.of_forall fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with j hj
    have h1' : |f x| ≤ (σ j : ℝ) + 1 := by
      have e1 : |f x| ≤ (⌈|f x|⌉₊ : ℝ) := Nat.le_ceil _
      have e2 : (⌈|f x|⌉₊ : ℝ) ≤ (σ j : ℝ) := by exact_mod_cast hj.trans (hσ.id_le j)
      linarith
    exact (DE1_trunc_of_abs_le _ h1').symm
  have hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G := fun k hk => by
    obtain ⟨v, -, -, hvg, -⟩ := hU.2.2.2.2 k hk
    exact ⟨v, hvg⟩
  obtain ⟨V, hV0, hVv, hVg, -⟩ := hU.2.2.2.2 M hM
  obtain ⟨V', -, hV'v, hV'g, -⟩ := hU.2.2.2.2 (M + 1) (by linarith)
  choose v hv0 hvv hvg hvb using fun j => hC (σ j) M hM
  refine ⟨v, V, hvg, hVg, ?_⟩
  have hae := DE1_trunc_grad_ae (w := fun j => w (σ j)) hu hG hM v hvg V hVg V' hV'v hV'g
  exact DE1_strong_of_limsup hΩ hp ha hν hk₀ hgrow hcoer v V hae fun ε hε =>
    DE1_energy_limsup hn hΩ hp hpn ha hν hΛ hk₀ hcoer hgrow h2
      (fj := fun j x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) hfjm hfjle
      hfjlim h3 (ρP := fun j => ρP (σ j)) (ρM := fun j => ρM (σ j)) (fun j => (h5 (σ j)).1)
      (fun j => (h5 (σ j)).2) (fun j => hiP (σ j)) (fun j => hiM (σ j))
      (h8.comp hσ.tendsto_atTop) (h9.comp hσ.tendsto_atTop) (w := fun j => w (σ j))
      (fun j => h10 (σ j)) (fun j z hz => h11 (σ j) z hz) (C := C)
      (fun j k hk => hC (σ j) k hk) hu hG hUg
      (fun η hη => DE1_exists_carrier μp μm hd.2.2.1 hd.2.2.2.1 hη)
      (fun η hη => DE1_exists_carrier μm μp hd.2.2.1.symm hd.2.2.2.2 hη) hM v hv0 hvv hvg hvb
      V hV0 hVv hVg hε

end PLaplace.DMOP

end
