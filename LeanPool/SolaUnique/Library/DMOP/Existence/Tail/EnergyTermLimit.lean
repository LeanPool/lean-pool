/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductTermLimits
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.ScalarComposition

/-!
# The energy term of the product identity

Strong convergence of truncated gradients yields convergence of the
truncated energy densities and the energy term for smooth tests.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- The energy term from the convergence of the truncated energies: if `w_j → u` a.e. and the
energy densities `a(x, ξ_j)·ξ_j` of the truncated gradients `ξ_j = 1_{|w_j|<M} Dw_j` converge in
`L¹(Ω)` to `a(x, ξ)·ξ`, `ξ = 1_{|u|<M} G`, then `∫ h'(w_j) φ a(x, Dw_j)·Dw_j → ∫ h'(u) φ a(x, G)·G`
for every Lipschitz `h` with continuous `h'`, constant off `[-M, M]`, and bounded `φ`. The
truncations `v_j` of `w_j` and `V` of `u` supply the integrability (`DE1_memLp_flux`). -/
theorem DE1_tendsto_energy {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {w : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {M : ℝ} (v : ℕ → SobolevSpace Ω p)
    (hvg : ∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |(w j).value x| < M then (w j).grad x else 0))
    (V : SobolevSpace Ω p)
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) (hhc : Continuous (deriv h))
    (hhM : ∀ t, M ≤ t → h t = h M) (hhm : ∀ t, t ≤ -M → h t = h (-M))
    {φ : (Fin n → ℝ) → ℝ} (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hE : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      |dot (a x ({x | |(w j).value x| < M}.indicator (fun x => WithLp.ofLp ((w j).grad x)) x))
          ({x | |(w j).value x| < M}.indicator (fun x => WithLp.ofLp ((w j).grad x)) x) -
        dot (a x ({x | |u x| < M}.indicator G x)) ({x | |u x| < M}.indicator G x)|) atTop
      (𝓝 0)) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x *
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * dot (a x (G x)) (G x))) := by
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |φ x| ≤ Cφ :=
    ⟨_, lpNorm_nonneg, (ae_le_lpNorm_exponent_top hφb).mono fun x hx => by
      rwa [Real.norm_eq_abs] at hx⟩
  -- the truncated energy densities
  obtain ⟨ej, hej⟩ : ∃ ej : ℕ → (Fin n → ℝ) → ℝ, ej = fun j x =>
      dot (a x ({x | |(w j).value x| < M}.indicator (fun x => WithLp.ofLp ((w j).grad x)) x))
        ({x | |(w j).value x| < M}.indicator (fun x => WithLp.ofLp ((w j).grad x)) x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Fin n → ℝ) → ℝ, e = fun x =>
      dot (a x ({x | |u x| < M}.indicator G x)) ({x | |u x| < M}.indicator G x) := ⟨_, rfl⟩
  have hdot : ∀ y : SobolevSpace Ω p, Integrable (fun x => dot (a x (WithLp.ofLp (y.grad x)))
      (WithLp.ofLp (y.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun y => by
    have hDy : AEStronglyMeasurable (fun x => WithLp.ofLp (y.grad x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    refine ((DE1_memLp_flux hp ha hk₀ hgrow y).integrable_mul (Lp.memLp y.grad).norm).mono'
      (continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha
          hDy).prodMk hDy))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_dot_le (a x (WithLp.ofLp (y.grad x))) (WithLp.ofLp (y.grad x))
    rw [← norm_ofLp_eq_len (y.grad x)] at h1
    exact h1
  have hej_int : ∀ j, Integrable (ej j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => by
    refine (hdot (v j)).congr ?_
    filter_upwards [hvg j] with x hx
    rw [hej]
    have hx' : WithLp.ofLp ((v j).grad x) =
        {x | |(w j).value x| < M}.indicator (fun x => WithLp.ofLp ((w j).grad x)) x := by
      rw [hx]
      by_cases hw : |(w j).value x| < M
      · simp only [hw, ↓reduceIte, Set.indicator_of_mem (show x ∈ {x | |(w j).value x| < M}
          from hw)]
      · simp only [hw, ↓reduceIte, Set.indicator_of_notMem (show x ∉ {x | |(w j).value x| < M}
          from hw)]
        rfl
    rw [hx']
  have he_int : Integrable e (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hdot V).congr ?_
    filter_upwards [hVg] with x hx
    rw [he, hx]
  -- the energy terms in terms of the truncated densities
  have eqj : ∀ j x, deriv h ((w j).value x) * φ x *
      dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((w j).grad x)) =
      deriv h ((w j).value x) * φ x * ej j x := fun j x => by
    rw [hej]
    beta_reduce
    by_cases hw : |(w j).value x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |(w j).value x| < M} from hw)]
    · rw [deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hw), zero_mul, zero_mul, zero_mul]
  have eq0 : ∀ x, deriv h (u x) * φ x * dot (a x (G x)) (G x) = deriv h (u x) * φ x * e x :=
    fun x => by
      rw [he]
      beta_reduce
      by_cases hux : |u x| < M
      · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux)]
      · rw [deriv_eq_zero_of_constOutside hhM hhm (not_lt.1 hux), zero_mul, zero_mul, zero_mul]
  simp only [eqj, eq0]
  have hdb : ∀ t, |deriv h t| ≤ L := fun t => by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hL
  have hwm : ∀ j, AEStronglyMeasurable (fun x => deriv h ((w j).value x) * φ x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (hhc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul hφb.aestronglyMeasurable
  have hb : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖deriv h ((w j).value x) * φ x‖ ≤ L * Cφ := fun j => by
    filter_upwards [hCφ] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hdb _) hx (abs_nonneg _) L.2
  -- split: `h'(w_j) φ (e_j - e)` and `(h'(w_j) - h'(u)) φ e`
  have i1 : ∀ j, Integrable (fun x => deriv h ((w j).value x) * φ x * (ej j x - e x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((hej_int j).sub he_int).bdd_mul (hwm j) (hb j)
  have i2 : ∀ j, Integrable (fun x => deriv h ((w j).value x) * φ x * e x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => he_int.bdd_mul (hwm j) (hb j)
  have hsplit : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x * ej j x =
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x * (ej j x - e x)) +
        ∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x * e x := fun j => by
    rw [← integral_add (i1 j) (i2 j)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      deriv h ((w j).value x) * φ x * (ej j x - e x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hE' : Tendsto (fun j => L * Cφ * ∫ x in (Ω : Set (Fin n → ℝ)), |ej j x - e x|) atTop
        (𝓝 0) := by
      have := hE.const_mul (L * Cφ)
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      rw [hej, he]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hE'
    rw [← integral_const_mul]
    have i3 : Integrable (fun x => L * Cφ * |ej j x - e x|)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := (((hej_int j).sub he_int).abs).const_mul _
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (i1 j).norm i3 ?_)
    filter_upwards [hb j] with x hx
    rw [norm_mul, Real.norm_eq_abs (ej j x - e x)]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), deriv h ((w j).value x) * φ x * e x)
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * φ x * e x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => L * Cφ * |e x|)
      (fun j => (hwm j).mul he_int.aestronglyMeasurable) (he_int.abs.const_mul _)
      (fun j => ?_) ?_
    · filter_upwards [hb j] with x hx
      rw [norm_mul, Real.norm_eq_abs (e x)]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · filter_upwards [hu] with x hx
      exact (((hhc.tendsto _).comp hx).mul_const _).mul_const _
  have := h1.add h2
  rw [zero_add] at this
  exact this.congr fun j => (hsplit j).symm

/-- Domination preserves uniform integrability. -/
theorem DE1_unifIntegrable_of_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {q : ENNReal} {f : ℕ → α → E} {g : ℕ → α → F}
    (hg : UnifIntegrable g q μ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ ‖g i x‖) : UnifIntegrable f q μ := by
  rw [unifIntegrable_iff'] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun i s hs hμs => (eLpNorm_mono_ae (hf i).restrict ?_).trans (h i s hs hμs)⟩
  exact ae_restrict_of_ae (hfg i)

/-- Continuity of the energy density under strong convergence (Vitali): if `ξ_j → ξ` in `Lᵖ` and
a.e., then `a(x, ξ_j)·ξ_j → a(x, ξ)·ξ` in `L¹`. The densities are dominated by
`Λ |k₀|^{p'} + 2 Λ |ξ_j|^p` (growth bound and Young), which is uniformly integrable. -/
theorem DE1_energy_of_strong {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a) {Λ : ℝ} (hΛ : 0 < Λ)
    {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (v : ℕ → SobolevSpace Ω p) (V : SobolevSpace Ω p)
    (hstrong : Tendsto (fun j => ‖(v j).grad - V.grad‖) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (WithLp.ofLp (V.grad x)))) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      |dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x)) -
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))|) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  -- measurability and integrability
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
  -- the dominating family `Λ |k₀|^{p'} + ‖c Dv_j‖^p`, `c^p = 2Λ`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * Λ) ^ p⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcp : c ^ p = 2 * Λ := by
    rw [hc, Real.rpow_inv_rpow (by positivity) hp0.ne']
  have hK : MemLp (fun x => Λ * |k₀ x| ^ (p / (p - 1))) 1
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h1 := hk₀.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at h1
    exact memLp_one_iff_integrable.2 ((h1.const_mul Λ).congr (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs]))
  have hUIp : UnifIntegrable (fun j => ⇑(c • (v j).grad)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine unifIntegrable_of_tendsto_Lp (ENNReal.one_le_ofReal.2 Fact.out) ENNReal.ofReal_ne_top
      (fun j => Lp.memLp _) (Lp.memLp (c • V.grad)) ?_
    have e : ∀ j, eLpNorm (⇑(c • (v j).grad) - ⇑(c • V.grad)) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) = ENNReal.ofReal (c * ‖(v j).grad - V.grad‖) := by
      intro j
      have h1 : ‖c • (v j).grad - c • V.grad‖ = c * ‖(v j).grad - V.grad‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc0]
      rw [← h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    simp only [e]
    have := ENNReal.tendsto_ofReal (hstrong.const_mul c)
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  have hUI1 : UnifIntegrable (fun j x => ‖(c • (v j).grad) x‖ ^ p) 1
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [unifIntegrable_iff'] at hUIp ⊢
    intro ε hε
    by_cases hεt : ε = ⊤
    · refine ⟨1, one_pos, fun j s _ _ => ?_⟩
      rw [hεt]
      exact le_top
    obtain ⟨δ, hδ, h⟩ := hUIp (ε ^ p⁻¹) (ENNReal.rpow_pos hε hεt)
    refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
    rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable _).restrict hp0, one_mul]
    calc eLpNorm (⇑(c • (v j).grad)) (ENNReal.ofReal p)
          ((volume.restrict (Ω : Set (Fin n → ℝ))).restrict s) ^ p
        ≤ (ε ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow (h j s hs hμs) hp0.le
      _ = ε := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hUI : UnifIntegrable (fun j x => Λ * |k₀ x| ^ (p / (p - 1)) +
      ‖(c • (v j).grad) x‖ ^ p) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (unifIntegrable_const le_rfl ENNReal.one_ne_top hK).add hUI1 le_rfl
  -- domination of the energy densities
  have hdom : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x))‖ ≤
        ‖Λ * |k₀ x| ^ (p / (p - 1)) + ‖(c • (v j).grad) x‖ ^ p‖ := fun j => by
    filter_upwards [hgrow, Lp.coeFn_smul c (v j).grad] with x hx hsm
    have hl := len_nonneg (WithLp.ofLp ((v j).grad x))
    have hk := hx.1
    have hn : ‖(c • (v j).grad) x‖ ^ p = 2 * Λ * len (WithLp.ofLp ((v j).grad x)) ^ p := by
      rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc0, Real.mul_rpow hc0
        (norm_nonneg _), hcp, norm_ofLp_eq_len]
    rw [hn, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h1 := abs_dot_le (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x))
    have h2 := hx.2 (WithLp.ofLp ((v j).grad x))
    have hy := Real.young_inequality_of_nonneg hk hl hpq
    have e3 : len (WithLp.ofLp ((v j).grad x)) ^ (p - 1) * len (WithLp.ofLp ((v j).grad x)) =
        len (WithLp.ofLp ((v j).grad x)) ^ p := by
      rw [← Real.rpow_add_one' hl (by linarith), sub_add_cancel]
    have h4 : k₀ x ^ (p / (p - 1)) / (p / (p - 1)) ≤ k₀ x ^ (p / (p - 1)) :=
      div_le_self (Real.rpow_nonneg hk _) (by rw [le_div_iff₀ hp1]; linarith)
    have h5 : len (WithLp.ofLp ((v j).grad x)) ^ p / p ≤ len (WithLp.ofLp ((v j).grad x)) ^ p :=
      div_le_self (Real.rpow_nonneg hl _) (by linarith)
    have h6 : |k₀ x| ^ (p / (p - 1)) = k₀ x ^ (p / (p - 1)) := by rw [abs_of_nonneg hk]
    rw [h6]
    calc |dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x))|
        ≤ len (a x (WithLp.ofLp ((v j).grad x))) * len (WithLp.ofLp ((v j).grad x)) := h1
      _ ≤ Λ * (k₀ x + len (WithLp.ofLp ((v j).grad x)) ^ (p - 1)) *
          len (WithLp.ofLp ((v j).grad x)) := mul_le_mul_of_nonneg_right h2 hl
      _ = Λ * (k₀ x * len (WithLp.ofLp ((v j).grad x))) +
          Λ * len (WithLp.ofLp ((v j).grad x)) ^ p := by rw [← e3]; ring
      _ ≤ Λ * (k₀ x ^ (p / (p - 1)) + len (WithLp.ofLp ((v j).grad x)) ^ p) +
          Λ * len (WithLp.ofLp ((v j).grad x)) ^ p := by
        have := mul_le_mul_of_nonneg_left (hy.trans (add_le_add h4 h5)) hΛ.le
        linarith
      _ = _ := by ring
  have hui := DE1_unifIntegrable_of_le hUI (fun j => hfm (v j)) hdom
  -- Vitali
  have hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Tendsto (fun j =>
      dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x))) atTop
      (𝓝 (dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)))) := by
    filter_upwards [hae, ha.2] with x h1 h2
    exact (continuous_dot.tendsto _).comp (((h2.tendsto _).comp h1).prodMk_nhds h1)
  have hv := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun j => hfm (v j))
    (memLp_one_iff_integrable.2 (hdot V)) hui hlim
  have e : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)),
      |dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x)) -
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))| =
      (eLpNorm ((fun x => dot (a x (WithLp.ofLp ((v j).grad x))) (WithLp.ofLp ((v j).grad x))) -
        fun x => dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))) 1
        (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := fun j => by
    have hm := (hfm (v j)).sub (hfm V)
    rw [eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
    rfl
  simp only [e]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  rw [ENNReal.toReal_zero] at this
  exact this

/-- A.e. convergence of the truncated gradients `1_{|w_j|<M} Dw_j → 1_{|u|<M} G`: off the level
set `{|u| = M}` the indicators converge, and on it `G = 0` a.e. (vanishing of the weak gradient on
null preimages applied to `T_{M+1} u`). -/
theorem DE1_trunc_grad_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    {M : ℝ} (hM : 0 < M) (v : ℕ → SobolevSpace Ω p)
    (hvg : ∀ j, ⇑(v j).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |(w j).value x| < M then (w j).grad x else 0))
    (V : SobolevSpace Ω p)
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    (V' : SobolevSpace Ω p)
    (hV'v : V'.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc (M + 1) (by linarith) (u x)))
    (hV'g : (fun x => WithLp.ofLp (V'.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M + 1}.indicator G) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (WithLp.ofLp (V.grad x))) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  -- `G = 0` a.e. on `{|u| = M}`
  have hN : volume ({M, -M} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hst := grad_zero_on_null_preimage hp1 (DE1_memSobolevLoc hp1 V') hN
  have hlev : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |u x| = M → G x = 0 := by
    filter_upwards [hst, hV'v, hV'g] with x h1 h2 h3 hux
    have hlt : |u x| < M + 1 := by linarith
    have hv : V'.value x = u x := by rw [h2, DE1_trunc_of_abs_le hM1 hlt.le]
    have hmem : V'.value x ∈ ({M, -M} : Set ℝ) := by
      rw [hv]
      rcases abs_eq hM.le |>.1 hux with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h4 := h1 hmem
    rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M + 1} from hlt)] at h3
    rw [← h3]
    funext i
    exact congrFun h4 i
  filter_upwards [hu, hG, ae_all_iff.2 hvg, hVg, hlev] with x h1 h2 h3 h4 h5
  have hv : ∀ j, WithLp.ofLp ((v j).grad x) =
      if |(w j).value x| < M then WithLp.ofLp ((w j).grad x) else 0 := fun j => by
    rw [h3 j]
    split_ifs <;> rfl
  simp only [hv]
  rw [h4]
  have hab := (continuous_abs.tendsto _).comp h1
  rcases lt_trichotomy (|u x|) M with hlt | heq | hgt
  · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hlt)]
    refine h2.congr' ?_
    filter_upwards [hab.eventually_lt_const hlt] with j hj
    simp only [Function.comp_apply] at hj
    simp only [hj, ↓reduceIte]
  · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} by
      simp only [Set.mem_ofPred_eq, heq, lt_irrefl, not_false_eq_true])]
    have hG0 := h5 heq
    refine squeeze_zero_norm (fun j => ?_) (by simpa [hG0] using h2.norm)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} by
      simp only [Set.mem_ofPred_eq, not_lt]
      exact hgt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hab.eventually_const_lt hgt] with j hj
    simp only [Function.comp_apply] at hj
    simp only [show ¬ |(w j).value x| < M from not_lt.2 hj.le, ↓reduceIte]

end PLaplace.DMOP

end
