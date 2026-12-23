/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Rellich
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanPool.SolaUnique.Library.Common.Mollification

/-!
# Poincaré–Wirtinger on connected bounded Lipschitz domains

On a connected bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < n`, there is `C > 0` with
`‖u‖_{Lˢ(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}` for every `u ∈ W^{1,s}(Ω)` with `∫_Ω u = 0`
`poincare_zero_mean_domain`.

The argument, by contradiction:
* If no `C` works, there are `u_j` with `∫_Ω u_j = 0` and `(j + 1) ‖Du_j‖ < ‖u_j‖`; the normalized
  `v_j = u_j / ‖u_j‖` have `‖v_j‖_{Lˢ} = 1`, `‖Dv_j‖_{Lˢ} ≤ 1/(j+1)`, and are bounded in
  `W^{1,s}(Ω)` (`DC3_norm_le`).
* The Rellich compactness theorem (`exists_subseq_ae_all_subcritical`, at `q = s`) gives a
subsequence
  converging in `Lˢ(Ω)` to some `f`. Since `Ω` has finite measure, the convergence also holds in
  `L¹(Ω)`, so integrals against bounded functions converge (`DC3_tendsto_one`,
  `DC3_tendsto_integral_mul`). Hence `∫_Ω f = 0` and, passing to the limit in the weak-gradient
  identities of `v_j` (whose gradients tend to `0`), `∫_Ω f ∂ᵢφ = 0` for every test `φ`.
* A function with zero distributional gradient is a.e. constant on every ball: its mollifications
  have zero derivative there (`fderiv_convolution_apply`, `DC3_weak_conv`,
  `PLaplace.clm_apply_eq_sum`),
  hence are constant on the ball, and they converge a.e. `DC3_ae_const_ball`. Connectedness of
  `Ω` makes the local constants agree, and a countable subcover gives `f = c` a.e. on `Ω`
  (`DC3_ae_const`).
* `∫_Ω f = 0` forces `c = 0`, so `‖v_{k_j} - f‖_{Lˢ} = ‖v_{k_j}‖_{Lˢ} = 1` does not tend to `0`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section DC3Helpers

open scoped Convolution ContDiff ENNReal
open ContinuousLinearMap Metric Set

/-- The `W^{1,s}` norm is at most the sum of the value and gradient norms. -/
theorem DC3_norm_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (w : SobolevSpace Ω s) : ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ := by
  have h : w.1 = WithLp.toLp _ (w.value, 0) + WithLp.toLp _ (0, w.grad) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  calc ‖w‖ = ‖w.1‖ := rfl
    _ ≤ ‖w.value‖ + ‖w.grad‖ := by
      rw [h]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- On a finite measure space, `Lˢ` convergence to `0` implies `L¹` convergence to `0`. -/
theorem DC3_tendsto_one {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ℝ} (hs : 1 ≤ s) {g : ℕ → α → E}
    (hg : ∀ j, AEStronglyMeasurable (g j) μ)
    (hlim : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal s) μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (g j) 1 μ) atTop (𝓝 0) := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs
  have hK : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal s).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ univ)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)]
    have : 1 / s ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
    linarith
  have hup := ENNReal.Tendsto.mul_const hlim (Or.inr hK)
  rw [zero_mul] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
    fun j => eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 (hg j)

/-- `L¹` convergence passes to integrals against a bounded function. -/
theorem DC3_tendsto_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {g₀ : α → ℝ} (hg : ∀ j, Integrable (g j) μ) (hg₀ : Integrable g₀ μ)
    (hlim : Tendsto (fun j => eLpNorm (g j - g₀) 1 μ) atTop (𝓝 0))
    {h : α → ℝ} (hh : AEStronglyMeasurable h μ) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) :
    Tendsto (fun j => ∫ x, g j x * h x ∂μ) atTop (𝓝 (∫ x, g₀ x * h x ∂μ)) := by
  refine tendsto_integral_of_L1 _ (hg₀.mul_bdd hh (Eventually.of_forall hM)).aestronglyMeasurable
    (Eventually.of_forall fun j => (hg j).mul_bdd hh (Eventually.of_forall hM)) ?_
  have hb : ∀ j, ∫⁻ x, ‖g j x * h x - g₀ x * h x‖ₑ ∂μ ≤
      ENNReal.ofReal M * eLpNorm (g j - g₀) 1 μ := by
    intro j
    rw [eLpNorm_one_eq_lintegral_eNorm ((hg j).aestronglyMeasurable.sub hg₀.aestronglyMeasurable),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    simp only [Pi.sub_apply]
    rw [← sub_mul, eNorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  have hup := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le) hb

/-- A zero weak-gradient identity against the reflected test `t ↦ ψ(y - t)` makes the derivative
of the mollification vanish: `∫ V(t) ∂ᵢψ(y - t) dt = 0`. -/
theorem DC3_weak_conv {n : ℕ} {V : (Fin n → ℝ) → ℝ} {ψ : (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (y : Fin n → ℝ) (i : Fin n)
    (hW : ∫ t, V t * fderiv ℝ (fun t => ψ (y - t)) t (Pi.single i 1) = 0) :
    ∫ t, V t * fderiv ℝ ψ (y - t) (Pi.single i 1) = 0 := by
  have hd : ∀ t, fderiv ℝ (fun t => ψ (y - t)) t (Pi.single i 1) =
      -fderiv ℝ ψ (y - t) (Pi.single i 1) := by
    intro t
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (y - t)) (y - t) :=
      ((hψ.differentiable (by simp)) (y - t)).hasFDerivAt
    have h2 : HasFDerivAt (fun t => ψ (y - t))
        ((fderiv ℝ ψ (y - t)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) t :=
      h1.comp t ((hasFDerivAt_id t).const_sub y)
    rw [h2.fderiv]
    simp
  simp_rw [hd, mul_neg, integral_neg, neg_eq_zero] at hW
  exact hW

/-- An integrable function whose distributional gradient vanishes on `B(x₀, 2r)` is a.e. constant
on `B(x₀, r)`. -/
theorem DC3_ae_const_ball {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : Integrable F volume)
    {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball x₀ (2 * r) → ∫ x, F x * fderiv ℝ φ x (Pi.single i 1) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (ball x₀ r)), F x = c := by
  let φ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨r / ((k : ℝ) + 1) / 2, r / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [φ]
    ring
  have h'φ : ∀ᶠ k in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
    Eventually.of_forall fun k => le_of_eq (by simp only [φ]; ring)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    hφ h'φ hF.locallyIntegrable
  have hrOut : ∀ k, (φ k).rOut ≤ r := fun k => by
    simp only [φ]
    exact div_le_self hr.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hconst : ∀ k, ∀ x ∈ ball x₀ r,
      ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] F) x =
        ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] F) x₀ := by
    intro k
    set ψ := (φ k).normed volume with hψ_def
    have hψ : ContDiff ℝ ∞ ψ := (φ k).contDiff_normed
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
    have hψc : HasCompactSupport ψ := (φ k).hasCompactSupport_normed
    have hswap : ∀ y, (ψ ⋆[lsmul ℝ ℝ, volume] F) y = (F ⋆[lsmul ℝ ℝ, volume] ψ) y := by
      intro y
      rw [convolution_lsmul_swap, convolution_def]
      simp only [lsmul_apply, smul_eq_mul, mul_comm]
    have hD : ∀ y, HasFDerivAt (F ⋆[lsmul ℝ ℝ, volume] ψ)
        ((F ⋆[(lsmul ℝ ℝ).precompR (Fin n → ℝ), volume] fderiv ℝ ψ) y) y := fun y =>
      hψc.hasFDerivAt_convolution_right _ hF.locallyIntegrable hψ1 y
    have hD0 : ∀ y ∈ ball x₀ r,
        (F ⋆[(lsmul ℝ ℝ).precompR (Fin n → ℝ), volume] fderiv ℝ ψ) y = 0 := by
      intro y hy
      refine ContinuousLinearMap.ext fun e => ?_
      rw [show (0 : (Fin n → ℝ) →L[ℝ] ℝ) e = 0 from rfl, PLaplace.clm_apply_eq_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [fderiv_convolution_apply hF.locallyIntegrable hψ1 hψc]
      refine mul_eq_zero_of_right _ (DC3_weak_conv hψ y i ?_)
      refine hW i _ (hψ.comp (contDiff_const.sub contDiff_id))
        (hψc.comp_homeomorph (Homeomorph.subLeft y)) ?_
      have hsupp : Function.support (fun t => ψ (y - t)) ⊆ closedBall y (φ k).rOut := by
        intro t ht
        have hmem : y - t ∈ ball (0 : Fin n → ℝ) (φ k).rOut := by
          rw [← (φ k).support_normed_eq (μ := volume)]
          exact ht
        rw [mem_ball_zero_iff] at hmem
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        exact hmem.le
      refine (closure_minimal hsupp isClosed_closedBall).trans fun t ht => ?_
      rw [mem_ball] at hy ⊢
      rw [mem_closedBall] at ht
      calc dist t x₀ ≤ dist t y + dist y x₀ := dist_triangle _ _ _
        _ < 2 * r := by linarith [hrOut k]
    intro x hx
    rw [hswap, hswap]
    have hdiff : DifferentiableOn ℝ (F ⋆[lsmul ℝ ℝ, volume] ψ) (ball x₀ r) := fun y _ =>
      (hD y).differentiableAt.differentiableWithinAt
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected hdiff
      (fun y hy => by rw [(hD y).fderiv, hD0 y hy]; rfl) hx (mem_ball_self hr)
  have hpos : volume (ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hae' : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), x ∈ ball x₀ r ∧
      Tendsto (fun k => ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] F) x) atTop (𝓝 (F x)) :=
    (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae hae)
  have := ae_restrict_neBot.2 hpos
  obtain ⟨y₀, hy₀, hy₀t⟩ := hae'.exists
  refine ⟨F y₀, ?_⟩
  filter_upwards [hae'] with x hx
  refine tendsto_nhds_unique hx.2 (hy₀t.congr fun k => ?_)
  rw [hconst k y₀ hy₀, hconst k x hx.1]

/-- On a connected open set, a function with zero distributional gradient is a.e. constant. -/
theorem DC3_ae_const {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f U volume)
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x in U, f x * fderiv ℝ φ x (Pi.single i 1) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict U), f x = c := by
  have hloc : ∀ x ∈ U, ∃ r > 0, ∃ c : ℝ, ∀ᵐ y ∂(volume.restrict (ball x r)), f y = c := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hFi : Integrable (U.indicator f) volume := hf.integrable_indicator hU.measurableSet
    obtain ⟨c, hc⟩ := DC3_ae_const_ball hFi (x₀ := x) (half_pos hε) (fun i φ hφ hφc hφs => by
      have hs : tsupport φ ⊆ U := hφs.trans ((ball_subset_ball (by linarith)).trans hball)
      refine Eq.trans ?_ (hW i φ hφ hφc hs)
      rw [← integral_indicator hU.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ U <;> simp [hy])
    refine ⟨ε / 2, half_pos hε, c, ?_⟩
    filter_upwards [hc, ae_restrict_mem measurableSet_ball] with y hy hyb
    rw [← hy, Set.indicator_of_mem (hball (ball_subset_ball (by linarith) hyb))]
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨r₀, hr₀, c₀, hc₀⟩ := hloc x₀ hx₀
  have hmono : ∀ {x z : Fin n → ℝ} {r c : ℝ}, z ∈ ball x r →
      (∀ᵐ y ∂(volume.restrict (ball x r)), f y = c) →
      ∀ᵐ y ∂(volume.restrict (ball z (r - dist z x))), f y = c := fun _ h =>
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) h
  let A : Set (Fin n → ℝ) := {x | ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball x r)), f y = c₀}
  let B : Set (Fin n → ℝ) :=
    {x | ∃ r > 0, ∃ c ≠ c₀, ∀ᵐ y ∂(volume.restrict (ball x r)), f y = c}
  have hAo : IsOpen A := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, h⟩ := hx
    exact ⟨r, hr, fun z hz => ⟨r - dist z x, sub_pos.2 (mem_ball.1 hz), hmono hz h⟩⟩
  have hBo : IsOpen B := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, c, hc, h⟩ := hx
    exact ⟨r, hr, fun z hz => ⟨r - dist z x, sub_pos.2 (mem_ball.1 hz), c, hc, hmono hz h⟩⟩
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := by
    rintro x ⟨r, hr, h⟩ ⟨r', hr', c, hc, h'⟩
    have hpos : volume (ball x (min r r')) ≠ 0 := (measure_ball_pos volume x (lt_min hr hr')).ne'
    have := ae_restrict_neBot.2 hpos
    obtain ⟨y, hy1, hy2⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left r r')) h).and
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right r r')) h')).exists
    exact hc (hy2.symm.trans hy1)
  have hcover : U ⊆ A ∪ B := by
    intro x hx
    obtain ⟨r, hr, c, h⟩ := hloc x hx
    by_cases hcc : c = c₀
    · exact Or.inl ⟨r, hr, by rw [← hcc]; exact h⟩
    · exact Or.inr ⟨r, hr, c, hcc, h⟩
  have hempty : U ∩ (A ∩ B) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    exact fun h => hdisj x h.2.1 h.2.2
  rcases (isPreconnected_iff_subset_of_disjoint.1 hUc) A B hAo hBo hcover hempty with hUA | hUB
  swap
  · exact (hdisj x₀ ⟨r₀, hr₀, hc₀⟩ (hUB hx₀)).elim
  have hUA' : ∀ x ∈ U, ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball x r)), f y = c₀ :=
    fun x hx => hUA hx
  choose! r hr hae using hUA'
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : U => ball (i : Fin n → ℝ) (r i)) (fun _ => isOpen_ball)
  have hsub : U ⊆ ⋃ i ∈ T, ball (i : Fin n → ℝ) (r i) := by
    rw [hTU]
    intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
  exact ⟨c₀, ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff _ hT _).2 fun i _ => hae i i.2)⟩

end DC3Helpers

/-- Poincaré for zero-mean functions on a connected bounded Lipschitz domain: if
`∫_Ω u = 0` then `‖u‖_{Lˢ(Ω)} ≤ C ‖Du‖_{Lˢ(Ω)}`. -/
theorem poincare_zero_mean_domain {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) (hc : IsConnected (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s, ∫ x in (Ω : Set (Fin n → ℝ)), u.value x = 0 →
      eLpNorm (⇑u.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        ENNReal.ofReal C * eLpNorm (⇑u.grad) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hs1 : 1 ≤ s := Fact.out
  have h1s : (1 : ENNReal) ≤ ENNReal.ofReal s := by simpa using ENNReal.ofReal_le_ofReal hs1
  have hfin : volume (Ω : Set (Fin n → ℝ)) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  by_contra hcon
  push Not at hcon
  choose u hu0 hlt using fun j : ℕ => hcon ((j : ℝ) + 1) (by positivity)
  have hab : ∀ j : ℕ, ((j : ℝ) + 1) * ‖(u j).grad‖ < ‖(u j).value‖ := by
    intro j
    have h := ENNReal.toReal_strict_mono (Lp.eLpNorm_ne_top _) (hlt j)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def,
      ← Lp.norm_def] at h
  have hapos : ∀ j, 0 < ‖(u j).value‖ := fun j =>
    (mul_nonneg (by positivity) (norm_nonneg _)).trans_lt (hab j)
  let v : ℕ → SobolevSpace Ω s := fun j => ‖(u j).value‖⁻¹ • u j
  have hvv : ∀ j, (v j).value = ‖(u j).value‖⁻¹ • (u j).value := fun j => rfl
  have hvg : ∀ j, (v j).grad = ‖(u j).value‖⁻¹ • (u j).grad := fun j => rfl
  have hvn : ∀ j, ‖(v j).value‖ = 1 := fun j => by
    rw [hvv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hapos j).ne']
  have hvgn : ∀ j : ℕ, ‖(v j).grad‖ ≤ 1 / ((j : ℝ) + 1) := fun j => by
    rw [hvg, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hapos j), mul_one_div,
      le_div_iff₀ (by positivity), mul_comm]
    exact (hab j).le
  have hvbd : ∀ j : ℕ, ‖v j‖ ≤ 2 := fun j => by
    refine (DC3_norm_le (v j)).trans ?_
    rw [hvn]
    have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith [hvgn j]
  have hv0 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (v j).value x = 0 := by
    intro j
    rw [hvv, integral_congr_ae (Lp.coeFn_smul _ _)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hu0 j, mul_zero]
  have hvL : ∀ j, eLpNorm (⇑(v j).value) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) = 1 := by
    intro j
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, hvn, ENNReal.ofReal_one]
  -- the Rellich subsequence at `q = s`
  have hns : 0 < (n : ℝ) - s := by linarith
  have hsq : s < (n : ℝ) * s / ((n : ℝ) - s) := by
    rw [lt_div_iff₀ hns]
    nlinarith
  obtain ⟨k, f, hk, -, -, hq⟩ :=
    exists_subseq_ae_all_subcritical hn Ω hb hΩ s hsn v ⟨2, hvbd⟩
  obtain ⟨-, hfm, hlim⟩ := hq s hs1 hsq
  have hlim1 : Tendsto (fun j => eLpNorm (⇑(v (k j)).value - f) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) :=
    DC3_tendsto_one hs1 (fun j => (Lp.aestronglyMeasurable _).sub hfm.aestronglyMeasurable) hlim
  have hvi : ∀ j, Integrable (⇑(v (k j)).value) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun j => (Lp.memLp _).integrable h1s
  have hfi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) := hfm.integrable h1s
  -- `∫_Ω f = 0`
  have hint : ∫ x in (Ω : Set (Fin n → ℝ)), f x = 0 := by
    have h := DC3_tendsto_integral_mul hvi hfi hlim1 (h := fun _ => (1 : ℝ))
      aestronglyMeasurable_const (M := 1) (fun _ => by simp)
    simp only [mul_one] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun j => ?_)
    exact (hv0 (k j)).symm
  -- `f` has zero weak gradient, hence is a.e. constant
  obtain ⟨c, hcf⟩ := DC3_ae_const Ω.isOpen hc.isPreconnected hfi (fun i φ hφ hφc hφs => by
    have hdc : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M₁, hM₁⟩ := (hφc.fderiv_apply ℝ (Pi.single i 1)).exists_bound_of_continuous hdc
    obtain ⟨M₂, hM₂⟩ := hφc.exists_bound_of_continuous hφ.continuous
    have hL := DC3_tendsto_integral_mul hvi hfi hlim1 hdc.aestronglyMeasurable hM₁
    have hGi : ∀ j, MemLp (fun x => (v (k j)).grad x i) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp _
    have hGs : Tendsto (fun j => eLpNorm (fun x => (v (k j)).grad x i) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      have hup : Tendsto (fun j => ENNReal.ofReal (1 / ((k j : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk.tendsto_atTop)
        rwa [ENNReal.ofReal_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => zero_le) fun j => ?_
      calc eLpNorm (fun x => (v (k j)).grad x i) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))
          ≤ eLpNorm (⇑(v (k j)).grad) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ))) :=
            eLpNorm_mono (hGi j).aestronglyMeasurable fun x => PiLp.norm_apply_le _ _
        _ = ENNReal.ofReal ‖(v (k j)).grad‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        _ ≤ ENNReal.ofReal (1 / ((k j : ℝ) + 1)) := ENNReal.ofReal_le_ofReal (hvgn (k j))
    have hR := DC3_tendsto_integral_mul (g₀ := 0) (fun j => (hGi j).integrable h1s)
      (integrable_zero _ _ _) (by
        simp only [sub_zero]
        exact DC3_tendsto_one hs1 (fun j => (hGi j).aestronglyMeasurable) hGs)
      hφ.continuous.aestronglyMeasurable hM₂
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hR
    have hEq : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)),
        (v (k j)).value x * fderiv ℝ φ x (Pi.single i 1) =
          -∫ x in (Ω : Set (Fin n → ℝ)), (v (k j)).grad x i * φ x := by
      intro j
      have hw : HasWeakGradient Ω (⇑(v (k j)).value) (fun x i => (v (k j)).grad x i) :=
        (v (k j)).2
      exact (hw i φ hφ hφc hφs).2.2
    refine tendsto_nhds_unique hL ?_
    have hR' := hR.neg
    rw [neg_zero] at hR'
    exact hR'.congr fun j => (hEq j).symm)
  -- the constant is `0`
  have hpos : 0 < volume.real (Ω : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hc.nonempty).ne' hfin.ne
  have hc0 : c = 0 := by
    have h := hint
    rw [integral_congr_ae hcf, setIntegral_const, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  have hone : ∀ j, eLpNorm (⇑(v (k j)).value - f) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) = 1 := by
    intro j
    rw [← hvL (k j)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hcf] with x hx
    simp [hx, hc0]
  have h10 : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 0) := hlim.congr hone
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h10)

end PLaplace

end
