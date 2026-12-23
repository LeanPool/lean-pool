/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Liminf
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.Sequences
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# Leray–Lions stability

`tendsto_of_dual_tendsto`: in dimension `n ≥ 1`, on a bounded open `Ω`, `1 < p`, for a
Carathéodory field `a` with the Leray–Lions (DMM) structure — strict monotonicity, coercivity
`c₀ |ξ|^p - a₀ ≤ a(x, ξ)·ξ`, growth `|a(x, ξ)| ≤ c₁ |ξ|^{p-1} + a₁` with `a₀ ∈ L¹`,
`a₁ ∈ L^{p'}` — solutions `U j`, `U` of `-div a(x, DU j) = ℓ j`, `-div a(x, DU) = ℓ` in the dual
of `W^{1,p}_0(Ω)` converge in `W^{1,p}_0(Ω)` when `ℓ j → ℓ` in the dual norm.

Proof:
1. Defect identity (`RR5_defect`): testing the difference of the equations with `U j - U` gives
   `∫ δ_j = (ℓ j - ℓ)(U j - U)` for the monotonicity defect
   `δ_j = (a(x, DU j) - a(x, DU))·(DU j - DU) ≥ 0`.
2. Coercive lower bound (`exists_fluxDefect_lower_bound`, Young's inequality
`young_mul_le_with_constant`):
   `(c₀/2) |ξ|^p ≤ (a(x, ξ) - a(x, η))·(ξ - η) + B(x)` with
   `B = 2 a₀ + K₁ |DU|^p + K₂ a₁^{p'}` integrable.
3. Bounds and `∫ δ_j → 0` (`RR5_tendsto_defect`): the zero-trace Poincaré inequality
   (`norm_le_grad_of_memW10_boundedOpen`) gives `‖w‖ ≤ (C + 1) ‖Dw‖ₚ` (`RR5_norm_le_grad`), so
   `|∫ δ_j| ≤ ‖ℓ j - ℓ‖ (C + 1)(‖DU j‖ₚ + ‖DU‖ₚ)`; with step 2 this bounds `‖DU j‖ₚ`
   eventually (`RR5_le_of_rpow_le`) and forces `∫ δ_j → 0`, so `δ_j → 0` in `L¹`.
4. Gradients (`RR5_tendsto_grad`): along every subsequence, the monotonicity-to-domination lemma
   (`exists_dominated_subsubsequence`) gives a further subsequence with `δ_j → 0` a.e. and
   `δ_j ≤ H ∈ L¹`. Pointwise, the lower bound keeps `DU j (x)` bounded, and continuity and strict
   monotonicity of `a(x, ·)` force every cluster point to be `DU(x)` (`RR5_tendsto_of_defect`).
   The bound `|DU j - DU|^p ≤ 2^p ((H + B)/(c₀/2) + |DU|^p)` and dominated convergence give
   `DU j → DU` in `Lᵖ` along the subsequence; the subsequence criterion upgrades this to the
   whole sequence.
5. Values: `‖U j - U‖ ≤ (C + 1) ‖DU j - DU‖ₚ` by the zero-trace Poincaré inequality.

The domination from the monotonicity-to-domination lemma replaces the Vitali step by supplying an
integrable bound.
-/

public section

section RR5Helpers

open MeasureTheory Filter Topology

namespace PLaplace.Testing

/-- The Euclidean norm of a vector is the frozen length of its coordinates. -/
theorem RR5_norm_eq_len {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ = len (WithLp.ofLp v) := by
  rw [EuclideanSpace.norm_eq]
  simp [len, dot, sq]

/-- The dot product is additive in its first slot. -/
theorem RR5_dot_sub_left {n : ℕ} (u v w : Fin n → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- A sequence whose defect against `η` tends to zero converges to `η`, for a continuous strictly
monotone field with a coercive lower bound on the defect. -/
theorem RR5_tendsto_of_defect {n : ℕ} (A : (Fin n → ℝ) → (Fin n → ℝ)) (hA : Continuous A)
    (hmono : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (A ξ - A η) (ξ - η))
    {p c B : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (η : EuclideanSpace ℝ (Fin n))
    (hlow : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ p ≤
      dot (A (WithLp.ofLp v) - A (WithLp.ofLp η)) (WithLp.ofLp v - WithLp.ofLp η) + B)
    (v : ℕ → EuclideanSpace ℝ (Fin n))
    (hv : Tendsto (fun k => dot (A (WithLp.ofLp (v k)) - A (WithLp.ofLp η))
      (WithLp.ofLp (v k) - WithLp.ofLp η)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 η) := by
  have hof : Continuous fun w : EuclideanSpace ℝ (Fin n) => WithLp.ofLp w :=
    (PiLp.lipschitzWith_ofLp 2 fun _ : Fin n => ℝ).continuous
  have hfc : Continuous fun w : EuclideanSpace ℝ (Fin n) =>
      dot (A (WithLp.ofLp w) - A (WithLp.ofLp η)) (WithLp.ofLp w - WithLp.ofLp η) := by
    simp only [dot]
    fun_prop
  have hR : ∀ᶠ k in atTop, ‖v k‖ ≤ max 1 ((1 + B) / c) := by
    filter_upwards [hv.eventually (eventually_le_nhds one_pos)] with k hk
    rcases le_or_gt ‖v k‖ 1 with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      have h1 : ‖v k‖ ≤ ‖v k‖ ^ p := Real.self_le_rpow_of_one_le h.le hp
      have h2 := hlow (v k)
      have h3 := mul_le_mul_of_nonneg_left h1 hc.le
      rw [le_div_iff₀ hc]
      linarith
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hfreq : ∃ᶠ k in atTop,
      v (ns k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max 1 ((1 + B) / c)) :=
    ((hns.eventually hR).mono fun k hk => by simpa using hk).frequently
  obtain ⟨b, -, φ, hφ, hb⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  have hb0 : dot (A (WithLp.ofLp b) - A (WithLp.ofLp η)) (WithLp.ofLp b - WithLp.ofLp η) = 0 :=
    tendsto_nhds_unique ((hfc.tendsto b).comp hb) (hv.comp (hns.comp hφ.tendsto_atTop))
  have hbη : b = η := by
    by_contra hne
    have := hmono _ _ fun h => hne (WithLp.ofLp_injective 2 h)
    linarith
  subst hbη
  exact ⟨φ, hb⟩

/-- `‖x - y‖^p ≤ 2^p (‖x‖^p + ‖y‖^p)`. -/
theorem RR5_rpow_norm_sub_le {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 ≤ p) (x y : E) :
    ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have h1 : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    have := norm_sub_le x y
    have := le_max_left ‖x‖ ‖y‖
    have := le_max_right ‖x‖ ‖y‖
    linarith
  have h2 : max ‖x‖ ‖y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]
      have := Real.rpow_nonneg (norm_nonneg x) p
      linarith
    · rw [max_eq_left h]
      have := Real.rpow_nonneg (norm_nonneg y) p
      linarith
  calc ‖x - y‖ ^ p ≤ (2 * max ‖x‖ ‖y‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp
    _ = 2 ^ p * max ‖x‖ ‖y‖ ^ p :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by gcongr

/-- If `c X^p ≤ A + B X` with `p > 1`, then `X` is bounded in terms of `c, A, B, p`. -/
theorem RR5_le_of_rpow_le {p c A B X : ℝ} (hp : 1 < p) (hc : 0 < c) (hA : 0 ≤ A) (hX : 0 ≤ X) (h
    : c * X ^ p ≤ A + B * X) :
    X ≤ max 1 (((A + B) / c) ^ (p - 1)⁻¹) := by
  rcases le_or_gt X 1 with h1 | h1
  · exact le_max_of_le_left h1
  · refine le_max_of_le_right ?_
    have hX0 : 0 < X := by linarith
    have hsplit : X ^ p = X ^ (p - 1) * X := by
      rw [← Real.rpow_add_one hX0.ne', sub_add_cancel]
    rw [hsplit] at h
    have hAX := mul_le_mul_of_nonneg_left h1.le hA
    have h2 : c * X ^ (p - 1) ≤ A + B := by
      have : c * X ^ (p - 1) * X ≤ (A + B) * X := by nlinarith
      exact le_of_mul_le_mul_right this hX0
    have h3 : X ^ (p - 1) ≤ (A + B) / c := by
      rw [le_div_iff₀ hc]
      linarith
    have hp1 : 0 < p - 1 := by linarith
    calc X = (X ^ (p - 1)) ^ (p - 1)⁻¹ := (Real.rpow_rpow_inv hX hp1.ne').symm
      _ ≤ ((A + B) / c) ^ (p - 1)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hX _) h3 (inv_nonneg.2 hp1.le)

/-- Strong convergence of the gradients: if the monotonicity defects
`δ_j = (a(x, G_j) - a(x, G₀))·(G_j - G₀)` are integrable with integrals tending to zero, and the
defect has a coercive lower bound `c |ξ|^p - B` with `B` integrable, then `G_j → G₀` in `Lᵖ`. -/
theorem RR5_tendsto_grad {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {c : ℝ} (hc : 0 < c)
    {B : (Fin n → ℝ) → ℝ} (hB : Integrable B μ)
    (G : ℕ → Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ)
    (G₀ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (a x))
    (hmono : ∀ᵐ x ∂μ, ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η))
    (hlow : ∀ᵐ x ∂μ, ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ p ≤
      dot (a x (WithLp.ofLp v) - a x (WithLp.ofLp (G₀ x)))
        (WithLp.ofLp v - WithLp.ofLp (G₀ x)) + B x)
    (hint : ∀ j, Integrable (fun x => dot (a x (WithLp.ofLp (G j x)) - a x (WithLp.ofLp (G₀ x)))
      (WithLp.ofLp (G j x) - WithLp.ofLp (G₀ x))) μ)
    (hd : Tendsto (fun j => ∫ x, dot (a x (WithLp.ofLp (G j x)) - a x (WithLp.ofLp (G₀ x)))
      (WithLp.ofLp (G j x) - WithLp.ofLp (G₀ x)) ∂μ) atTop (𝓝 0)) :
    Tendsto G atTop (𝓝 G₀) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp1
  set δ : ℕ → (Fin n → ℝ) → ℝ := fun j x =>
    dot (a x (WithLp.ofLp (G j x)) - a x (WithLp.ofLp (G₀ x)))
      (WithLp.ofLp (G j x) - WithLp.ofLp (G₀ x)) with hδ
  have hδ0 : ∀ j, 0 ≤ᵐ[μ] δ j := fun j => by
    filter_upwards [hmono] with x hx
    by_cases h : WithLp.ofLp (G j x) = WithLp.ofLp (G₀ x)
    · simp [hδ, h, dot]
    · exact (hx _ _ h).le
  -- the defects as `L¹` classes
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  have hδm : ∀ j, MemLp (δ j) (ENNReal.ofReal 1) μ := fun j => by
    rw [ENNReal.ofReal_one]
    exact memLp_one_iff_integrable.2 (hint j)
  set Z : ℕ → Lp ℝ (ENNReal.ofReal 1) μ := fun j => (hδm j).toLp (δ j) with hZ
  have hZae : ∀ᵐ x ∂μ, ∀ j, Z j x = δ j x := ae_all_iff.2 fun j => (hδm j).coeFn_toLp
  have hZt : Tendsto Z atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have e : ∀ j, eLpNorm (⇑(Z j) - ⇑(0 : Lp ℝ (ENNReal.ofReal 1) μ)) (ENNReal.ofReal 1) μ =
        ENNReal.ofReal (∫ x, δ j x ∂μ) := fun j => by
      have h1 : (⇑(Z j) - ⇑(0 : Lp ℝ (ENNReal.ofReal 1) μ)) =ᵐ[μ] δ j := by
        filter_upwards [(hδm j).coeFn_toLp, Lp.coeFn_zero ℝ (ENNReal.ofReal 1) μ] with x h1 h2
        rw [Pi.sub_apply, h1, h2, Pi.zero_apply, sub_zero]
      rw [eLpNorm_congr_ae h1, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm (hint j).1,
        ofReal_integral_eq_lintegral_ofReal (hint j) (hδ0 j)]
      refine lintegral_congr_ae ?_
      filter_upwards [hδ0 j] with x hx
      exact Real.eNorm_eq_ofReal hx
    have h := ENNReal.tendsto_ofReal hd
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun j => (e j).symm
  -- subsequence criterion
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨τ, H, -, hH, -⟩ :=
    exists_dominated_subsubsequence (fun k => Z (ns k)) 0 (hZt.comp hns) id strictMono_id
  refine ⟨τ, ?_⟩
  have hHi : Integrable H μ := by
    have h := (Lp.memLp H).integrable_norm_rpow (by simp) ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, ENNReal.toReal_one, Real.rpow_one] at h
    exact (integrable_norm_iff (Lp.aestronglyMeasurable H)).1 h
  -- pointwise convergence of the gradients
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun k => G (ns (τ k)) x) atTop (𝓝 (G₀ x)) := by
    filter_upwards [hH, hZae, hcont, hmono, hlow, Lp.coeFn_zero ℝ (ENNReal.ofReal 1) μ]
      with x hHx hZx hcx hmx hlx h0x
    obtain ⟨-, -, -, hlim⟩ := hHx
    refine RR5_tendsto_of_defect (a x) hcx hmx hp1 hc (G₀ x) hlx _ ?_
    have h1 : Tendsto (fun k => Z (ns (τ k)) x) atTop (𝓝 0) := by
      rw [h0x] at hlim
      exact hlim
    simpa only [hZx] using h1
  -- dominated convergence for `‖G_k - G₀‖^p`
  have hF : Tendsto (fun k => ∫ x, ‖G (ns (τ k)) x - G₀ x‖ ^ p ∂μ) atTop (𝓝 0) := by
    have hbi : Integrable (fun x => 2 ^ p * ((H x + B x) / c + ‖G₀ x‖ ^ p)) μ :=
      (((hHi.add hB).div_const c).add (integrable_norm_rpow G₀)).const_mul _
    have h := tendsto_integral_of_dominated_convergence
      (F := fun k x => ‖G (ns (τ k)) x - G₀ x‖ ^ p) (f := fun _ => (0 : ℝ))
      (fun x => 2 ^ p * ((H x + B x) / c + ‖G₀ x‖ ^ p))
      (fun k => (((Lp.aestronglyMeasurable _).sub
        (Lp.aestronglyMeasurable _)).norm.aemeasurable.pow_const p).aestronglyMeasurable)
      hbi ?_ ?_
    · simpa using h
    · intro k
      filter_upwards [hH, hZae, hlow] with x hHx hZx hlx
      obtain ⟨-, -, hb, -⟩ := hHx
      have h1 : ‖Z (ns (τ k)) x‖ ≤ H x := hb k
      have h2 := hlx (G (ns (τ k)) x)
      rw [hZx, Real.norm_eq_abs] at h1
      have h3 := le_abs_self (δ (ns (τ k)) x)
      have h4 : ‖G (ns (τ k)) x‖ ^ p ≤ (H x + B x) / c := by
        rw [le_div_iff₀ hc]
        have : δ (ns (τ k)) x = dot (a x (WithLp.ofLp (G (ns (τ k)) x)) -
            a x (WithLp.ofLp (G₀ x))) (WithLp.ofLp (G (ns (τ k)) x) - WithLp.ofLp (G₀ x)) := rfl
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖G (ns (τ k)) x - G₀ x‖ ^ p
          ≤ 2 ^ p * (‖G (ns (τ k)) x‖ ^ p + ‖G₀ x‖ ^ p) := RR5_rpow_norm_sub_le hp0.le _ _
        _ ≤ 2 ^ p * ((H x + B x) / c + ‖G₀ x‖ ^ p) := by gcongr
    · filter_upwards [hpt] with x hx
      have h := (tendsto_sub_nhds_zero_iff.2 hx).norm.rpow_const (Or.inr hp0.le)
      rwa [norm_zero, Real.zero_rpow hp0.ne'] at h
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have e : ∀ k, eLpNorm (⇑(G (ns (τ k))) - ⇑G₀) (ENNReal.ofReal p) μ =
      ENNReal.ofReal ((∫ x, ‖G (ns (τ k)) x - G₀ x‖ ^ p ∂μ) ^ p⁻¹) := fun k => by
    rw [((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    simp only [Pi.sub_apply]
  have h2 := ENNReal.tendsto_ofReal (hF.rpow_const (Or.inr (inv_nonneg.2 hp0.le)))
  rw [Real.zero_rpow (inv_ne_zero hp0.ne'), ENNReal.ofReal_zero] at h2
  exact h2.congr fun k => (e k).symm

/-- The gradient of a difference in `W^{1,p}_0(Ω)`. -/
theorem RR5_grad_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w w' : zeroTraceSubspace Ω p) :
    ((w - w' : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
      (w : SobolevSpace Ω p).grad - (w' : SobolevSpace Ω p).grad := rfl

/-- Under a zero-trace Poincaré inequality with constant `C`, the norm of `W^{1,p}_0(Ω)` is at
most `(C + 1)` times the `Lᵖ` norm of the gradient. -/
theorem RR5_norm_le_grad {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {C : NNReal} (hC : ∀ w : zeroTraceSubspace Ω p,
      eLpNorm (⇑(w : SobolevSpace Ω p).value) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        (C : ENNReal) * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : zeroTraceSubspace Ω p) :
    ‖w‖ ≤ ((C : ℝ) + 1) * ‖(w : SobolevSpace Ω p).grad‖ := by
  have h1 : ‖w‖ ≤ ‖(w : SobolevSpace Ω p).value‖ + ‖(w : SobolevSpace Ω p).grad‖ :=
    withLp_ofReal_norm_le_add ((w : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))
  have h2 : ‖(w : SobolevSpace Ω p).value‖ ≤ (C : ℝ) * ‖(w : SobolevSpace Ω p).grad‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    calc _ ≤ ((C : ENNReal) * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
            (hC w)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  linarith

/-- Testing the difference of two equations with the difference of their solutions: the
monotonicity defect is integrable and its integral is `(ℓ' - ℓ)(U' - U)`. -/
theorem RR5_defect {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ℓ ℓ' : StrongDual ℝ (zeroTraceSubspace Ω p)) (U U' : zeroTraceSubspace Ω p)
    (hU : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ z)
    (hU' : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ' z) :
    Integrable (fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((U : SobolevSpace Ω p).grad x)) = (ℓ' - ℓ) (U' - U) := by
  obtain ⟨i1, e1⟩ := hU' (U' - U)
  obtain ⟨i2, e2⟩ := hU (U' - U)
  have hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x =
        (U' : SobolevSpace Ω p).grad x - (U : SobolevSpace Ω p).grad x := by
    rw [RR5_grad_sub]
    exact Lp.coeFn_sub _ _
  have heq : (fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp (((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x)) -
        dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp (((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hg] with x hx
    rw [hx, WithLp.ofLp_sub, RR5_dot_sub_left]
  refine ⟨(i1.sub i2).congr heq.symm, ?_⟩
  have h3 := integral_sub i1 i2
  rw [e1, e2] at h3
  rw [integral_congr_ae heq, h3, sub_apply]

/-- The defects tend to zero: if `d j = (ℓ j - ℓ)(U j - U)` with `ℓ j → ℓ` in the dual norm,
`‖U j - U‖ ≤ K (X j + X₀)` and `c X_j^p - I ≤ d j`, `p > 1`, then the `X j` are eventually
bounded and `d j → 0`. -/
theorem RR5_tendsto_defect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓs : ℕ → StrongDual ℝ E} {ℓ : StrongDual ℝ E} (hℓ : Tendsto ℓs atTop (𝓝 ℓ))
    (Us : ℕ → E) (U : E) {p c K I X₀ : ℝ} (hp : 1 < p) (hc : 0 < c) (hK : 0 ≤ K) (hI : 0 ≤ I)
    (hX₀ : 0 ≤ X₀) (X d : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j)
    (hd : ∀ j, d j = (ℓs j - ℓ) (Us j - U))
    (hnorm : ∀ j, ‖Us j - U‖ ≤ K * (X j + X₀))
    (hlow : ∀ j, c * X j ^ p - I ≤ d j) :
    Tendsto d atTop (𝓝 0) := by
  have hℓ0 : Tendsto (fun j => ‖ℓs j - ℓ‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hℓ
  have hup : ∀ j, |d j| ≤ ‖ℓs j - ℓ‖ * (K * (X j + X₀)) := fun j => by
    rw [hd j, ← Real.norm_eq_abs]
    exact ((ℓs j - ℓ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hnorm j) (norm_nonneg _))
  have hXb : ∀ᶠ j in atTop, X j ≤ max 1 (((I + K * X₀ + K) / c) ^ (p - 1)⁻¹) := by
    filter_upwards [hℓ0.eventually (eventually_le_nhds one_pos)] with j hj
    have h1 := hlow j
    have h2 := (le_abs_self _).trans (hup j)
    have h3 : ‖ℓs j - ℓ‖ * (K * (X j + X₀)) ≤ K * (X j + X₀) := by
      have : 0 ≤ K * (X j + X₀) := mul_nonneg hK (add_nonneg (hX j) hX₀)
      nlinarith
    exact RR5_le_of_rpow_le hp hc (by positivity) (hX j) (by linarith)
  have hlim := hℓ0.mul_const (K * (max 1 (((I + K * X₀ + K) / c) ^ (p - 1)⁻¹) + X₀))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hXb] with j hj
  rw [Real.norm_eq_abs]
  refine (hup j).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (by linarith) hK

end PLaplace.Testing

end RR5Helpers

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

/-- Leray–Lions stability (DMM, Proposition 3.4). In dimension
`n ≥ 1`, on a bounded open `Ω`, `1 < p`, for a DMM field, if `-div a(x, DU) = ℓ` and `-div a(x, DU
j) = ℓ j` in
`(W^{1,p}_0(Ω))′` with `ℓ j → ℓ` in the dual norm, then `U j → U` in `W^{1,p}_0(Ω)`. -/
theorem tendsto_of_dual_tendsto {n : ℕ} (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ha : IsCaratheodory Ω a)
    (haDMM : ∃ (c₀ c₁ : ℝ) (a₀ a₁ : (Fin n → ℝ) → ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p)) (U : zeroTraceSubspace Ω p)
    (hU : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ z)
    (ℓs : ℕ → StrongDual ℝ (zeroTraceSubspace Ω p)) (Us : ℕ → zeroTraceSubspace Ω p)
    (hUs : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓs j z)
    (hℓ : Tendsto ℓs atTop (𝓝 ℓ)) :
    Tendsto Us atTop (𝓝 U) := by
  obtain ⟨c₀, c₁, a₀, a₁, hc₀, hc₁, ha₀, ha₁, hae⟩ := haDMM
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p Ω hΩ
  -- the norm of `W^{1,p}_0(Ω)` is controlled by the gradient via the Poincaré inequality
  have hnorm := RR5_norm_le_grad hC
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := exists_fluxDefect_lower_bound hp hc₀ hc₁
  -- the integrable lower-bound function
  have hBi : Integrable (fun x => 2 * a₀ x + K₁ * ‖(U : SobolevSpace Ω p).grad x‖ ^ p +
      K₂ * ‖a₁ x‖ ^ (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hq : 0 < p / (p - 1) := div_pos hp0 (by linarith)
    have h3 := ha₁.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq.le] at h3
    exact ((ha₀.const_mul 2).add ((integrable_norm_rpow _).const_mul K₁)).add
      (h3.const_mul K₂)
  have hlow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ v : EuclideanSpace ℝ (Fin n),
      c₀ / 2 * ‖v‖ ^ p ≤
        dot (a x (WithLp.ofLp v) - a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp v - WithLp.ofLp ((U : SobolevSpace Ω p).grad x)) +
        (2 * a₀ x + K₁ * ‖(U : SobolevSpace Ω p).grad x‖ ^ p +
          K₂ * ‖a₁ x‖ ^ (p / (p - 1))) := by
    filter_upwards [hae] with x hx v
    obtain ⟨h0, h1, -, -, hs⟩ := hx
    have := hK (a x) (a₀ x) (a₁ x) h0 h1 hs (WithLp.ofLp v)
      (WithLp.ofLp ((U : SobolevSpace Ω p).grad x))
    rw [← RR5_norm_eq_len, ← RR5_norm_eq_len] at this
    rwa [Real.norm_of_nonneg h1]
  -- testing the difference of the equations with `U j - U`
  have hδ : ∀ j, Integrable (fun x =>
      dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((U : SobolevSpace Ω p).grad x)) = (ℓs j - ℓ) (Us j - U) :=
    fun j => RR5_defect a ℓ (ℓs j) U (Us j) hU (hUs j)
  -- the lower bound of the defect integrals
  have hlowint : ∀ j, c₀ / 2 * ‖(Us j : SobolevSpace Ω p).grad‖ ^ p -
      ∫ x in (Ω : Set (Fin n → ℝ)), (2 * a₀ x + K₁ * ‖(U : SobolevSpace Ω p).grad x‖ ^ p +
        K₂ * ‖a₁ x‖ ^ (p / (p - 1))) ≤
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((U : SobolevSpace Ω p).grad x)) := by
    intro j
    have hGj := integrable_norm_rpow (Us j : SobolevSpace Ω p).grad
    rw [← integral_Lp_norm_rpow, ← integral_const_mul, ← integral_sub (hGj.const_mul _) hBi]
    refine integral_mono_ae ((hGj.const_mul _).sub hBi) (hδ j).1 ?_
    filter_upwards [hlow] with x hx
    have := hx ((Us j : SobolevSpace Ω p).grad x)
    linarith
  have hIB : 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (2 * a₀ x +
      K₁ * ‖(U : SobolevSpace Ω p).grad x‖ ^ p + K₂ * ‖a₁ x‖ ^ (p / (p - 1))) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with x hx
    have h0 := hx.1
    have : 0 ≤ K₁ * ‖(U : SobolevSpace Ω p).grad x‖ ^ p := by positivity
    have : 0 ≤ K₂ * ‖a₁ x‖ ^ (p / (p - 1)) := by positivity
    simp only [Pi.zero_apply]
    linarith
  -- the defect integrals tend to zero; the normed structure of `W^{1,p}_0(Ω)` is bound
  -- locally to keep instance search short
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  have hd := RR5_tendsto_defect hℓ Us U hp (by positivity : (0 : ℝ) < c₀ / 2)
    (by positivity : (0 : ℝ) ≤ (C : ℝ) + 1) hIB (norm_nonneg (U : SobolevSpace Ω p).grad)
    (fun j => ‖(Us j : SobolevSpace Ω p).grad‖) (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((Us j : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
    (fun j => norm_nonneg _) (fun j => (hδ j).2)
    (fun j => by
      refine (hnorm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [RR5_grad_sub]
      exact norm_sub_le _ _) hlowint
  -- strong convergence of the gradients
  have hgrad : Tendsto (fun j => (Us j : SobolevSpace Ω p).grad) atTop
      (𝓝 (U : SobolevSpace Ω p).grad) :=
    RR5_tendsto_grad a (c := c₀ / 2) (by positivity) hBi _ _ ha.2
      (hae.mono fun x hx => hx.2.2.2.1) hlow (fun j => (hδ j).1) hd
  -- conclusion through the Poincaré bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 hgrad).const_mul ((C : ℝ) + 1)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h
  have := hnorm (Us j - U)
  rwa [RR5_grad_sub] at this

end PLaplace.Testing

end
