/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A weak metric with mass control (`lem:separation#weak-metric`)

On the finite signed measures on `Ω‾` (`Ω` bounded) this file builds one function
`d(α, β) = |α(Ω‾) - β(Ω‾)| + ∑ₖ 2⁻ᵏ (1 + ‖gₖ‖)⁻¹ |∫ gₖ dα - ∫ gₖ dβ|`, where `(gₖ)` is a dense
sequence in the separable space `C(Ω‾, ℝ)`, and proves `PLaplace.Paper.lemSeparation.weak_metric`:
`d` is a metric dominating the difference of the total masses, and on every variation ball
`{|s|(Ω‾) ≤ M}` convergence in `d` along any filter is weak convergence against `C(Ω‾, ℝ)`.

The work is done on a general compact metric space `X` with its Borel σ-algebra
(`PLaplace.Paper.A18_weak_metric`):

* `|∫ φ ds| ≤ ‖φ‖ |s|(X)` (`PLaplace.Paper.A18_abs_integral_le`), so `φ ↦ ∫ φ ds` is
  `|s|(X)`-Lipschitz on `C(X, ℝ)` (`PLaplace.Paper.A18_lipschitz_integral`);
* separation: equal integrals against the dense sequence give equal integrals against all of
  `C(X, ℝ) = C₀(X, ℝ)`, and the uniqueness clause of `PLaplace.Radon.c0Action_bijective` gives
  equality of the measures;
* on a variation ball, convergence against every `gₖ` spreads to every `φ` because the integrals
  are uniformly Lipschitz in `φ` (an equicontinuous family); conversely each summand of `d` tends
  to `0` and the sum is dominated by `∑ₖ 2⁻ᵏ · 2M` (Tannery's theorem).
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

section A18

open ContinuousLinearMap

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The variation of a finite signed measure is a finite measure. -/
lemma A18_isFiniteMeasure_variation (s : SignedMeasure X) : IsFiniteMeasure s.variation := by
  rw [← s.totalVariation_eq_variation]
  infer_instance

/-- A continuous function on a compact space is integrable against a finite signed measure. -/
lemma A18_integrable (s : SignedMeasure X) (φ : C(X, ℝ)) :
    MeasureTheory.Integrable (fun x => φ x) s.variation := by
  have := A18_isFiniteMeasure_variation s
  exact (BoundedContinuousFunction.mkOfCompact φ).integrable s.variation

omit [BorelSpace X] in
/-- `|∫ φ ds| ≤ ‖φ‖ |s|(X)`. -/
lemma A18_abs_integral_le (s : SignedMeasure X) (φ : C(X, ℝ)) :
    |∫ᵛ x, φ x ∂<•s| ≤ ‖φ‖ * (s.totalVariation Set.univ).toReal := by
  have := A18_isFiniteMeasure_variation s
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := s)
    (B := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (f := fun x => φ x) (C := ‖φ‖)
    (ae_of_all _ fun x => φ.norm_coe_le_norm x)
  have hB : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [opNorm_flip]
    exact opNorm_lsmul_le
  rw [← Real.norm_eq_abs, s.totalVariation_eq_variation]
  calc ‖∫ᵛ x, φ x ∂<•s‖ ≤ ‖φ‖ * ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
        s.variation.real Set.univ := h
    _ ≤ ‖φ‖ * 1 * s.variation.real Set.univ := by gcongr
    _ = ‖φ‖ * (s.variation Set.univ).toReal := by rw [mul_one]; rfl

/-- `|∫ φ ds - ∫ ψ ds| ≤ ‖φ - ψ‖ |s|(X)`. -/
lemma A18_abs_integral_sub_le (s : SignedMeasure X) (φ ψ : C(X, ℝ)) :
    |∫ᵛ x, φ x ∂<•s - ∫ᵛ x, ψ x ∂<•s| ≤ ‖φ - ψ‖ * (s.totalVariation Set.univ).toReal := by
  rw [← VectorMeasure.integral_fun_sub (A18_integrable s φ) (A18_integrable s ψ)]
  exact A18_abs_integral_le s (φ - ψ)

/-- `φ ↦ ∫ φ ds` is Lipschitz on `C(X, ℝ)` with constant `|s|(X)`. -/
lemma A18_lipschitz_integral (s : SignedMeasure X) :
    LipschitzWith (s.totalVariation Set.univ).toNNReal (fun φ : C(X, ℝ) => ∫ᵛ x, φ x ∂<•s) := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ => ?_
  rw [Real.dist_eq, dist_eq_norm, ENNReal.coe_toNNReal_eq_toReal, mul_comm]
  exact A18_abs_integral_sub_le s φ ψ

omit [CompactSpace X] [BorelSpace X] in
/-- The integral of the constant `1` is the total mass. -/
lemma A18_integral_one (s : SignedMeasure X) :
    ∫ᵛ x, (1 : C(X, ℝ)) x ∂<•s = s Set.univ := by
  have := A18_isFiniteMeasure_variation s
  have : ∫ᵛ _ : X, (1 : ℝ) ∂<•s = s Set.univ := by
    rw [VectorMeasure.integral_const]
    simp
  exact this

/-- Two finite signed measures with the same integrals against `C(X, ℝ)` are equal. -/
lemma A18_ext {α β : SignedMeasure X}
    (h : ∀ φ : C(X, ℝ), ∫ᵛ x, φ x ∂<•α = ∫ᵛ x, φ x ∂<•β) : α = β := by
  obtain ⟨L, hL⟩ := (Radon.c0Action_bijective (X := X)).1 α
  obtain ⟨s, -, hs⟩ := (Radon.c0Action_bijective (X := X)).2 L
  have hα : α = s := hs α fun f => (hL f).symm
  have hβ : β = s := hs β fun f => by
    rw [hL f]
    exact (h f.toContinuousMap).symm
  rw [hα, hβ]

variable (g : ℕ → C(X, ℝ))

/-- The `k`-th summand `2⁻ᵏ (1 + ‖gₖ‖)⁻¹ |∫ gₖ dα - ∫ gₖ dβ|` of the weak metric. -/
noncomputable def a18Term (α β : SignedMeasure X) (k : ℕ) : ℝ :=
  (1 / 2) ^ k / (1 + ‖g k‖) * |∫ᵛ x, g k x ∂<•α - ∫ᵛ x, g k x ∂<•β|

/-- The weak metric: the mass difference plus the weighted series of tested differences. -/
noncomputable def a18Dist (α β : SignedMeasure X) : ℝ :=
  |α Set.univ - β Set.univ| + ∑' k, a18Term g α β k

omit [MeasurableSpace X] [BorelSpace X] in
/-- The weights `2⁻ᵏ (1 + ‖gₖ‖)⁻¹` are positive. -/
lemma A18_weight_pos (k : ℕ) : 0 < (1 / 2 : ℝ) ^ k / (1 + ‖g k‖) := by
  positivity

omit [BorelSpace X] in
/-- The summands of the weak metric are nonnegative. -/
lemma A18_term_nonneg (α β : SignedMeasure X) (k : ℕ) : 0 ≤ a18Term g α β k :=
  mul_nonneg (A18_weight_pos g k).le (abs_nonneg _)

omit [BorelSpace X] in
/-- The `k`-th summand is at most `2⁻ᵏ (|α|(X) + |β|(X))`. -/
lemma A18_term_le (α β : SignedMeasure X) (k : ℕ) :
    a18Term g α β k ≤ (1 / 2) ^ k *
      ((α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal) := by
  have h1 := A18_abs_integral_le α (g k)
  have h2 := A18_abs_integral_le β (g k)
  have hsub : |∫ᵛ x, g k x ∂<•α - ∫ᵛ x, g k x ∂<•β| ≤
      ‖g k‖ * ((α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal) := by
    calc _ ≤ |∫ᵛ x, g k x ∂<•α| + |∫ᵛ x, g k x ∂<•β| := abs_sub _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2
  have hA : 0 ≤ (α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal := by
    positivity
  have hg : ‖g k‖ / (1 + ‖g k‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  unfold a18Term
  calc (1 / 2 : ℝ) ^ k / (1 + ‖g k‖) * |∫ᵛ x, g k x ∂<•α - ∫ᵛ x, g k x ∂<•β|
      ≤ (1 / 2) ^ k / (1 + ‖g k‖) * (‖g k‖ *
        ((α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal)) := by
        gcongr
    _ = (1 / 2) ^ k * (‖g k‖ / (1 + ‖g k‖)) *
        ((α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal) := by
        ring
    _ ≤ (1 / 2) ^ k * 1 *
        ((α.totalVariation Set.univ).toReal + (β.totalVariation Set.univ).toReal) := by
        gcongr
    _ = _ := by rw [mul_one]

omit [BorelSpace X] in
/-- The series defining the weak metric converges. -/
lemma A18_summable_term (α β : SignedMeasure X) : Summable (a18Term g α β) :=
  Summable.of_nonneg_of_le (A18_term_nonneg g α β) (A18_term_le g α β)
    (summable_geometric_two.mul_right _)

omit [BorelSpace X] in
/-- Each summand is at most the weak metric. -/
lemma A18_term_le_dist (α β : SignedMeasure X) (k : ℕ) : a18Term g α β k ≤ a18Dist g α β := by
  unfold a18Dist
  have := (A18_summable_term g α β).le_tsum k fun j _ => A18_term_nonneg g α β j
  have := abs_nonneg (α Set.univ - β Set.univ)
  linarith

variable {g}

/-- On a variation ball, convergence in the weak metric gives convergence against every `φ`. -/
lemma A18_tendsto_of_tendsto_dist (hg : DenseRange g) (M : NNReal)
    (a : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)})
    (l : Filter {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)})
    (h : Tendsto (fun b => a18Dist g b.val a.val) l (𝓝 0)) (φ : C(X, ℝ)) :
    Tendsto (fun b => ∫ᵛ x, φ x ∂<•b.val) l (𝓝 (∫ᵛ x, φ x ∂<•a.val)) := by
  have hlip : ∀ b : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)},
      LipschitzWith M (fun φ : C(X, ℝ) => ∫ᵛ x, φ x ∂<•b.val) := by
    intro b
    refine (A18_lipschitz_integral b.val).weaken ?_
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top b.property
  have hequi : Equicontinuous fun (b : {s : SignedMeasure X // s.totalVariation Set.univ ≤
      (M : ENNReal)}) (φ : C(X, ℝ)) => ∫ᵛ x, φ x ∂<•b.val :=
    (LipschitzWith.uniformEquicontinuous _ M hlip).equicontinuous
  have hclosed :=
    hequi.isClosed_setOfPred_tendsto (l := l) (A18_lipschitz_integral a.val).continuous
  have hsub : Set.range g ⊆
      {φ : C(X, ℝ) | Tendsto (fun b : {s : SignedMeasure X // s.totalVariation Set.univ ≤
        (M : ENNReal)} => ∫ᵛ x, φ x ∂<•b.val) l (𝓝 (∫ᵛ x, φ x ∂<•a.val))} := by
    rintro _ ⟨k, rfl⟩
    change Tendsto (fun b : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)} =>
      ∫ᵛ x, g k x ∂<•b.val) l (𝓝 (∫ᵛ x, g k x ∂<•a.val))
    rw [tendsto_iff_dist_tendsto_zero]
    have hw := A18_weight_pos g k
    have hlim : Tendsto (fun b : {s : SignedMeasure X // s.totalVariation Set.univ ≤
        (M : ENNReal)} => a18Dist g b.val a.val / ((1 / 2) ^ k / (1 + ‖g k‖))) l (𝓝 0) := by
      have := h.div_const ((1 / 2 : ℝ) ^ k / (1 + ‖g k‖))
      rwa [zero_div] at this
    refine squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) hlim
    rw [Real.dist_eq, le_div_iff₀ hw, mul_comm]
    exact A18_term_le_dist g b.val a.val k
  exact hclosed.closure_subset_iff.2 hsub (hg φ)

omit [BorelSpace X] in
/-- On a variation ball, convergence against every `φ` gives convergence in the weak metric. -/
lemma A18_tendsto_dist_of_tendsto (M : NNReal)
    (a : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)})
    (l : Filter {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)})
    (h : ∀ φ : C(X, ℝ), Tendsto (fun b => ∫ᵛ x, φ x ∂<•b.val) l (𝓝 (∫ᵛ x, φ x ∂<•a.val))) :
    Tendsto (fun b => a18Dist g b.val a.val) l (𝓝 0) := by
  have hmass : Tendsto (fun b : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)}
      => |b.val Set.univ - a.val Set.univ|) l (𝓝 0) := by
    have h1 := h 1
    simp only [A18_integral_one] at h1
    have := (h1.sub_const (a.val Set.univ)).abs
    simpa using this
  have hsum : Tendsto (fun b : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)}
      => ∑' k, a18Term g b.val a.val k) l (𝓝 0) := by
    have hb : ∀ b : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)},
        (b.val.totalVariation Set.univ).toReal ≤ M :=
      fun b => ENNReal.toReal_le_coe_of_le_coe b.property
    have := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun b k => a18Term g b.val a.val k) (g := fun _ => (0 : ℝ))
      (bound := fun k => (1 / 2 : ℝ) ^ k * (M + M))
      (summable_geometric_two.mul_right _) (fun k => ?_) (Eventually.of_forall fun b k => ?_)
    · simpa using this
    · have hk := ((h (g k)).sub_const (∫ᵛ x, g k x ∂<•a.val)).abs.const_mul
        ((1 / 2 : ℝ) ^ k / (1 + ‖g k‖))
      simpa [a18Term] using hk
    · rw [Real.norm_of_nonneg (A18_term_nonneg g _ _ k)]
      refine (A18_term_le g b.val a.val k).trans ?_
      gcongr
      · exact hb b
      · exact hb a
  have := hmass.add hsum
  rw [add_zero] at this
  exact this

/-- The weak metric with mass control on a compact metric space. -/
theorem A18_weak_metric :
    ∃ d : SignedMeasure X → SignedMeasure X → ℝ,
      (∀ α, d α α = 0) ∧ (∀ α β, d α β = d β α) ∧
      (∀ α β γ, d α γ ≤ d α β + d β γ) ∧ (∀ α β, d α β = 0 → α = β) ∧
      (∀ M : NNReal,
        ∀ (a : {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)})
          (l : Filter {s : SignedMeasure X // s.totalVariation Set.univ ≤ (M : ENNReal)}),
          (Tendsto (fun b => d b.val a.val) l (𝓝 0) ↔
            ∀ φ : C(X, ℝ),
              Tendsto (fun b => ∫ᵛ x, φ x ∂<•b.val) l
                (𝓝 (∫ᵛ x, φ x ∂<•a.val)))) ∧
      ∀ α β, |α Set.univ - β Set.univ| ≤ d α β := by
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  refine ⟨a18Dist g, fun α => ?_, fun α β => ?_, fun α β γ => ?_, fun α β hαβ => ?_,
    fun M a l => ⟨A18_tendsto_of_tendsto_dist hg M a l, A18_tendsto_dist_of_tendsto M a l⟩,
    fun α β => ?_⟩
  · simp [a18Dist, a18Term]
  · unfold a18Dist
    rw [abs_sub_comm]
    congr 1
    refine tsum_congr fun k => ?_
    unfold a18Term
    rw [abs_sub_comm]
  · unfold a18Dist
    have hterm : ∀ k, a18Term g α γ k ≤ a18Term g α β k + a18Term g β γ k := by
      intro k
      unfold a18Term
      rw [← mul_add]
      gcongr
      exact abs_sub_le _ _ _
    have htsum : ∑' k, a18Term g α γ k ≤ ∑' k, a18Term g α β k + ∑' k, a18Term g β γ k := by
      rw [← (A18_summable_term g α β).tsum_add (A18_summable_term g β γ)]
      exact (A18_summable_term g α γ).tsum_le_tsum hterm
        ((A18_summable_term g α β).add (A18_summable_term g β γ))
    have := abs_sub_le (α Set.univ) (β Set.univ) (γ Set.univ)
    linarith
  · have hk : ∀ k, ∫ᵛ x, g k x ∂<•α = ∫ᵛ x, g k x ∂<•β := by
      intro k
      have h1 := A18_term_le_dist g α β k
      rw [hαβ] at h1
      have h2 := A18_term_nonneg g α β k
      have h3 : a18Term g α β k = 0 := le_antisymm h1 h2
      unfold a18Term at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (A18_weight_pos g k).ne'
      · exact sub_eq_zero.1 (abs_eq_zero.1 h4)
    refine A18_ext fun φ => ?_
    have := hg.equalizer (A18_lipschitz_integral α).continuous
      (A18_lipschitz_integral β).continuous (funext hk)
    exact congrFun this φ
  · unfold a18Dist
    have : 0 ≤ ∑' k, a18Term g α β k := tsum_nonneg (A18_term_nonneg g α β)
    linarith

end A18

/-- `lem:separation#weak-metric`: a metric on the finite signed measures on
`Ω‾` that induces the weak topology on every variation ball (convergence along every filter on the
ball) and dominates the difference of the total masses. -/
theorem lemSeparation.weak_metric {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    ∃ d : SignedMeasure ↥(Problem.neumann.carrier Ω) →
        SignedMeasure ↥(Problem.neumann.carrier Ω) → ℝ,
      (∀ α, d α α = 0) ∧ (∀ α β, d α β = d β α) ∧
      (∀ α β γ, d α γ ≤ d α β + d β γ) ∧ (∀ α β, d α β = 0 → α = β) ∧
      (∀ M : NNReal,
        ∀ (a : {s : SignedMeasure ↥(Problem.neumann.carrier Ω) //
              s.totalVariation Set.univ ≤ (M : ENNReal)})
          (l : Filter {s : SignedMeasure ↥(Problem.neumann.carrier Ω) //
              s.totalVariation Set.univ ≤ (M : ENNReal)}),
          (Tendsto (fun b => d b.val a.val) l (𝓝 0) ↔
            ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
              Tendsto (fun b => ∫ᵛ x, φ x ∂<•b.val) l
                (𝓝 (∫ᵛ x, φ x ∂<•a.val)))) ∧
      ∀ α β, |α Set.univ - β Set.univ| ≤ d α β := by
  have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure)
  exact A18_weak_metric

end PLaplace.Paper

end
