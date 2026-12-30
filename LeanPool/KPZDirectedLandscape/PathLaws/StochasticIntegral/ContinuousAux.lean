/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.L2
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteHorizon
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuous aux -/

@[expose] public section

/-!
# Continuous-version preliminaries

Endpoint conditional expectations and the countable dense-set argument used
for continuous Brownian integrals in [BI-3.4a] and [BI-4.5].
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Continuous modifications on a separable time space agree on one event
at every time. This is the common-version argument in [BI-3.4a]. -/
theorem ae_forall_eq_of_continuous
    {Ω S E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace S] [TopologicalSpace.SeparableSpace S]
    [TopologicalSpace E] [T2Space E]
    {I J : S → Ω → E}
    (hI : ∀ᵐ ω ∂P, Continuous (fun u => I u ω))
    (hJ : ∀ᵐ ω ∂P, Continuous (fun u => J u ω))
    (hIJ : ∀ u, I u =ᵐ[P] J u) :
    ∀ᵐ ω ∂P, ∀ u, I u ω = J u ω := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense S
  -- Intersect only the countably many deterministic-time agreement events.
  have hcount : ∀ᵐ ω ∂P, ∀ u ∈ D, I u ω = J u ω :=
    (ae_ball_iff hD).2 (fun u _ => hIJ u)
  filter_upwards [hI, hJ, hcount] with ω hIc hJc heq
  -- The closed equalizer contains the dense set, hence the whole time space.
  exact fun u => closure_minimal (fun _ hu => heq _ hu) (isClosed_eq hIc hJc) (hDense u)

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
variable {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}

/-- Elementary sums have continuous paths whenever the driving Brownian
vector does. This supplies the approximating paths in [BI-3.4a]. -/
theorem PredictableElementary.continuous_brownianSum
    (H : PredictableElementary ℱ T P) (hB : IsBrownianVectorOn ℱ a T B P)
    (i : ι) :
    ∀ᵐ ω ∂P, Continuous (fun u => H.brownianSum B i u ω) := by
  filter_upwards [hB.continuous] with ω hω
  -- Each increment is clipped by a continuous minimum map.
  unfold PredictableElementary.brownianSum
  apply continuous_finsetSum
  intro k _
  exact continuous_const.mul
    (((EuclideanSpace.proj i).continuous.comp
      (hω.comp (continuous_const.min continuous_id))).sub
      ((EuclideanSpace.proj i).continuous.comp
        (hω.comp (continuous_const.min continuous_id))))

/-- The completed Brownian integral at the initial endpoint is zero;
this is the initial-value fact used in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralL2_zero
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) :
    brownianIntegralL2 hB i ⟨0, T.val_nonneg⟩ f = 0 := by
  have : IsProbabilityMeasure P := hB.probability
  -- Vanishing of every elementary sum extends by density and continuity.
  refine denseRange_elementaryDomainInclusion.induction_on
    (p := fun g => brownianIntegralL2 hB i ⟨0, T.val_nonneg⟩ g = 0) f
    (isClosed_eq (brownianIntegralL2 hB i ⟨0, T.val_nonneg⟩).continuous continuous_const) ?_
  intro g
  apply Lp.ext
  have he := brownianIntegralL2_elementary_provider hB i ⟨0, T.val_nonneg⟩
    (elementaryRepresentation g) (elementaryDomainInclusion g)
    (elementaryRepresentation_ae g)
  have hz : (elementaryRepresentation g).brownianSum B i ⟨0, T.val_nonneg⟩ = 0 := by
    funext ω
    have hmin (v : Set.Iic T) : min v ⟨0, T.val_nonneg⟩ = ⟨0, T.val_nonneg⟩ :=
      min_eq_right (show 0 ≤ v.val from zero_le)
    simp only [PredictableElementary.brownianSum, hmin, sub_self, mul_zero,
      Finset.sum_const_zero, Pi.zero_apply]
  exact he.trans (Filter.EventuallyEq.of_eq hz) |>.trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm

/-- Conditional expectation of the completed integral at a later endpoint
is the earlier integral. This extends the elementary martingale identity
by continuity of conditional expectation in L², as used in [BI-3.4a]. -/
theorem condExp_brownianIntegralL2
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (s t : Set.Iic T) (hst : s ≤ t)
    (f : elementaryIntegralDomain ℱ T P) :
    P[(brownianIntegralL2 hB i t f : Ω → ℝ) | ℱ s.val] =ᵐ[P]
      (brownianIntegralL2 hB i s f : Ω → ℝ) := by
  have : IsProbabilityMeasure P := hB.probability
  let C : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (ℱ s.val) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (ℱ.le s.val))
  have hC (v : Lp ℝ 2 P) :
      (C v : Ω → ℝ) =ᵐ[P] P[(v : Ω → ℝ) | ℱ s.val] := by
    have hc := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (ℱ.le s.val)
    simpa only [Lp.toLp_coeFn, C, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] using hc
  -- Both sides are continuous operators, so it suffices to check elementary classes.
  have hclosed : C (brownianIntegralL2 hB i t f) = brownianIntegralL2 hB i s f := by
    refine denseRange_elementaryDomainInclusion.induction_on
      (p := fun g => C (brownianIntegralL2 hB i t g) = brownianIntegralL2 hB i s g) f
      (isClosed_eq (C.continuous.comp (brownianIntegralL2 hB i t).continuous)
        (brownianIntegralL2 hB i s).continuous) ?_
    intro g
    let H := elementaryRepresentation g
    have ht := brownianIntegralL2_elementary_provider hB i t H
      (elementaryDomainInclusion g) (elementaryRepresentation_ae g)
    have hs := brownianIntegralL2_elementary_provider hB i s H
      (elementaryDomainInclusion g) (elementaryRepresentation_ae g)
    apply Lp.ext
    exact (hC _).trans ((condExp_congr_ae ht).trans
      ((H.condExp_brownianSum_provider hB i s t hst).2.trans hs.symm))
  exact (hC _).symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2 P =>
    (v : Ω → ℝ)) hclosed))

section Maximal

variable {Ω K : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A finite nonempty maximum of L² functions is still L². This is the
finite-grid integrability step in [BI-3.4a]. -/
theorem memLp_finset_sup' (s : Finset K) (hs : s.Nonempty)
    (X : K → Ω → ℝ) (hX : ∀ k ∈ s, MemLp (X k) 2 P) :
    MemLp (fun ω => s.sup' hs (fun k => X k ω)) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.insert_empty, Finset.sup'_singleton] using
        hX k (Finset.mem_singleton_self k)
    · have hi := ih hne (fun j hj => hX j (Finset.mem_insert_of_mem hj))
      have heq : (fun ω => (insert k s).sup' hs (fun j => X j ω)) =
          X k ⊔ (fun ω => s.sup' hne (fun j => X j ω)) := by
        funext ω
        exact Finset.sup'_insert hne (f := fun j => X j ω)
      rw [heq]
      exact (hX k (Finset.mem_insert_self k s)).sup hi

variable [LinearOrder K] {ℱ : Filtration K mΩ} [IsFiniteMeasure P]

private theorem integral_past_mul_le
    {X : K → Ω → ℝ} (hX : ∀ k, MemLp (X k) 2 P)
    (hsub : ∀ s t, s ≤ t → X s ≤ᵐ[P] P[X t | ℱ s])
    {s t : K} (hst : s ≤ t) {W : Ω → ℝ}
    (hmW : Measurable[ℱ s] W) (hW : MemLp W 2 P) (hW0 : ∀ ω, 0 ≤ W ω) :
    (∫ ω, W ω * X s ω ∂P) ≤ ∫ ω, W ω * X t ω ∂P := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hmW.stronglyMeasurable
    (hW.integrable_mul (hX t)) ((hX t).integrable one_le_two)
  calc
    _ ≤ ∫ ω, W ω * P[X t | ℱ s] ω ∂P := by
      apply integral_mono_ae (hW.integrable_mul (hX s))
        (hW.integrable_mul ((hX t).condExp one_le_two))
      filter_upwards [hsub s t hst] with ω hω
      exact mul_le_mul_of_nonneg_left hω (hW0 ω)
    _ = ∫ ω, W ω * X t ω ∂P :=
      (integral_congr_ae hpull).symm.trans (integral_condExp (ℱ.le s))

private theorem grid_max_sq_le_two_mul
    {X : K → Ω → ℝ} (hmX : ∀ k, Measurable[ℱ k] (X k))
    (hX : ∀ k, MemLp (X k) 2 P) (hX0 : ∀ k ω, 0 ≤ X k ω)
    (hsub : ∀ s t, s ≤ t → X s ≤ᵐ[P] P[X t | ℱ s])
    (grid : Finset K) (hne : grid.Nonempty) (u : K)
    (hbound : ∀ k ∈ grid, k ≤ u) :
    (∫ ω, (grid.sup' hne (fun k => X k ω)) ^ 2 ∂P) ≤
      2 * ∫ ω, grid.sup' hne (fun k => X k ω) * X u ω ∂P := by
  classical
  induction grid using Finset.induction_on_max generalizing u with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | insert k s hmax ih =>
    have hku := hbound k (Finset.mem_insert_self k s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.insert_empty, Finset.sup'_singleton]
      have hc := integral_past_mul_le hX hsub hku (hmX k) (hX k) (hX0 k)
      have hnonneg : 0 ≤ ∫ ω, X k ω * X u ω ∂P :=
        integral_nonneg (fun ω => mul_nonneg (hX0 k ω) (hX0 u ω))
      simpa only [sq] using hc.trans (by linarith only [hnonneg])
    let M : Ω → ℝ := fun ω => s.sup' hs (fun j => X j ω)
    let N : Ω → ℝ := fun ω => max (X k ω) (M ω)
    have hM : MemLp M 2 P := memLp_finset_sup' s hs X (fun j _ => hX j)
    have hN : MemLp N 2 P := (hX k).sup hM
    have hN0 (ω) : 0 ≤ N ω := (hX0 k ω).trans (le_max_left _ _)
    have hmM : Measurable[ℱ k] M := by
      let : MeasurableSpace Ω := ℱ k
      have hh : Measurable (s.sup' hs X) :=
        Finset.measurable_sup' hs (fun j hj =>
          (hmX j).mono (ℱ.mono (hmax j hj).le) le_rfl)
      convert hh using 1
      funext ω
      exact (Finset.sup'_apply hs X ω).symm
    have hmN : Measurable[ℱ k] N := (hmX k).max hmM
    -- The increase of the squared running maximum is bounded by twice its
    -- increase times the current value; the previous grid ends before k.
    have hstep (ω) : N ω ^ 2 ≤ M ω ^ 2 + 2 * ((N ω - M ω) * X k ω) := by
      dsimp only [N]
      rcases le_total (X k ω) (M ω) with h | h
      · rw [max_eq_right h]; ring_nf; exact le_refl _
      · rw [max_eq_left h]
        nlinarith only [sq_nonneg (X k ω - M ω)]
    have hold := ih hs k (fun j hj => (hmax j hj).le)
    change (∫ ω, M ω ^ 2 ∂P) ≤ 2 * ∫ ω, M ω * X k ω ∂P at hold
    have hnew : (∫ ω, N ω ^ 2 ∂P) ≤ 2 * ∫ ω, N ω * X k ω ∂P := by
      have hdiff : Integrable (fun ω => (N ω - M ω) * X k ω) P :=
        (hN.sub hM).integrable_mul (hX k)
      have hi := integral_mono hN.integrable_sq
        (hM.integrable_sq.add (hdiff.const_mul 2)) hstep
      simp only [Pi.add_apply] at hi
      rw [integral_add hM.integrable_sq (hdiff.const_mul 2), integral_const_mul] at hi
      have hd : (∫ ω, (N ω - M ω) * X k ω ∂P) =
          (∫ ω, N ω * X k ω ∂P) - ∫ ω, M ω * X k ω ∂P := by
        simp_rw [sub_mul]
        exact integral_sub (hN.integrable_mul (hX k)) (hM.integrable_mul (hX k))
      rw [hd] at hi
      linarith only [hi, hold]
    have hterminal := integral_past_mul_le hX hsub hku hmN hN hN0
    simpa only [Finset.sup'_insert hs] using
      hnew.trans (mul_le_mul_of_nonneg_left hterminal (by norm_num : (0 : ℝ) ≤ 2))

/-- The finite-grid L² maximal inequality for a nonnegative L²
submartingale, with Doob constant four. This supplies the uniform
approximation estimate in [BI-3.4a]. -/
theorem grid_maximal_sq_le_four
    {X : K → Ω → ℝ} (hmX : ∀ k, Measurable[ℱ k] (X k))
    (hX : ∀ k, MemLp (X k) 2 P) (hX0 : ∀ k ω, 0 ≤ X k ω)
    (hsub : ∀ s t, s ≤ t → X s ≤ᵐ[P] P[X t | ℱ s])
    (grid : Finset K) (hne : grid.Nonempty) (u : K)
    (hbound : ∀ k ∈ grid, k ≤ u) :
    (∫ ω, (grid.sup' hne (fun k => X k ω)) ^ 2 ∂P) ≤
      4 * ∫ ω, (X u ω) ^ 2 ∂P := by
  let M : Ω → ℝ := fun ω => grid.sup' hne (fun k => X k ω)
  have hM := memLp_finset_sup' grid hne X (fun k _ => hX k)
  let v : Lp ℝ 2 P := hM.toLp M
  let w : Lp ℝ 2 P := (hX u).toLp (X u)
  have hv : (∫ ω, M ω ^ 2 ∂P) = ‖v‖ ^ 2 := by
    rw [← (integral_sq_eq_norm_sq v).2]
    exact integral_congr_ae (hM.coeFn_toLp.mono (fun _ h => congrArg (fun x : ℝ => x ^ 2) h.symm))
  have hw : (∫ ω, (X u ω) ^ 2 ∂P) = ‖w‖ ^ 2 := by
    rw [← (integral_sq_eq_norm_sq w).2]
    exact integral_congr_ae ((hX u).coeFn_toLp.mono (fun _ h => congrArg (fun x : ℝ => x ^ 2)
      h.symm))
  have hinner : (∫ ω, M ω * X u ω ∂P) = inner ℝ v w := by
    rw [(real_L2_inner_eq_integral_mul v w).2]
    apply integral_congr_ae
    filter_upwards [hM.coeFn_toLp, (hX u).coeFn_toLp] with ω hv hw
    rw [hv, hw]
  -- Discrete integration by parts followed by Cauchy–Schwarz gives factor four.
  have htwo := grid_max_sq_le_two_mul hmX hX hX0 hsub grid hne u hbound
  change (∫ ω, M ω ^ 2 ∂P) ≤ 2 * ∫ ω, M ω * X u ω ∂P at htwo
  rw [hv, hinner] at htwo
  have hCS := real_inner_le_norm v w
  have hnorm : ‖v‖ ≤ 2 * ‖w‖ := by
    nlinarith only [htwo, hCS, norm_nonneg v, norm_nonneg w]
  rw [hv, hw]
  nlinarith only [hnorm, norm_nonneg v, norm_nonneg w,
    sq_nonneg (‖v‖ - 2 * ‖w‖)]

end Maximal

/-- Squaring commutes with a finite nonempty maximum of absolute values.
This connects the two forms of the maximal estimate in [BI-3.4a]. -/
theorem finset_sup_sq_eq_sq_sup_norm {K : Type*} (s : Finset K) (hs : s.Nonempty)
    (x : K → ℝ) :
    s.sup' hs (fun k => x k ^ 2) = (s.sup' hs (fun k => ‖x k‖)) ^ 2 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have hb := Finset.le_sup' (fun k => ‖x k‖) hk
    simpa only [← sq, Real.norm_eq_abs, sq_abs] using
      (mul_self_le_mul_self (norm_nonneg (x k)) hb)
  · obtain ⟨k, hk, heq⟩ := s.exists_mem_eq_sup' hs (fun k => ‖x k‖)
    rw [heq]
    simpa only [Real.norm_eq_abs, sq_abs] using Finset.le_sup' (fun k => x k ^ 2) hk


end PathLaws
end
