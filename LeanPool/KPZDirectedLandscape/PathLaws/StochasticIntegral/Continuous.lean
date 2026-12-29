/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P13ContinuousIntegral.IsContinuousBrownianIntegral
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P13ContinuousIntegral.FiniteHorizonFiltration

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.StoppingGrid
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Continuous -/

@[expose] public section

/-!
# Continuous Brownian integral versions

Continuous versions, their martingale property, and simultaneous endpoint
identities for the Brownian integrals in [BI-3.4a] and [BI-4.5].
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A continuous Brownian integral version is square integrable at every
deterministic endpoint and starts at zero. This supplies the integrability
and initial-value facts in [BI-3.4a] and [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.memLp_and_zero_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) :
    (∀ u : Set.Iic T, MemLp (I u) 2 P) ∧
      ∀ᵐ ω ∂P, I ⟨0, T.val_nonneg⟩ ω = 0 := by
  -- Transfer square integrability from the deterministic-endpoint L² classes.
  have hmem : ∀ u : Set.Iic T, MemLp (I u) 2 P :=
    fun u => (Lp.memLp _).ae_eq (hI.2.2 u).symm
  refine ⟨hmem, ?_⟩
  -- At zero the completed operator vanishes, by the elementary identity and density.
  have hz := hI.2.2 ⟨0, T.val_nonneg⟩
  rw [brownianIntegralL2_zero hB i f] at hz
  exact hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))

/-- A continuous Brownian integral version is a square-integrable martingale
in the specified filtration restricted to the finite horizon. The integrand
may observe every Brownian coordinate. This supplies the true martingale
step for square-integrable stochastic terms in [BI-3.4a] and [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.martingale_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) :
    Martingale I (finiteHorizonFiltration ℱ T) P ∧
      ∀ u : Set.Iic T, MemLp (I u) 2 P := by
  -- The conditional-mean identity passes from elementary sums through L² completion.
  have hc (s t : Set.Iic T) (hst : s ≤ t) :
      P[I t | ℱ s.val] =ᵐ[P] I s :=
    (condExp_congr_ae (hI.2.2 t)).trans
      ((condExp_brownianIntegralL2 hB i s t hst f).trans (hI.2.2 s).symm)
  refine ⟨⟨fun u => (hI.1 u).stronglyMeasurable, fun hst => hc _ _ hst⟩, ?_⟩
  exact hI.memLp_and_zero_provider.1

/-- Continuous Brownian integral versions of the same L² input are
indistinguishable: one event gives equality at every endpoint, including
bounded random endpoints. This is the common-version guarantee in
[BI-3.4a] and [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.indistinguishable_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB i f J) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, I u ω = J u ω := by
  -- Equality at each fixed time holds through the same L² integral class.
  have hfixed (u : Set.Iic T) : I u =ᵐ[P] J u :=
    (hI.2.2 u).trans (hJ.2.2 u).symm
  -- Continuity extends agreement on a countable dense set to every endpoint.
  exact ae_forall_eq_of_continuous hI.2.1 hJ.2.1 hfixed

/-- On an elementary input, the continuous version agrees with the literal
clipped Brownian sums simultaneously at all endpoints. This identifies the
elementary approximations and their continuous limits in [BI-3.4a] and
[BI-4.5]. -/
theorem IsContinuousBrownianIntegral.elementary_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (H : PredictableElementary ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, I u ω = H.brownianSum B i u ω := by
  -- The extension characterization identifies each deterministic elementary sum.
  have hfixed (u : Set.Iic T) : I u =ᵐ[P] H.brownianSum B i u :=
    (hI.2.2 u).trans (brownianIntegralL2_elementary_provider hB i u H f hf)
  -- Both versions are continuous, so the agreement event is common to all times.
  exact ae_forall_eq_of_continuous hI.2.1 (H.continuous_brownianSum hB i) hfixed

/-- Real linear combinations of continuous Brownian integral versions are
versions of the corresponding linear combinations of integrands. This is
the continuous linearity used for the Itô sums in [BI-3.4a] and the Brownian
coordinate differences in [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.linear_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB i g J) (c d : ℝ) :
    IsContinuousBrownianIntegral hB i (c • f + d • g)
      (fun u ω => c * I u ω + d * J u ω) := by
  -- Adaptedness and almost sure continuity are preserved by the real linear combination.
  refine ⟨fun u => (measurable_const.mul (hI.1 u)).add
    (measurable_const.mul (hJ.1 u)), ?_, ?_⟩
  · filter_upwards [hI.2.1, hJ.2.1] with ω hIc hJc
    exact (continuous_const.mul hIc).add (continuous_const.mul hJc)
  intro u
  -- The continuous linear operator has the same pointwise combination almost everywhere.
  rw [brownianIntegralL2_linear_provider hB i u c d f g]
  filter_upwards [hI.2.2 u, hJ.2.2 u,
    Lp.coeFn_add (c • brownianIntegralL2 hB i u f) (d • brownianIntegralL2 hB i u g),
    Lp.coeFn_smul c (brownianIntegralL2 hB i u f),
    Lp.coeFn_smul d (brownianIntegralL2 hB i u g)] with ω hIf hJg hadd hc hd
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hc hd
  rw [hadd, hc, hd, hIf, hJg]

/-- The finite-grid L² maximal inequality for Brownian integrals, with
Doob constant four. All grid points lie before the chosen terminal time.
Both squared-integral expressions are integrable, including when the
coordinate has zero variance. This controls the elementary approximations
that produce a continuous version in [BI-3.4a] and [BI-4.5]. -/
theorem brownianIntegralL2_grid_maximal_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) (u : Set.Iic T)
    (grid : Finset (Set.Iic T)) (hgrid : grid.Nonempty)
    (hbound : ∀ v ∈ grid, v ≤ u) :
    Integrable (fun ω =>
      grid.sup' hgrid (fun v => (brownianIntegralL2 hB i v f ω) ^ 2)) P ∧
      Integrable (fun ω => (brownianIntegralL2 hB i u f ω) ^ 2) P ∧
      (∫ ω, grid.sup' hgrid
        (fun v => (brownianIntegralL2 hB i v f ω) ^ 2) ∂P) ≤
        4 * ∫ ω, (brownianIntegralL2 hB i u f ω) ^ 2 ∂P := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Conditional expectations give adapted representatives without completing the filtration.
  let V : Set.Iic T → Ω → ℝ := fun v =>
    P[(brownianIntegralL2 hB i v f : Ω → ℝ) | ℱ v.val]
  have hV (v : Set.Iic T) : V v =ᵐ[P] (brownianIntegralL2 hB i v f : Ω → ℝ) :=
    condExp_brownianIntegralL2 hB i v v le_rfl f
  have hmem (v : Set.Iic T) : MemLp (V v) 2 P :=
    (Lp.memLp _).ae_eq (hV v).symm
  have hmart (s t : Set.Iic T) (hst : s ≤ t) :
      P[V t | ℱ s.val] =ᵐ[P] V s :=
    (condExp_congr_ae (hV t)).trans
      ((condExp_brownianIntegralL2 hB i s t hst f).trans (hV s).symm)
  let X : Set.Iic T → Ω → ℝ := fun v ω => ‖V v ω‖
  have hmX (v : Set.Iic T) : Measurable[ℱ v.val] (X v) :=
    stronglyMeasurable_condExp.norm.measurable
  have hX (v : Set.Iic T) : MemLp (X v) 2 P := (hmem v).norm
  have hsub (s t : Set.Iic T) (hst : s ≤ t) :
      X s ≤ᵐ[P] P[X t | ℱ s.val] := by
    filter_upwards [norm_condExp_le (m := ℱ s.val) (μ := P) (V t), hmart s t hst]
      with ω hnorm hcond
    exact (show ‖V s ω‖ ≤ P[X t | ℱ s.val] ω from hcond ▸ hnorm)
  have hmax := grid_maximal_sq_le_four (ℱ := finiteHorizonFiltration ℱ T)
    hmX hX (fun v ω => norm_nonneg (V v ω)) hsub grid hgrid u hbound
  -- The square of the maximum of absolute values equals the maximum of the squares.
  have hsquare (ω : Ω) := finset_sup_sq_eq_sq_sup_norm grid hgrid (fun v => V v ω)
  have hgridEq : (fun ω => grid.sup' hgrid (fun v =>
      (brownianIntegralL2 hB i v f ω) ^ 2)) =ᵐ[P]
      (fun ω => (grid.sup' hgrid (fun v => X v ω)) ^ 2) := by
    have hfinite : ∀ᵐ ω ∂P, ∀ v ∈ grid,
        V v ω = brownianIntegralL2 hB i v f ω :=
      (ae_ball_iff grid.countable_toSet).2 (fun v _ => hV v)
    filter_upwards [hfinite] with ω heq
    rw [← hsquare]
    exact Finset.sup'_congr hgrid rfl (fun v hv => congrArg (fun x : ℝ => x ^ 2) (heq v hv).symm)
  have huEq : (fun ω => (V u ω) ^ 2) =ᵐ[P]
      (fun ω => (brownianIntegralL2 hB i u f ω) ^ 2) :=
    (hV u).mono (fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
  refine ⟨((memLp_finset_sup' grid hgrid X (fun v _ => hX v)).integrable_sq).congr
    hgridEq.symm, (Lp.memLp _).integrable_sq, ?_⟩
  rw [integral_congr_ae hgridEq]
  simpa only [X, Real.norm_eq_abs, sq_abs, integral_congr_ae huEq] using hmax

/-- A measurable process with almost surely continuous paths has a
measurable continuous-map-valued version. This packages the elementary
approximations used in [BI-3.4a]. -/
theorem exists_measurable_continuousMap_version
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {X : S → Ω → ℝ} (hm : ∀ u, Measurable (X u))
    (hc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω)) :
    ∃ Z : Ω → C(S, ℝ), Measurable Z ∧ ∀ᵐ ω ∂P, ∀ u, Z ω u = X u ω := by
  classical
  obtain ⟨N, hN, hmN, hPN⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hcont (ω : Ω) (hω : ω ∉ N) : Continuous (fun u => X u ω) := by
    by_contra h
    exact hω (hN h)
  let Z : Ω → C(S, ℝ) := fun ω =>
    if hω : ω ∈ N then 0 else ⟨fun u => X u ω, hcont ω hω⟩
  refine ⟨Z, ?_, ?_⟩
  · apply ContinuousMap.measurable_iff_eval.2
    intro u
    have heq : (fun ω => Z ω u) = N.piecewise (fun _ => 0) (X u) := by
      funext ω
      by_cases hω : ω ∈ N
      · simp only [Z, dite_eq_left hω, zero_apply, Set.piecewise, ite_eq_left hω]
      · simp only [Z, dite_eq_right hω, ContinuousMap.coe_mk, Set.piecewise, ite_eq_right hω]
    rw [heq]
    exact Measurable.piecewise hmN measurable_const (hm u)
  filter_upwards [compl_mem_ae_iff.2 hPN] with ω hω
  intro u
  simp only [Z, dite_eq_right hω, ContinuousMap.coe_mk]

/-- Uniform finite-grid L² bounds control the L² norm of a measurable
continuous path. The countable dense grids give the uniform approximation
bound used to construct the continuous integral in [BI-3.4a]. -/
theorem memLp_continuousMap_of_grid_bound
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
    [Nonempty S] {Z : Ω → C(S, ℝ)} (hmZ : Measurable Z)
    (hmem : ∀ u, MemLp (fun ω => Z ω u) 2 P) {R : ℝ} (hR : 0 ≤ R)
    (hgrid : ∀ (grid : Finset S) (hne : grid.Nonempty),
      (∫ ω, grid.sup' hne (fun u => (Z ω u) ^ 2) ∂P) ≤ R ^ 2) :
    ∃ hZ : MemLp Z 2 P, ‖hZ.toLp Z‖ ≤ R := by
  classical
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq S
  let M : ℕ → Ω → ℝ := fun n ω =>
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => ‖Z ω (D k)‖)
  have hM (n) : MemLp (M n) 2 P :=
    memLp_finset_sup' _ _ _ (fun k _ => (hmem (D k)).norm)
  have hbound (n) : eLpNorm (M n) 2 P ≤ ENNReal.ofReal R := by
    have hi : (∫ ω, M n ω ^ 2 ∂P) ≤ R ^ 2 := by
      have hh := hgrid ((Finset.range (n + 1)).image D)
        (Finset.nonempty_range_add_one.image D)
      simpa only [Finset.sup'_image, Function.comp_def,
        finset_sup_sq_eq_sq_sup_norm] using hh
    have heq : (∫ ω, M n ω ^ 2 ∂P) = ‖(hM n).toLp (M n)‖ ^ 2 := by
      rw [← (integral_sq_eq_norm_sq ((hM n).toLp (M n))).2]
      apply integral_congr_ae
      filter_upwards [(hM n).coeFn_toLp] with ω hω
      rw [hω]
    have hn : ‖(hM n).toLp (M n)‖ ≤ R := by
      rw [heq] at hi
      nlinarith only [hi, hR, norm_nonneg ((hM n).toLp (M n))]
    rw [← Lp.eNorm_toLp (hM n), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn
  have hlim (ω : Ω) : Tendsto (fun n => M n ω) atTop (𝓝 ‖Z ω‖) := by
    have hupper (n : ℕ) : M n ω ≤ ‖Z ω‖ :=
      Finset.sup'_le _ _ (fun k _ => (Z ω).norm_coe_le_norm (D k))
    have hb : BddAbove (Set.range (fun n => M n ω)) := by
      refine ⟨‖Z ω‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hupper n
    have hmono : Monotone (fun n => M n ω) := by
      intro n m hnm
      apply Finset.sup'_le
      intro k hk
      exact Finset.le_sup' (fun k => ‖Z ω (D k)‖)
        (Finset.range_mono (Nat.add_le_add_right hnm 1) hk)
    have heq : (⨆ n, M n ω) = ‖Z ω‖ := by
      apply le_antisymm
      · exact ciSup_le hupper
      have hDle (k : ℕ) : ‖Z ω (D k)‖ ≤ ⨆ n, M n ω :=
        (Finset.le_sup' _ (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (le_ciSup hb k)
      have hnonneg : 0 ≤ ⨆ n, M n ω := (norm_nonneg _).trans (hDle 0)
      apply (ContinuousMap.norm_le _ hnonneg).2
      intro u
      have hsub : Set.range D ⊆ {v | ‖Z ω v‖ ≤ ⨆ n, M n ω} := by
        rintro _ ⟨k, rfl⟩
        exact hDle k
      exact closure_minimal hsub
        (isClosed_le (map_continuous (Z ω)).norm continuous_const) (hD u)
    rw [← heq]
    exact tendsto_atTop_ciSup hmono hb
  have hmnorm : AEStronglyMeasurable (fun ω => ‖Z ω‖) P :=
    hmZ.norm.aestronglyMeasurable
  have hfatou := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
    (fun n => (hM n).aestronglyMeasurable) hmnorm (Eventually.of_forall hlim)
  have hZ : MemLp Z 2 P := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    rw [← eLpNorm_norm _ hmZ.aestronglyMeasurable]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hZ, ?_⟩
  rw [Lp.norm_toLp]
  have hnorm : eLpNorm Z 2 P ≤ ENNReal.ofReal R := by
    rwa [eLpNorm_norm _ hmZ.aestronglyMeasurable] at hfatou
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq (ENNReal.toReal_ofReal hR)


/-- Continuous integral paths satisfy the L² maximal bound with factor two; [BI-3.4a]. -/
theorem brownianIntegralPath_memLp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) (Z : Ω → C(Set.Iic T, ℝ))
    (hmZ : Measurable Z)
    (hZ : ∀ u, (fun ω => Z ω u) =ᵐ[P] (brownianIntegralL2 hB i u f : Ω → ℝ)) :
    ∃ hmem : MemLp Z 2 P, ‖hmem.toLp Z‖ ≤ 2 * Real.sqrt (a i i) * ‖f‖ := by
  have : IsProbabilityMeasure P := hB.probability
  have hR : 0 ≤ 2 * Real.sqrt (a i i) * ‖f‖ := by positivity
  refine memLp_continuousMap_of_grid_bound hmZ
    (fun u => (Lp.memLp _).ae_eq (hZ u).symm) hR ?_
  intro grid hne
  let top : Set.Iic T := ⟨T, le_rfl⟩
  have hmax := (brownianIntegralL2_grid_maximal_provider hB i f top grid hne
    (fun v _ => v.property)).2.2
  have heq : (fun ω => grid.sup' hne (fun u => (Z ω u) ^ 2)) =ᵐ[P]
      (fun ω => grid.sup' hne (fun u => (brownianIntegralL2 hB i u f ω) ^ 2)) := by
    filter_upwards [(ae_ball_iff grid.countable_toSet).2 (fun u _ => hZ u)] with ω hω
    exact Finset.sup'_congr hne rfl (fun u hu => congrArg (fun x : ℝ => x ^ 2) (hω u hu))
  rw [integral_congr_ae heq]
  have hnorm := norm_brownianIntegralL2_le_provider hB i top f
  have hsq := (integral_sq_eq_norm_sq (brownianIntegralL2 hB i top f)).2
  rw [hsq] at hmax
  have hnonneg := mul_nonneg (Real.sqrt_nonneg (a i i)) (norm_nonneg f)
  have hnorm0 := norm_nonneg (brownianIntegralL2 hB i top f)
  have hsquare := sq_nonneg (‖brownianIntegralL2 hB i top f‖ - Real.sqrt (a i i) * ‖f‖)
  exact hmax.trans (by nlinarith only [hnorm, hnonneg, hnorm0, hsquare])

/-- Elementary L² approximation has a subsequence converging uniformly to
any specified continuous integral, on one event for all endpoints; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.exists_uniform_elementary_approximation
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (H : ℕ → PredictableElementary ℱ T P)
    (v : ℕ → Lp ℝ 2 (timeProbabilityMeasure T P))
    (hv : ∀ n, ∀ᵐ z ∂timeProbabilityMeasure T P, v n z = (H n).process z.1 z.2)
    (hlim : Tendsto v atTop (𝓝 f.val)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ u : Set.Iic T,
        ‖(H (ns n)).brownianSum B i u ω - I u ω‖ < ε := by
  have : IsProbabilityMeasure P := hB.probability
  let F : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨v n, H n, hv n⟩
  have hF : Tendsto F atTop (𝓝 f) := tendsto_subtype_rng.mpr hlim
  -- Apply the continuous-path maximal estimate to the approximation error.
  have hex (n) : ∃ W : Ω → C(Set.Iic T, ℝ), Measurable W ∧
      ∀ᵐ ω ∂P, ∀ u, W ω u = (H n).brownianSum B i u ω - I u ω := by
    apply exists_measurable_continuousMap_version
    · intro u
      exact (((H n).measurable_brownianSum_provider hB i u).sub (hI.1 u)).mono (ℱ.le u.val) le_rfl
    filter_upwards [(H n).continuous_brownianSum hB i, hI.2.1] with ω hc hMc
    exact hc.sub hMc
  choose W hmW hW using hex
  have hWL (n) (u : Set.Iic T) : (fun ω => W n ω u) =ᵐ[P]
      (brownianIntegralL2 hB i u (F n - f) : Ω → ℝ) := by
    rw [map_sub]
    filter_upwards [hW n, brownianIntegralL2_elementary_provider hB i u (H n) (F n) (hv n),
      hI.2.2 u, Lp.coeFn_sub (brownianIntegralL2 hB i u (F n)) (brownianIntegralL2 hB i u f)]
      with ω hw he hMf hsub
    rw [hw u, hsub, Pi.sub_apply, he, hMf]
  choose hLp hLpBound using (fun n => brownianIntegralPath_memLp hB i (F n - f) (W n) (hmW n) (hWL
    n))
  let U : ℕ → Lp C(Set.Iic T, ℝ) 2 P := fun n => (hLp n).toLp (W n)
  have hUnorm : Tendsto (fun n => ‖U n‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg (U n)) hLpBound
    simpa only [sub_self, norm_zero, mul_zero] using
      tendsto_const_nhds.mul ((hF.sub_const f).norm)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_zero_iff_norm_tendsto_zero.2 hUnorm)).exists_seq_tendsto_ae
  have hrep : ∀ᵐ ω ∂P, ∀ n u, U n ω u = (H n).brownianSum B i u ω - I u ω := by
    filter_upwards [ae_all_iff.2 (fun n => (hLp n).coeFn_toLp), ae_all_iff.2 hW]
      with ω hUω hWω
    exact fun n u => congrArg (fun z : C(Set.Iic T, ℝ) => z u) (hUω n) |>.trans (hWω n u)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hrep,
    Lp.coeFn_zero (E := C(Set.Iic T, ℝ)) (p := 2) (μ := P)] with ω hc hr hz
  rw [hz] at hc
  intro ε hε
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hc).eventually_lt_const hε] with n hn
  intro u
  calc
    _ = ‖U (ns n) ω u‖ := congrArg norm (hr (ns n) u).symm
    _ ≤ ‖U (ns n) ω‖ := ContinuousMap.norm_coe_le_norm _ u
    _ < ε := hn

/-- Every input in the closed elementary L² domain has a continuous adapted
Brownian integral version. The finite-grid maximal inequality upgrades
elementary L² approximation to an almost surely uniformly convergent
subsequence. This is the continuous construction in [BI-3.4a], also used
for the density and stopped-integral calculations in [BI-4.5]. -/
theorem exists_continuousBrownianIntegral_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (f : elementaryIntegralDomain ℱ T P) :
    ∃ I : Set.Iic T → Ω → ℝ, IsContinuousBrownianIntegral hB i f I := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Approximate the input by actual elementary processes in time-probability L².
  obtain ⟨H, g, hg, hglim⟩ := (mem_elementaryIntegralDomain_iff_provider f.val).mp f.property
  let F : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨g n, H n, hg n⟩
  have hF : Tendsto F atTop (𝓝 f) := tendsto_subtype_rng.mpr hglim
  have hversions (n : ℕ) : ∃ Z : Ω → C(Set.Iic T, ℝ), Measurable Z ∧
      ∀ᵐ ω ∂P, ∀ u, Z ω u = (H n).brownianSum B i u ω :=
    exists_measurable_continuousMap_version
      (fun u => ((H n).measurable_brownianSum_provider hB i u).mono (ℱ.le u.val) le_rfl)
      ((H n).continuous_brownianSum hB i)
  choose Z hmZ hZ using hversions
  have hZF (n : ℕ) (u : Set.Iic T) :
      (fun ω => Z n ω u) =ᵐ[P] (brownianIntegralL2 hB i u (F n) : Ω → ℝ) := by
    have hZn : (fun ω => Z n ω u) =ᵐ[P] (H n).brownianSum B i u :=
      (hZ n).mono (fun ω hω => hω u)
    exact hZn.trans
      (brownianIntegralL2_elementary_provider hB i u (H n) (F n) (hg n)).symm
  have hmemZ (n : ℕ) : MemLp (Z n) 2 P :=
    (brownianIntegralPath_memLp hB i (F n) (Z n) (hmZ n) (hZF n)).choose
  let U : ℕ → Lp C(Set.Iic T, ℝ) 2 P := fun n => (hmemZ n).toLp (Z n)
  -- The finite-grid maximal estimate passes to the uniform norm on continuous paths.
  have hdist (n m : ℕ) : dist (U n) (U m) ≤
      (2 * Real.sqrt (a i i)) * dist (F n) (F m) := by
    have hdiff (u : Set.Iic T) : (fun ω => (Z n - Z m) ω u) =ᵐ[P]
        (brownianIntegralL2 hB i u (F n - F m) : Ω → ℝ) := by
      rw [map_sub]
      filter_upwards [hZF n u, hZF m u,
        Lp.coeFn_sub (brownianIntegralL2 hB i u (F n)) (brownianIntegralL2 hB i u (F m))]
        with ω hn hm hsub
      simp only [Pi.sub_apply, sub_apply] at *
      rw [hsub, hn, hm]
    obtain ⟨hmem, hnorm⟩ := brownianIntegralPath_memLp hB i (F n - F m)
      (Z n - Z m) ((hmZ n).sub (hmZ m)) hdiff
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(hmemZ n).toLp (Z n) - (hmemZ m).toLp (Z m)‖ ≤ _
    rw [← MemLp.toLp_sub]
    exact hnorm
  have hUcauchy : CauchySeq U := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    let C : ℝ := 2 * Real.sqrt (a i i)
    have hC : 0 ≤ C := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hF.cauchySeq (ε / (C + 1))
      (div_pos hε (by positivity))
    refine ⟨N, fun n hn m hm => ?_⟩
    have hsmall := hN n hn m hm
    have hmul := mul_lt_mul_of_pos_right hsmall (by positivity : 0 < C + 1)
    have hcancel : ε / (C + 1) * (C + 1) = ε := div_mul_cancel₀ ε (by positivity)
    rw [hcancel] at hmul
    exact (hdist n m).trans_lt (by nlinarith only [hmul, dist_nonneg (x := F n) (y := F m)])
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hUcauchy
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  -- One event identifies every elementary path with its L² continuous-path representative.
  have hpaths : ∀ᵐ ω ∂P, ∀ n, ∀ u,
      U n ω u = (H n).brownianSum B i u ω := by
    filter_upwards [ae_all_iff.2 (fun n => (hmemZ n).coeFn_toLp),
      ae_all_iff.2 hZ] with ω hUω hZω
    intro n u
    rw [hUω n]
    exact hZω n u
  let I : Set.Iic T → Ω → ℝ := fun u ω =>
    limsup (fun n => (H (ns n)).brownianSum B i u ω) atTop
  have hcommon : ∀ᵐ ω ∂P, ∀ u, I u ω = L ω u := by
    filter_upwards [hae, hpaths] with ω hconv hpath
    intro u
    have hv := (continuous_eval_const u).tendsto (L ω) |>.comp hconv
    have hpoint : Tendsto (fun n => (H (ns n)).brownianSum B i u ω)
        atTop (𝓝 (L ω u)) := by
      simpa only [Function.comp_def, hpath] using hv
    exact hpoint.limsup_eq
  refine ⟨I, ?_, ?_, ?_⟩
  · intro u
    exact Measurable.limsup (fun n =>
      (H (ns n)).measurable_brownianSum_provider hB i u)
  · filter_upwards [hcommon] with ω hω
    have heq : (fun u => I u ω) = (L ω : Set.Iic T → ℝ) := funext hω
    rw [heq]
    exact map_continuous (L ω)
  intro u
  -- Endpoint L² convergence identifies the uniform limit with the approved integral.
  have hpoint : ∀ᵐ ω ∂P,
      Tendsto (fun n => (H (ns n)).brownianSum B i u ω) atTop (𝓝 (I u ω)) := by
    filter_upwards [hae, hpaths, hcommon] with ω hconv hpath hcommonω
    have hv := (continuous_eval_const u).tendsto (L ω) |>.comp hconv
    simpa only [Function.comp_def, hpath, hcommonω] using hv
  have hi := tendstoInMeasure_of_tendsto_ae
    (fun n => ((H (ns n)).measurable_brownianSum_provider hB i u).mono (ℱ.le u.val) le_rfl
      |>.aestronglyMeasurable) hpoint
  have hL2 := tendsto_brownianIntegralL2_provider hB i u F f hF
  have hint := (tendstoInMeasure_of_tendsto_Lp hL2).comp hns.tendsto_atTop
  have hint' : TendstoInMeasure P (fun n => (H (ns n)).brownianSum B i u) atTop
      (brownianIntegralL2 hB i u f : Ω → ℝ) :=
    hint.congr (fun n => brownianIntegralL2_elementary_provider hB i u (H (ns n))
      (F (ns n)) (hg (ns n))) Filter.EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique hi hint'

/-- If two square-integrable inputs agree up to a bounded stopping time,
their continuous Brownian integrals agree there on one event for all
endpoints. Thus local constructions with different cutoffs are consistent.
The time-probability agreement refers to the actual L² representatives and
includes the stopping endpoint; changing that single time has no effect.
Used for the local Itô construction and stopped identity in [BI-3.4a],
and for localized density calculations in [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.localization_consistency_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB i g J)
    (τ : Ω → Set.Iic T)
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hfg : ∀ᵐ z ∂timeProbabilityMeasure T P,
      z.1 ≤ (τ z.2).val → f.val z = g.val z) :
    ∀ᵐ ω ∂P, ∀ u : Set.Iic T, u ≤ τ ω → I u ω = J u ω := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let q := f - g
  let M : Set.Iic T → Ω → ℝ := fun u ω => I u ω - J u ω
  have hM : IsContinuousBrownianIntegral hB i q M := by
    have hl := hI.linear_provider hJ 1 (-1)
    rw [show (-1 : ℝ) • g = -g from neg_one_smul ℝ g] at hl
    simpa only [q, M, one_smul, one_mul, neg_one_mul, sub_eq_add_neg] using hl
  have hzero : ∀ᵐ z ∂timeProbabilityMeasure T P, z.1 ≤ (τ z.2).val → q.val z = 0 := by
    filter_upwards [hfg, Lp.coeFn_sub f.val g.val] with z hz hsub
    intro ht
    change (f.val - g.val) z = 0
    rw [hsub, Pi.sub_apply, hz ht, sub_self]
  -- Elementary approximation converges in the continuous uniform path norm.
  obtain ⟨H, v, hv, hlim⟩ := (mem_elementaryIntegralDomain_iff_provider q.val).mp q.property
  let F : ℕ → elementaryIntegralDomain ℱ T P := fun n =>
    elementaryDomainInclusion ⟨v n, H n, hv n⟩
  have hF : Tendsto F atTop (𝓝 q) := tendsto_subtype_rng.mpr hlim
  obtain ⟨ns, hns, huniform⟩ := hM.exists_uniform_elementary_approximation H v hv hlim
  have hpoint (σ : Ω → Set.Iic T) : ∀ᵐ ω ∂P,
      Tendsto (fun n => (H (ns n)).brownianSum B i (σ ω) ω) atTop (𝓝 (M (σ ω) ω)) := by
    filter_upwards [huniform] with ω hω
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact (hω ε hε).mono (fun n hn => by simpa only [dist_eq_norm] using hn (σ ω))
  -- Round bounded stops as in the elementary identity; the stopped energy tends to zero.
  have hfixed (u : Set.Iic T) : (fun ω => M (min (τ ω) u) ω) =ᵐ[P] 0 := by
    let σ : Ω → Set.Iic T := fun ω => min (τ ω) u
    have hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)) := by
      convert hτ.min_const u.val using 1
    choose d hd hsum using (fun n => (H (ns n)).stopped_input hB i σ hσ)
    have hbound (n) : ‖d n‖ ≤ ‖F (ns n) - q‖ := by
      change ‖(d n).val‖ ≤ ‖(F (ns n)).val - q.val‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hd n, hv (ns n), hzero, Lp.coeFn_sub (F (ns n)).val q.val]
        with z hdz hvz hz hsub
      change (F (ns n)).val z = (H (ns n)).process z.1 z.2 at hvz
      by_cases ht : z.1 ≤ (σ z.2).val
      · rw [hdz, ite_eq_left ht, hsub, Pi.sub_apply, hvz,
          hz (ht.trans (min_le_left _ _)), sub_zero]
      · rw [hdz, ite_eq_right ht, norm_zero]; exact norm_nonneg _
    have hd0 : Tendsto d atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      apply squeeze_zero (fun n => norm_nonneg (d n)) hbound
      simpa only [Function.comp_def, sub_self, norm_zero] using
        ((hF.comp hns.tendsto_atTop).sub_const q).norm
    have hi0 := tendsto_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ d 0 hd0
    rw [map_zero] at hi0
    have hp0 := (tendstoInMeasure_of_tendsto_Lp hi0).congr hsum
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))
    have hpM := tendstoInMeasure_of_tendsto_ae
      (fun n => (Lp.memLp _).aestronglyMeasurable.congr (hsum n)) (hpoint σ)
    exact tendstoInMeasure_ae_unique hpM hp0
  -- Continuity makes the agreement event common to all endpoints before the stop.
  have hc : ∀ᵐ ω ∂P, Continuous (fun u => M (min (τ ω) u) ω) :=
    hM.2.1.mono (fun ω hω => hω.comp (continuous_const.min continuous_id))
  filter_upwards [ae_forall_eq_of_continuous hc (Eventually.of_forall (fun _ => continuous_const))
    hfixed]
    with ω hω
  intro u hu
  have hz := hω u
  rw [min_eq_right hu] at hz
  exact sub_eq_zero.1 hz

end PathLaws
end
