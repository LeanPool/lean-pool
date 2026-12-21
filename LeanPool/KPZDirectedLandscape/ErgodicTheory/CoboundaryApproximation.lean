/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.MaximalWeak
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.InvariantVersions
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Invariant representatives and bounded coboundary approximation for the independent lattice input
to `lm:Bus54`. -/

@[expose] public section

open Filter Set
open scoped Topology BigOperators ENNReal

namespace ErgodicTheory

variable {Ω : Type*}

/-- The finite double sum used for bounded coboundary approximation in `lm:Bus54`. -/
noncomputable def coboundarySum (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (((n + 1 : ℕ) : ℝ)⁻¹) *
    ∑ j ∈ Finset.range (n + 1), birkhoffSum T f j ω

/-- Telescoping the finite double sum gives the approximation error in `lm:Bus54`. -/
theorem coboundarySum_sub_comp (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    coboundarySum T f n ω - coboundarySum T f n (T ω) =
      f ω - orbitAverage T f n ω := by
  -- Telescope each inner orbit sum.
  have htel (j : ℕ) :
      birkhoffSum T f j ω - birkhoffSum T f j (T ω) =
        f ω - f (T^[j] ω) := by
    linarith only [birkhoffSum_apply_sub_birkhoffSum T f j ω]
  unfold coboundarySum orbitAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [htel]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_sub]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- A bounded input gives a bounded finite coboundary sum in `lm:Bus54`. -/
theorem coboundarySum_bound (T : Ω → Ω) (f : Ω → ℝ)
    {C : ℝ} (hf : ∀ ω, |f ω| ≤ C) (n : ℕ) (ω : Ω) :
    |coboundarySum T f n ω| ≤
      (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * C := by
  -- Bound the inner sums term by term and then the outer finite sum.
  unfold coboundarySum
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  unfold birkhoffSum
  calc
    |∑ k ∈ Finset.range j, f (T^[k] ω)| ≤
        ∑ k ∈ Finset.range j, |f (T^[k] ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range j, C := Finset.sum_le_sum fun _ _ => hf _
    _ = (j : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Bounded coboundaries have vanishing orbit averages, as used in `lm:Bus54`. -/
theorem tendsto_orbitAverage_coboundary (T : Ω → Ω) (v : Ω → ℝ)
    (hv : ∃ C : ℝ, ∀ ω, |v ω| ≤ C) (ω : Ω) :
    Tendsto (fun n => orbitAverage T (fun x => v x - v (T x)) n ω)
      atTop (𝓝 0) := by
  -- The average telescopes to the difference of two bounded orbit averages.
  obtain ⟨C, hC⟩ := hv
  have hbounded : Bornology.IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨x, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (hC x)⟩
  have hlim := (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded T ω).neg
  have hsucc := hlim.comp (tendsto_add_atTop_nat 1)
  convert hsucc using 1
  · ext n
    simp only [Function.comp_apply, orbitAverage, birkhoffAverage, birkhoffSum, smul_eq_mul,
      Finset.sum_sub_distrib, mul_sub]
    simp_rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    ring
  · rw [neg_zero]

end ErgodicTheory

namespace ErgodicTheory

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem preserving_perm_zpow (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (z : ℤ) :
    MeasurePreserving (T.toEquiv ^ z : Equiv.Perm Ω) μ μ := by
  have hpow (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (n : ℕ) :
      MeasurePreserving (e.toEquiv ^ n : Equiv.Perm Ω) μ μ := by
    simpa only [Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv] using he.iterate n
  cases z with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow T hT n
  | negSucc n =>
    simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, MeasurableEquiv.symm] using
      hpow T.symm (hT.symm T) (n + 1)

private noncomputable def integerShift (T : Ω ≃ᵐ Ω)
    (hT : MeasurePreserving T μ μ) (z : Multiplicative ℤ) : Ω ≃ᵐ Ω where
  toEquiv := T.toEquiv ^ z.toAdd
  measurable_toFun := (preserving_perm_zpow T hT z.toAdd).measurable
  measurable_invFun := by
    have h := (preserving_perm_zpow T hT (-z.toAdd)).measurable
    simpa only [zpow_neg, Equiv.Perm.inv_def] using h

private theorem ae_invariant_zpow (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf : (fun x => f (T x)) =ᵐ[μ] f) (z : ℤ) :
    (fun x => f ((T.toEquiv ^ z : Equiv.Perm Ω) x)) =ᵐ[μ] f := by
  have hi : (fun x => f (T.symm x)) =ᵐ[μ] f := by
    filter_upwards [(hT.symm T).quasiMeasurePreserving.ae hf] with x hx
    simpa only [T.apply_symm_apply] using hx.symm
  have hpow (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
      (hf : (fun x => f (e x)) =ᵐ[μ] f) (n : ℕ) :
      (fun x => f ((e.toEquiv ^ n : Equiv.Perm Ω) x)) =ᵐ[μ] f := by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [he.quasiMeasurePreserving.ae ih, hf] with x hx hy
      simpa only [pow_succ, Equiv.Perm.mul_apply, MeasurableEquiv.coe_toEquiv] using hx.trans hy
  cases z with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow T hT hf n
  | negSucc n =>
    simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, MeasurableEquiv.symm] using
      hpow T.symm (hT.symm T) hi (n + 1)

/-- A fixed measurable function has a literally invariant representative;
this is the one-transformation specialization used in `lm:Bus54`. -/
theorem invariant_version_single (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hm : Measurable f) (hf : (fun x => f (T x)) =ᵐ[μ] f) :
    ∃ p : Ω → ℝ, Measurable[MeasurableSpace.invariants T] p ∧ p =ᵐ[μ] f := by
  let : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  -- Apply the countable-group invariant version to all integer powers.
  obtain ⟨p, hp, hpf⟩ := ErgodicTheory.invariant_version μ (integerShift T hT)
    (by intro x; rfl)
    (by intro g h x; exact congrArg (fun e : Equiv.Perm Ω => e x)
          (zpow_add T.toEquiv g.toAdd h.toAdd))
    (fun z => preserving_perm_zpow T hT z.toAdd) f hm
    (fun z => ae_invariant_zpow T hT f hf z.toAdd)
  refine ⟨p, ?_, hpf⟩
  have hle : (⨅ g, MeasurableSpace.invariants (integerShift T hT g)) ≤
      MeasurableSpace.invariants T := by
    simpa only [integerShift, MeasurableEquiv.coe_mk, toAdd_ofAdd, zpow_one,
      MeasurableEquiv.coe_toEquiv] using
      (iInf_le (fun g => MeasurableSpace.invariants (integerShift T hT g))
        (Multiplicative.ofAdd (1 : ℤ)))
  exact hp.mono hle le_rfl

end ErgodicTheory

namespace ErgodicTheory

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Koopman fixed vectors are exactly the invariant-field measurable
vectors, as used to identify the projection in `lm:Bus54`. -/
theorem koopman_fixed_iff (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving T hT v = v ↔
      AEStronglyMeasurable[MeasurableSpace.invariants T] (v : Ω → ℝ) μ := by
  constructor
  · intro hfix
    -- Make the fixed vector literally invariant using the invariant version theorem.
    have hvae : (fun x => v (T x)) =ᵐ[μ] (v : Ω → ℝ) := by
      have h := Lp.coeFn_compMeasurePreserving v hT
      rw [hfix] at h
      exact h.symm
    let hm := Lp.aestronglyMeasurable v
    have hmk : (fun x => hm.mk v (T x)) =ᵐ[μ] hm.mk v := by
      filter_upwards [hT.quasiMeasurePreserving.ae hm.ae_eq_mk, hvae,
        hm.ae_eq_mk] with x hx hy hz
      exact hx.symm.trans (hy.trans hz)
    obtain ⟨p, hp, hpv⟩ := invariant_version_single T hT (hm.mk v)
      hm.stronglyMeasurable_mk.measurable hmk
    exact hp.stronglyMeasurable.aestronglyMeasurable.congr
      (hpv.trans hm.ae_eq_mk.symm)
  · intro hv
    -- A representative measurable for the literal invariant field is fixed everywhere.
    have hinv := MeasurableSpace.comp_eq_of_measurable_invariants
      hv.stronglyMeasurable_mk.measurable
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v hT,
      hT.quasiMeasurePreserving.ae hv.ae_eq_mk, hv.ae_eq_mk] with x hx hy hz
    exact hx.trans (hy.trans ((congrFun hinv x).trans hz.symm))

/-- The Hilbert mean-ergodic projection is conditional expectation onto the
literal invariant field in the proof of `lm:Bus54`. -/
theorem koopman_fixed_subspace (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ) :
    ((Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap.eqLocus
      (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) =
      lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 μ := by
  ext v
  exact koopman_fixed_iff T hT v

end ErgodicTheory

namespace ErgodicTheory

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hilbert orbit averages have the scalar orbit averages as representatives;
this is the representative bridge in `lm:Bus54`. -/
theorem coeFn_koopman_average (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (v : Lp ℝ 2 μ) (n : ℕ) :
    ((birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
      id (n + 1) v : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] orbitAverage T v n := by
  -- Identify the iterates, then the finite sum and scalar multiple.
  have hit (j : ℕ) :
      ((((Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap)^[j] v : Lp ℝ 2 μ) : Ω → ℝ)
        =ᵐ[μ] fun x => v (T^[j] x) := by
    change (((Lp.compMeasurePreserving T hT)^[j] v : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] _
    rw [Lp.compMeasurePreserving_iterate]
    exact Lp.coeFn_compMeasurePreserving v (hT.iterate j)
  unfold birkhoffAverage birkhoffSum
  refine (Lp.coeFn_smul _ _).trans ?_
  have hs := (Lp.coeFn_finsetSum (Finset.range (n + 1))
    (fun j => ((Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap)^[j] v)).trans
      (eventuallyEq_sum fun j _ => hit j)
  filter_upwards [hs] with x hx
  simpa only [Finset.sum_apply, id_eq, Pi.smul_apply, smul_eq_mul, orbitAverage] using
    congrArg (fun a : ℝ => (((n + 1 : ℕ) : ℝ)⁻¹) * a) hx

/-- On a probability space the integral norm is bounded by the L² norm;
this is the exponent comparison used in `lm:Bus54`. -/
theorem integral_abs_le_L2_norm [IsProbabilityMeasure μ] (v : Lp ℝ 2 μ) :
    Integrable (fun x => |v x|) μ ∧ (∫ x, |v x| ∂μ) ≤ ‖v‖ := by
  refine ⟨(memLp_one_iff_integrable.mp
    ((Lp.memLp v).mono_exponent (by norm_num))).abs, ?_⟩
  -- Compare exponents one and two before passing to real norms.
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable v),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

end ErgodicTheory

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The finite coboundary sum in `lm:Bus54` is integrable. -/
theorem integrable_coboundarySum (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (coboundarySum T f n) μ := by
  -- Every translate is integrable by measure preservation.
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro k _
  exact (hT.iterate k).integrable_comp_of_integrable hf

omit [MeasurableSpace Ω] in
/-- Invariant functions plus bounded coboundaries have pointwise convergent
averages, as used in `lm:Bus54`. -/
theorem tendsto_orbitAverage_invariant_add_coboundary
    (T : Ω → Ω) (p v : Ω → ℝ) (hp : ∀ ω, p (T ω) = p ω)
    (hv : ∃ C : ℝ, ∀ ω, |v ω| ≤ C) (ω : Ω) :
    Tendsto (fun n => orbitAverage T (fun x => p x + (v x - v (T x))) n ω)
      atTop (𝓝 (p ω)) := by
  -- The invariant summand is unchanged by averaging.
  have hpavg (n : ℕ) : orbitAverage T p n ω = p ω := by
    change (((n + 1 : ℕ) : ℝ)⁻¹) * birkhoffSum T p (n + 1) ω = p ω
    rw [birkhoffSum_apply_of_comp_eq (funext hp), nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  -- The bounded coboundary average tends to zero by telescoping.
  have hlim := (tendsto_const_nhds (x := p ω) (f := atTop)).add
    (tendsto_orbitAverage_coboundary T v hv ω)
  simp only [add_zero] at hlim
  convert hlim using 1
  ext n
  simp only [orbitAverage, Finset.sum_add_distrib, mul_add]
  exact congrArg (fun a => a + orbitAverage T (fun x => v x - v (T x)) n ω) (hpavg n)

omit [MeasurableSpace Ω] in
/-- The error of the explicit invariant-plus-coboundary approximation in
`lm:Bus54` is the error of the corresponding finite orbit average. -/
theorem invariant_coboundary_error (T : Ω → Ω) (f p : Ω → ℝ) (n : ℕ) (ω : Ω) :
    f ω - (p ω + (coboundarySum T f n ω - coboundarySum T f n (T ω))) =
      orbitAverage T f n ω - p ω := by
  rw [coboundarySum_sub_comp]
  ring

end ErgodicTheory

namespace ErgodicTheory

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem projection_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K L : Submodule ℝ H)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) (v : H) :
    (K.orthogonalProjectionOnto v : H) = (L.orthogonalProjectionOnto v : H) := by
  subst L
  rfl

/-- Approximation by an invariant function and a bounded coboundary, used in
the one-transformation ergodic argument for `lm:Bus54`. -/
theorem invariant_coboundary_approximation
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hm : Measurable f) (hi : Integrable f μ)
    (hb : ∃ C : ℝ, ∀ ω, |f ω| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Ω → ℝ, Integrable g μ ∧
      Integrable (fun ω => |f ω - g ω|) μ ∧
      (∫ ω, |f ω - g ω| ∂μ) < ε ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => orbitAverage T g n ω) atTop
        (𝓝 (μ[f | MeasurableSpace.invariants T] ω)) := by
  classical
  -- Put the bounded input in L² and apply the Hilbert mean ergodic theorem.
  obtain ⟨C, hC⟩ := hb
  have hf2 : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)
  let v : Lp ℝ 2 μ := hf2.toLp f
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    exact le_of_eq (by simp only [U, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map, one_mul])
  let q : Lp ℝ 2 μ := condExpL2 ℝ ℝ (MeasurableSpace.invariants_le T) v
  let a : ℕ → Lp ℝ 2 μ := fun n => birkhoffAverage ℝ U id (n + 1) v
  have hmean : Tendsto a atTop (𝓝 q) := by
    let : Fact (MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω›) :=
      ⟨MeasurableSpace.invariants_le T⟩
    have h := (U.tendsto_birkhoffAverage_orthogonalProjection hU v).comp
      (tendsto_add_atTop_nat 1)
    have hproj := projection_congr _ _ (koopman_fixed_subspace T hT) v
    change ((U.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto v :
      Lp ℝ 2 μ) = q at hproj
    rw [hproj] at h
    exact h
  -- The fixed subspace is the invariant field; its projection is conditional expectation.
  have hqm := aestronglyMeasurable_condExpL2 (𝕜 := ℝ) (E := ℝ)
    (MeasurableSpace.invariants_le T) v
  let p : Ω → ℝ := hqm.mk q
  have hpq : (q : Ω → ℝ) =ᵐ[μ] p := hqm.ae_eq_mk
  have hpmeas : Measurable[MeasurableSpace.invariants T] p :=
    hqm.stronglyMeasurable_mk.measurable
  have hpinv : ∀ x, p (T x) = p x :=
    congrFun (MeasurableSpace.comp_eq_of_measurable_invariants hpmeas)
  have hpcond : p =ᵐ[μ] μ[f | MeasurableSpace.invariants T] :=
    hpq.symm.trans (hf2.condExpL2_ae_eq_condExp (𝕜 := ℝ)
      (MeasurableSpace.invariants_le T))
  have hpi : Integrable p μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp q).mono_exponent (by norm_num))).congr hpq
  -- Select a finite Hilbert average with error less than ε.
  obtain ⟨N, hN⟩ := (hmean.eventually (Metric.ball_mem_nhds q hε)).exists
  have hNnorm : ‖a N - q‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hN
  have ha : (a N : Ω → ℝ) =ᵐ[μ] orbitAverage T f N := by
    refine (coeFn_koopman_average T hT v N).trans ?_
    exact hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ
      hf2.coeFn_toLp (N + 1)
  -- Use the explicit bounded double sum and telescope its error.
  let b := coboundarySum T f N
  let g : Ω → ℝ := fun x => p x + (b x - b (T x))
  have hbi : Integrable b μ := integrable_coboundarySum T hT f hi N
  have hgi : Integrable g μ := hpi.add (hbi.sub (hT.integrable_comp_of_integrable hbi))
  refine ⟨g, hgi, (hi.sub hgi).abs, ?_, ?_⟩
  · have herr : (fun x => f x - g x) =ᵐ[μ] (a N - q : Lp ℝ 2 μ) := by
      filter_upwards [ha, hpq, Lp.coeFn_sub (a N) q] with x hx hy hz
      rw [hz]
      change f x - (p x + (coboundarySum T f N x - coboundarySum T f N (T x))) = _
      rw [invariant_coboundary_error]
      change orbitAverage T f N x - p x = (a N) x - q x
      rw [hx, hy]
    calc
      (∫ x, |f x - g x| ∂μ) = ∫ x, |(a N - q) x| ∂μ :=
        integral_congr_ae (herr.fun_comp abs)
      _ ≤ ‖a N - q‖ := (integral_abs_le_L2_norm (a N - q)).2
      _ < ε := hNnorm
  · filter_upwards [hpcond] with x hx
    rw [← hx]
    exact tendsto_orbitAverage_invariant_add_coboundary T p b hpinv
      ⟨_, fun y => coboundarySum_bound T f hC N y⟩ x

end ErgodicTheory
