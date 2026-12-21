/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.CoboundaryApproximation
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Coboundary -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An almost-everywhere fixed measurable function has a literally invariant
representative, for Birkhoff's pointwise ergodic theorem; used for
Dynkin (1978) Lemma 6.1. -/
theorem invariant_version_of_measurePreserving (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (f : Ω → ℝ) (hm : Measurable f)
    (hf : (fun x => f (T x)) =ᵐ[μ] f) :
    ∃ p : Ω → ℝ, Measurable[MeasurableSpace.invariants T] p ∧ p =ᵐ[μ] f := by
  -- Taking the forward-orbit limit is measurable and unchanged by a finite shift.
  let p : Ω → ℝ := fun x => limUnder atTop (fun n : ℕ => f (T^[n] x))
  have hpm : Measurable p :=
    (StronglyMeasurable.limUnder (fun n =>
      (hm.comp (hT.measurable.iterate n)).stronglyMeasurable)).measurable
  have hpinv (x : Ω) : p (T x) = p x := by
    dsimp only [p, limUnder]
    simp only [← Function.iterate_succ_apply]
    change Filter.lim (map ((fun n : ℕ => f (T^[n] x)) ∘ (fun n => n + 1)) atTop) = _
    rw [← map_map, map_add_atTop_eq_nat]
  -- On a common full event all forward values equal the original value.
  have hiter (n : ℕ) : (fun x => f (T^[n] x)) =ᵐ[μ] f := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [hT.quasiMeasurePreserving.ae ih, hf] with x hx hy
      simpa only [Function.iterate_succ_apply] using hx.trans hy
  refine ⟨p, ?_, ?_⟩
  · intro s hs
    refine MeasurableSpace.measurableSet_invariants.mpr ⟨hpm hs, ?_⟩
    ext x
    change p (T x) ∈ s ↔ p x ∈ s
    rw [hpinv]
  · filter_upwards [ae_all_iff.mpr hiter] with x hx
    have hlim : Tendsto (fun n : ℕ => f (T^[n] x)) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr (fun n => (hx n).symm)
    exact hlim.limUnder_eq

/-- The Koopman fixed vectors are exactly the invariant-field measurable
vectors. Birkhoff's pointwise ergodic theorem; used for Dynkin (1978) Lemma 6.1. -/
theorem koopman_fixed_iff_of_measurePreserving (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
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
    obtain ⟨p, hp, hpv⟩ := invariant_version_of_measurePreserving T hT (hm.mk v)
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
literal invariant field. Birkhoff's pointwise ergodic theorem; used for
Dynkin (1978) Lemma 6.1. -/
theorem koopman_fixed_subspace_of_measurePreserving (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    ((Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap.eqLocus
      (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) =
      lpMeas ℝ ℝ (MeasurableSpace.invariants T) 2 μ := by
  ext v
  exact koopman_fixed_iff_of_measurePreserving T hT v

end ErgodicTheory

namespace ErgodicTheory

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hilbert orbit averages have the scalar orbit averages as representatives;
this is the representative bridge for Birkhoff's pointwise ergodic theorem;
used for Dynkin (1978) Lemma 6.1. -/
theorem coeFn_koopman_average_of_measurePreserving (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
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

end ErgodicTheory

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem projection_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K L : Submodule ℝ H)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) (v : H) :
    (K.orthogonalProjectionOnto v : H) = (L.orthogonalProjectionOnto v : H) := by
  subst L
  rfl

/-- Approximation by an invariant function and a bounded coboundary for
Birkhoff's pointwise ergodic theorem; used for Dynkin (1978) Lemma 6.1. -/
theorem invariant_coboundary_approximation_of_measurePreserving
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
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
    have hproj := projection_congr _ _ (koopman_fixed_subspace_of_measurePreserving T hT) v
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
    refine (coeFn_koopman_average_of_measurePreserving T hT v N).trans ?_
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
