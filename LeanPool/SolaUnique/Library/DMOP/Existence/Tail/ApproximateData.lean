/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergySolutions
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Approximate data

Truncate the diffuse density and add bounded densities for the singular
parts. The resulting signed data are diffuse and have uniformly bounded mass.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- A diffuse signed measure `ν'` (no mass on Borel sets with polar image) has the capacitary
decomposition `(ν', 0, 0)`; this is the decomposition of the approximate data, used to apply the
truncation energy and finiteness estimate
and the tail-to-product implication to the approximate solutions. -/
theorem DE1_capDecomp_of_diffuse {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (ν' : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → ν'.totalVariation E = 0) :
    IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ ν' ν' 0 0 := by
  have hpol : IsPolar p (Subtype.val '' (∅ : Set ↥(Problem.dirichlet.carrier Ω))) := by
    rw [Set.image_empty]
    exact isPolar_empty hp
  refine ⟨?_, hdiff, ?_, ⟨∅, MeasurableSet.empty, hpol, ?_⟩, ⟨∅, MeasurableSet.empty, hpol, ?_⟩⟩
  · simp only [FiniteMeasure.toMeasure_zero, Measure.toSignedMeasure_zero, add_zero, sub_zero]
  · rw [FiniteMeasure.toMeasure_zero]
    exact MeasureTheory.Measure.MutuallySingular.zero_left
  · rw [FiniteMeasure.toMeasure_zero, Measure.coe_zero, Pi.zero_apply]
  · rw [FiniteMeasure.toMeasure_zero, Measure.coe_zero, Pi.zero_apply]

/-- `T_k t = t` for `|t| ≤ k`. -/
theorem DE1_trunc_of_abs_le {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : |t| ≤ k) : trunc k hk t = t := by
  unfold trunc
  rw [min_eq_left (le_of_abs_le ht), max_eq_right (neg_le_of_abs_le ht)]

/-- Step 2 of the route, the `L¹` part: the truncations `f_j = T_{j+1} f` of `f ∈ L¹(Ω)` are
bounded, integrable, dominated by `|f|`, and converge to `f` in `L¹(Ω)`. -/
theorem DE1_truncData {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∀ j : ℕ, MemLp (fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∀ j : ℕ, Integrable (fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    (∀ (j : ℕ) (x : Fin n → ℝ), |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)| ≤ |f x|) ∧
    Tendsto (fun j : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
      |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x|) atTop (𝓝 0) := by
  have hm : ∀ j : ℕ, AEStronglyMeasurable
      (fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (continuous_trunc _ _).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hle : ∀ (j : ℕ) (x : Fin n → ℝ),
      |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)| ≤ |f x| := fun j x =>
    (abs_trunc_le_both _ _ _).1
  refine ⟨fun j => memLp_top_of_bound (hm j) ((j : ℝ) + 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_trunc_le_both _ _ _).2),
    fun j => hf.norm.mono' (hm j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hle j x), hle, ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (F := fun (j : ℕ) x => |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x|)
    (f := fun _ => (0 : ℝ)) (fun x => 2 * |f x|)
    (fun j => ((hm j).sub hf.aestronglyMeasurable).norm)
    ((hf.norm.const_mul 2).congr (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs]))
    (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs]
      calc |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x|
          ≤ |trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)| + |f x| := abs_sub _ _
        _ ≤ 2 * |f x| := by linarith [hle j x])
    (Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge |f x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      have hj' : |f x| ≤ (j : ℝ) + 1 := by
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      rw [DE1_trunc_of_abs_le _ hj', sub_self, abs_zero])
  simpa using hlim

/-- Integration against a density measure on the carrier: for a measurable density
`ρ : ℝⁿ → ℝ≥0`, the measure `ρ dx` on `X = ↥(Problem.dirichlet.carrier Ω)` (Lebesgue measure pulled
back to `X`, with density `ρ`) satisfies `∫_X φ d(ρ dx) = ∫_Ω ρ φ`. -/
theorem DE1_integral_density {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (ρ : (Fin n → ℝ) → NNReal) (hρ : Measurable ρ) (φ : (Fin n → ℝ) → ℝ) :
    ∫ x : ↥(Problem.dirichlet.carrier Ω), φ (x : Fin n → ℝ)
        ∂((volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
          (fun x => (ρ (x : Fin n → ℝ) : ENNReal))) =
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρ x : ℝ) * φ x := by
  have hm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hρ' : Measurable fun x : ↥(Problem.dirichlet.carrier Ω) => ρ (x : Fin n → ℝ) :=
    hρ.comp measurable_subtype_coe
  rw [integral_withDensity_eq_integral_smul hρ']
  have e : volume.restrict (Ω : Set (Fin n → ℝ)) =
      (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).map
        Subtype.val := (map_comap_subtype_coe hm volume).symm
  rw [e, (MeasurableEmbedding.subtype_coe hm).integral_map]
  simp only [NNReal.smul_def, smul_eq_mul]

/-- The density measure `ρ dx` on the carrier is finite when `ρ ∈ L¹(Ω)`. -/
theorem DE1_isFiniteMeasure_density {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (ρ : (Fin n → ℝ) → NNReal)
    (hint : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    IsFiniteMeasure
      ((volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
        (fun x => (ρ (x : Fin n → ℝ) : ENNReal))) := by
  have hm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  refine isFiniteMeasure_withDensity ?_
  have e : volume.restrict (Ω : Set (Fin n → ℝ)) =
      (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).map
        Subtype.val := (map_comap_subtype_coe hm volume).symm
  have h := hint.hasFiniteIntegral
  rw [HasFiniteIntegral, e, (MeasurableEmbedding.subtype_coe hm).lintegral_map] at h
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
  refine lintegral_congr fun x => ?_
  simp

/-- Step 2 of the route, the representation of the approximate datum: if `μd = f - div g` on
smooth tests and the finite measures `mP`, `mM` on the carrier act on smooth tests as the densities
`ρp`, `ρm`, then `μd + mP - mM = (f + ρp - ρm) - div g` on smooth tests. -/
theorem DE1_represents_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (mP mM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) (ρp ρm : (Fin n → ℝ) → ℝ)
    (hP : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ))
        (mP : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x => ρp x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x, φ (x : Fin n → ℝ) ∂(mP : Measure ↥(Problem.dirichlet.carrier Ω)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), ρp x * φ x)
    (hM : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ))
        (mM : Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x => ρm x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x, φ (x : Fin n → ℝ) ∂(mM : Measure ↥(Problem.dirichlet.carrier Ω)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), ρm x * φ x) :
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      (μd + (mP : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          (mM : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).Integrable
        (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => (f x + ρp x - ρm x) * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(μd +
          (mP : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          (mM : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (f x + ρp x - ρm x) * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  intro φ hφ hc hs
  obtain ⟨h1, h2, h3, h4⟩ := h φ hφ hc hs
  obtain ⟨iP, iP', eP⟩ := hP φ hφ hc hs
  obtain ⟨iM, iM', eM⟩ := hM φ hφ hc hs
  have jP : ((mP : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).Integrable
      (fun x => φ (x : Fin n → ℝ)) := by
    simp only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact iP
  have jM : ((mM : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).Integrable
      (fun x => φ (x : Fin n → ℝ)) := by
    simp only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact iM
  have e : (fun x => (f x + ρp x - ρm x) * φ x) =
      fun x => f x * φ x + ρp x * φ x - ρm x * φ x := by
    funext x
    ring
  refine ⟨(h1.add_vectorMeasure jP).sub_vectorMeasure jM, ?_, h3, ?_⟩
  · rw [e]
    exact (h2.add iP').sub iM'
  · rw [VectorMeasure.integral_sub_vectorMeasure (h1.add_vectorMeasure jP) jM,
      VectorMeasure.integral_add_vectorMeasure h1 jP, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure, h4, eP, eM, e,
      integral_sub (f := fun x => f x * φ x + ρp x * φ x) (g := fun x => ρm x * φ x)
        (h2.add iP') iM', integral_add h2 iP']
    ring

/-- The density measure `ρ dx` on the carrier acts on bounded continuous `φ` as `∫_Ω ρ φ`, with
the integrabilities needed by `DE1_represents_add`. -/
theorem DE1_density_action {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (ρ : (Fin n → ℝ) → NNReal) (hρ : Measurable ρ)
    (hint : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (φ : (Fin n → ℝ) → ℝ) (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ))
        ((volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
          (fun x => (ρ (x : Fin n → ℝ) : ENNReal))) ∧
      Integrable (fun x => (ρ x : ℝ) * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x : ↥(Problem.dirichlet.carrier Ω), φ (x : Fin n → ℝ)
          ∂((volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
            (fun x => (ρ (x : Fin n → ℝ) : ENNReal))) =
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρ x : ℝ) * φ x := by
  have := DE1_isFiniteMeasure_density ρ hint
  refine ⟨Integrable.of_bound ((hφ.comp continuous_subtype_val).aestronglyMeasurable) C
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hC _), ?_, DE1_integral_density ρ hρ φ⟩
  refine (hint.const_mul C).mono' (hint.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, NNReal.abs_eq, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (ρ x).2

/-- Polar sets are Lebesgue-null: a competitor `w ≥ 1` a.e. on an open `G ⊇ E` has
`|G| ≤ ∫ |w|^p ≤ ‖w‖^p`. -/
theorem DE1_volume_eq_zero_of_isPolar {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {E : Set (Fin n → ℝ)}
    (hE : IsPolar p E) : volume E = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm ?_ bot_le
  have hcap : capacity p E = 0 := hE
  rw [← hcap]
  unfold capacity
  refine le_iInf₂ fun w hw => ?_
  obtain ⟨G, -, hEG, hwG⟩ := hw
  set μT := volume.restrict
    ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) with hμT
  have hμ : μT = volume := by
    rw [hμT, TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  set I := ∫⁻ x, ‖w.value x‖ₑ ^ p ∂μT with hI
  have hnorm : ENNReal.ofReal (‖w.value‖ ^ p) = I := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := ⇑w.value) (μ := μT)
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    have hfin : I ≠ ⊤ := by
      have := Lp.eLpNorm_lt_top w.value
      rw [h] at this
      rw [hI]
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at this
      exact lt_irrefl _ this
    rw [Lp.norm_def, h, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact ENNReal.ofReal_toReal hfin
  calc volume E ≤ volume G := measure_mono hEG
    _ = ∫⁻ x in G, 1 := (setLIntegral_one G).symm
    _ ≤ ∫⁻ x in G, ‖w.value x‖ₑ ^ p := by
        refine lintegral_mono_ae ?_
        filter_upwards [hwG] with x hx
        refine ENNReal.one_le_rpow ?_ hp0
        rw [← ofReal_norm, Real.norm_eq_abs]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
    _ ≤ ∫⁻ x, ‖w.value x‖ₑ ^ p := setLIntegral_le_lintegral G _
    _ = I := by rw [hI, hμ]
    _ = ENNReal.ofReal (‖w.value‖ ^ p) := hnorm.symm
    _ ≤ ENNReal.ofReal (‖w‖ ^ p) := by
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
        exact WithLp.norm_fst_le _ (w : WithLp (ENNReal.ofReal p)
          (Lp ℝ (ENNReal.ofReal p) μT × Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μT))

/-- The density measure `ρ dx` on the carrier, as a finite measure, for `ρ ∈ L¹(Ω)`. -/
@[expose] noncomputable def DE1_densityMeasure {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (ρ : (Fin n → ℝ) → NNReal)
    (hint : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    FiniteMeasure ↥(Problem.dirichlet.carrier Ω) :=
  ⟨(volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
    (fun x => (ρ (x : Fin n → ℝ) : ENNReal)), DE1_isFiniteMeasure_density ρ hint⟩

/-- Step 3 for the approximate data: with `μd = f - div g` and densities `dP, dM ∈ L¹(Ω)` such that
`f + dP - dM ∈ Lᵖ'(Ω)`, the energy solution of `-div a(x, Dw) = (f + dP - dM) - div g` exists and
is a tail solution of `(μd + dP dx - dM dx, 0, 0)` (given a Poincaré bound on `W^{1,p}_0(Ω)`). -/
theorem DE1_exists_approxSolution_density {n : ℕ} {hn : 2 ≤ n}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (dP dM : (Fin n → ℝ) → NNReal) (hdP : Measurable dP) (hdM : Measurable dM)
    (hiP : Integrable (fun x => (dP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : Integrable (fun x => (dM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfp : MemLp (fun x => f x + (dP x : ℝ) - (dM x : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p ∧
      (∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)), (f x + (dP x : ℝ) - (dM x : ℝ)) * z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) ∧
      ∃ U : (Fin n → ℝ) → EReal,
      IsTail hn Ω hΩ p hp a
        (μd + ((DE1_densityMeasure dP hiP : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          ((DE1_densityMeasure dM hiM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
        0 0 (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) U := by
  have hact : ∀ (ρ : (Fin n → ℝ) → NNReal) (hρ : Measurable ρ)
      (hi : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ (x : Fin n → ℝ))
        ((DE1_densityMeasure ρ hi : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)) ∧
      Integrable (fun x => (ρ x : ℝ) * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x, φ (x : Fin n → ℝ) ∂((DE1_densityMeasure ρ hi :
          FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) : Measure ↥(Problem.dirichlet.carrier Ω)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρ x : ℝ) * φ x := by
    intro ρ hρ hi φ hφ hc _
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
    exact DE1_density_action ρ hρ hi φ hφ.continuous (C := C) fun x => by
      rw [← Real.norm_eq_abs]
      exact hC x
  exact DE1_exists_approxSolution (hn := hn) hΩ hp hpn ha hν hΛ hk₀ hfield
    ((hf.add hiP).sub hiM) hfp hg
    (DE1_represents_add h _ _ (fun x => (dP x : ℝ)) (fun x => (dM x : ℝ))
      (hact dP hdP hiP) (hact dM hdM hiM))

/-- A density measure `ρ dx` on the carrier charges no set with polar image. -/
theorem DE1_densityMeasure_polar {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (ρ : (Fin n → ℝ) → NNReal)
    (hint : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {E : Set ↥(Problem.dirichlet.carrier Ω)} (hpol : IsPolar p (Subtype.val '' E)) :
    ((DE1_densityMeasure ρ hint : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
      Measure ↥(Problem.dirichlet.carrier Ω)) E = 0 := by
  have hm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have h0 : (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))) E = 0 := by
    rw [(MeasurableEmbedding.subtype_coe hm).comap_apply]
    exact DE1_volume_eq_zero_of_isPolar hpol
  exact withDensity_absolutelyContinuous _ _ h0

/-- The approximate datum `μd + ρP dx - ρM dx` of a diffuse `μd` is diffuse, so it has the
capacitary decomposition `(μd + ρP dx - ρM dx, 0, 0)` (used to apply the truncation energy and
finiteness estimate and the tail-to-product implication to the
approximate solutions). -/
theorem DE1_capDecomp_approx {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    (ρP ρM : (Fin n → ℝ) → NNReal)
    (hiP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ
      (μd + ((DE1_densityMeasure ρP hiP : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
        ((DE1_densityMeasure ρM hiM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
      (μd + ((DE1_densityMeasure ρP hiP : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
        ((DE1_densityMeasure ρM hiM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) 0 0 := by
  refine DE1_capDecomp_of_diffuse hp hΩ _ fun E hE hpol => ?_
  have hd0 : μd.variation E = 0 := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hdiff E hE hpol
  rw [SignedMeasure.totalVariation_eq_variation]
  refine le_antisymm ?_ bot_le
  calc _ ≤ ((μd + ((DE1_densityMeasure ρP hiP : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation +
        (((DE1_densityMeasure ρM hiM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation) E :=
        VectorMeasure.variation_sub_le _
    _ ≤ (μd.variation + (((DE1_densityMeasure ρP hiP :
          FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation +
        (((DE1_densityMeasure ρM hiM : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation) E := by
        rw [add_apply, add_apply, add_apply]
        gcongr
        exact VectorMeasure.variation_add_le _
    _ = 0 := by
        rw [add_apply, add_apply, Measure.variation_toSignedMeasure,
          Measure.variation_toSignedMeasure, hd0, DE1_densityMeasure_polar ρP hiP hpol,
          DE1_densityMeasure_polar ρM hiM hpol]
        simp

/-- The mass of the approximate datum: `|μd + ρP dx - ρM dx|(E) ≤ |μd|(E) + (ρP dx)(E) +
(ρM dx)(E)` (with `E = univ`, the uniform bound entering the truncation energy estimate). -/
theorem DE1_totalVariation_approx_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (P M : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) (E : Set ↥(Problem.dirichlet.carrier Ω)) :
    (μd + (P : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
        (M : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).totalVariation E ≤
      μd.totalVariation E + (P : Measure ↥(Problem.dirichlet.carrier Ω)) E +
        (M : Measure ↥(Problem.dirichlet.carrier Ω)) E := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
  calc _ ≤ ((μd + (P : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation +
        ((M : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation) E :=
        VectorMeasure.variation_sub_le _
    _ ≤ (μd.variation + ((P : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation +
        ((M : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).variation) E := by
        rw [add_apply, add_apply, add_apply]
        gcongr
        exact VectorMeasure.variation_add_le _
    _ = _ := by
        rw [add_apply, add_apply, Measure.variation_toSignedMeasure,
          Measure.variation_toSignedMeasure]

/-- The positive density of the `j`-th approximate datum: `ρ + (T_{j+1} f - f)⁺`. -/
@[expose] noncomputable def DE1_dP {n : ℕ} (ρ : (Fin n → ℝ) → NNReal) (f : (Fin n → ℝ) → ℝ)
    (j : ℕ) : (Fin n → ℝ) → NNReal :=
  fun x => ρ x + Real.toNNReal (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x)

/-- The negative density of the `j`-th approximate datum: `ρ + (T_{j+1} f - f)⁻`. -/
@[expose] noncomputable def DE1_dM {n : ℕ} (ρ : (Fin n → ℝ) → NNReal) (f : (Fin n → ℝ) → ℝ)
    (j : ℕ) : (Fin n → ℝ) → NNReal :=
  fun x => ρ x + Real.toNNReal (f x - trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x))

/-- `f + dP - dM = T_{j+1} f + ρP - ρM`. -/
theorem DE1_dP_sub_dM {n : ℕ} (ρP ρM : (Fin n → ℝ) → NNReal) (f : (Fin n → ℝ) → ℝ) (j : ℕ)
    (x : Fin n → ℝ) :
    f x + (DE1_dP ρP f j x : ℝ) - (DE1_dM ρM f j x : ℝ) =
      trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP x : ℝ) - (ρM x : ℝ) := by
  simp only [DE1_dP, DE1_dM, NNReal.coe_add, Real.coe_toNNReal']
  have h := max_zero_sub_max_neg_zero_eq_self
    (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x)
  rw [neg_sub] at h
  linarith

/-- The approximate densities are measurable. -/
theorem DE1_measurable_dP_dM {n : ℕ} {ρ : (Fin n → ℝ) → NNReal} {f : (Fin n → ℝ) → ℝ}
    (hρ : Measurable ρ) (hf : Measurable f) (j : ℕ) :
    Measurable (DE1_dP ρ f j) ∧ Measurable (DE1_dM ρ f j) := by
  have hT : Measurable fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) :=
    (continuous_trunc _ _).measurable.comp hf
  exact ⟨hρ.add (hT.sub hf).real_toNNReal, hρ.add (hf.sub hT).real_toNNReal⟩

/-- The approximate densities are in `L¹(Ω)`: `0 ≤ d ≤ ρ + 2|f|`. -/
theorem DE1_integrable_dP_dM {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ρ : (Fin n → ℝ) → NNReal} {f : (Fin n → ℝ) → ℝ} (hρm : Measurable ρ) (hfm : Measurable f)
    (hρ : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ)))) (j : ℕ) :
    Integrable (fun x => (DE1_dP ρ f j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => (DE1_dM ρ f j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨hP, hM⟩ := DE1_measurable_dP_dM hρm hfm j
  have hB : Integrable (fun x => (ρ x : ℝ) + 2 * ‖f x‖) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hρ.add (hf.norm.const_mul 2)
  have htr := fun x => (abs_trunc_le_both ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)).1
  refine ⟨hB.mono' hP.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_),
    hB.mono' hM.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)⟩
  · simp only [DE1_dP, NNReal.coe_add, Real.coe_toNNReal', Real.norm_eq_abs]
    have h0 : (0 : ℝ) ≤ ρ x := (ρ x).2
    have h1 := htr x
    have h2 := abs_le.1 h1
    have h3 := le_abs_self (f x)
    have h4 := neg_abs_le (f x)
    have h5 : max (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x) 0 ≤ 2 * |f x| :=
      max_le (by linarith [h2.1, h2.2]) (by linarith [abs_nonneg (f x)])
    have h6 := le_max_right (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x) 0
    exact abs_le.2 ⟨by linarith [abs_nonneg (f x)], by linarith⟩
  · simp only [DE1_dM, NNReal.coe_add, Real.coe_toNNReal', Real.norm_eq_abs]
    have h0 : (0 : ℝ) ≤ ρ x := (ρ x).2
    have h1 := htr x
    have h2 := abs_le.1 h1
    have h3 := le_abs_self (f x)
    have h4 := neg_abs_le (f x)
    have h5 : max (f x - trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)) 0 ≤ 2 * |f x| :=
      max_le (by linarith [h2.1, h2.2]) (by linarith [abs_nonneg (f x)])
    have h6 := le_max_right (f x - trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)) 0
    exact abs_le.2 ⟨by linarith [abs_nonneg (f x)], by linarith⟩

/-- Steps 2–3 for one index `j`: with `μd = f - div g` diffuse (`f` measurable), bounded
measurable densities `ρP, ρM ∈ L¹(Ω)` and a Poincaré bound, the energy solution of
`-div a(x, Dw) = (T_{j+1} f + ρP - ρM) - div g` is a tail solution of the approximate datum
`ν_j = μd + dP_j dx - dM_j dx` (`dP_j = ρP + (T_{j+1} f - f)⁺`, `dM_j = ρM + (T_{j+1} f - f)⁻`),
and `(ν_j, ν_j, 0, 0)` is a capacitary decomposition. -/
theorem DE1_exists_approxSolution_trunc {n : ℕ} {hn : 2 ≤ n}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.totalVariation E = 0)
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)} (hfm : Measurable f)
    (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (ρP ρM : (Fin n → ℝ) → NNReal) (hρPm : Measurable ρP) (hρMm : Measurable ρM)
    (hiP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {CP CM : ℝ} (hbP : ∀ x, (ρP x : ℝ) ≤ CP) (hbM : ∀ x, (ρM x : ℝ) ≤ CM) (j : ℕ) :
    ∃ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p ∧
      (∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)),
            (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP x : ℝ) - (ρM x : ℝ)) *
              z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) ∧
      ∃ U : (Fin n → ℝ) → EReal,
      IsTail hn Ω hΩ p hp a
        (μd + ((DE1_densityMeasure (DE1_dP ρP f j) (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          ((DE1_densityMeasure (DE1_dM ρM f j) (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
        0 0 (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) U ∧
      IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ
        (μd + ((DE1_densityMeasure (DE1_dP ρP f j) (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          ((DE1_densityMeasure (DE1_dM ρM f j) (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure)
        (μd + ((DE1_densityMeasure (DE1_dP ρP f j) (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
          ((DE1_densityMeasure (DE1_dM ρM f j) (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 :
            FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
            Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) 0 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hT : Measurable fun x => trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) :=
    (continuous_trunc _ _).measurable.comp hfm
  have e : (fun x => f x + (DE1_dP ρP f j x : ℝ) - (DE1_dM ρM f j x : ℝ)) = fun x =>
      trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP x : ℝ) - (ρM x : ℝ) :=
    funext (DE1_dP_sub_dM ρP ρM f j)
  have hfp : MemLp (fun x => f x + (DE1_dP ρP f j x : ℝ) - (DE1_dM ρM f j x : ℝ))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    rw [e]
    refine (memLp_top_of_bound ((hT.add hρPm.coe_nnreal_real).sub
      hρMm.coe_nnreal_real).aestronglyMeasurable ((j : ℝ) + 1 + CP + CM)
      (Eventually.of_forall fun x => ?_)).mono_exponent le_top
    have h1 := abs_le.1 (abs_trunc_le_both ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)).2
    have h2 : (0 : ℝ) ≤ ρP x := (ρP x).2
    have h3 : (0 : ℝ) ≤ ρM x := (ρM x).2
    have h4 := hbP x
    have h5 := hbM x
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply, Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨w, hw, heq, U, hU⟩ := DE1_exists_approxSolution_density (hn := hn) hΩ hp hpn ha hν hΛ
    hk₀ hfield hf hg h (DE1_dP ρP f j) (DE1_dM ρM f j)
    (DE1_measurable_dP_dM hρPm hfm j).1 (DE1_measurable_dP_dM hρMm hfm j).2
    (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 hfp
  refine ⟨w, hw, fun z hz => ?_, U, hU, DE1_capDecomp_approx hp hΩ hdiff _ _ _ _⟩
  obtain ⟨h1, h2⟩ := heq z hz
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [DE1_dP_sub_dM ρP ρM f j x]

/-- Step 1 with a measurable `f`: the diffuse measure representation `μd = f - div g` holds with
`f` replaced
by a measurable version (the identity only sees `f` through integrals on `Ω`). -/
theorem DE1_representsLoad_measurable {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm) :
    ∃ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ)), Measurable f ∧
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  obtain ⟨f, g, hf, hg, h⟩ := DE1_representsLoad hn Ω hΩ p hp μ μd μp μm hd
  have hae := hf.aestronglyMeasurable.ae_eq_mk
  refine ⟨hf.aestronglyMeasurable.mk f, g, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hf.congr hae, hg, fun φ hφ hc hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h φ hφ hc hs
  have e : (fun x => f x * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => hf.aestronglyMeasurable.mk f x * φ x := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact ⟨h1, h2.congr e, h3, by rw [h4, integral_congr_ae e]⟩

/-- The total mass of the density measure `ρ dx` on the carrier is `∫_Ω ρ`. -/
theorem DE1_densityMeasure_univ {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (ρ : (Fin n → ℝ) → NNReal)
    (hint : Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ((DE1_densityMeasure ρ hint : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
      Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ =
      ENNReal.ofReal (∫ x in (Ω : Set (Fin n → ℝ)), (ρ x : ℝ)) := by
  have hm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  change ((volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensity
    (fun x => (ρ (x : Fin n → ℝ) : ENNReal))) Set.univ = _
  have e : volume.restrict (Ω : Set (Fin n → ℝ)) =
      (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).map
        Subtype.val := (map_comap_subtype_coe hm volume).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (ρ x).2), e,
    (MeasurableEmbedding.subtype_coe hm).lintegral_map]
  simp

/-- Pointwise bound of the approximate densities: `dP_j, dM_j ≤ ρ + 2|f|`. -/
theorem DE1_dP_dM_le {n : ℕ} (ρ : (Fin n → ℝ) → NNReal) (f : (Fin n → ℝ) → ℝ) (j : ℕ)
    (x : Fin n → ℝ) :
    (DE1_dP ρ f j x : ℝ) ≤ ρ x + 2 * |f x| ∧ (DE1_dM ρ f j x : ℝ) ≤ ρ x + 2 * |f x| := by
  simp only [DE1_dP, DE1_dM, NNReal.coe_add, Real.coe_toNNReal']
  have h2 := abs_le.1 (abs_trunc_le_both ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x)).1
  have h3 := le_abs_self (f x)
  have h4 := neg_abs_le (f x)
  have h0 := abs_nonneg (f x)
  exact ⟨by linarith [max_le (show trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) - f x ≤
      2 * |f x| by linarith [h2.2]) (show (0 : ℝ) ≤ 2 * |f x| by linarith)],
    by linarith [max_le (show f x - trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) ≤
      2 * |f x| by linarith [h2.1]) (show (0 : ℝ) ≤ 2 * |f x| by linarith)]⟩

/-- Uniform mass of the approximate data: `|ν_j|(X) ≤ |μd|(X) + (∫ ρP + 2∫|f|) + (∫ ρM + 2∫|f|)`,
independent of `j` (the constant of the truncation energy estimate for the approximants). -/
theorem DE1_mass_approx_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) {f : (Fin n → ℝ) → ℝ}
    (hfm : Measurable f) (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ρP ρM : (Fin n → ℝ) → NNReal) (hρPm : Measurable ρP) (hρMm : Measurable ρM)
    (hiP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))) (j : ℕ) :
    (μd + ((DE1_densityMeasure (DE1_dP ρP f j) (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 :
          FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
        ((DE1_densityMeasure (DE1_dM ρM f j) (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 :
          FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).totalVariation Set.univ ≤
      μd.totalVariation Set.univ +
        ENNReal.ofReal ((∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ)) +
          2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|) +
        ENNReal.ofReal ((∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ)) +
          2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|) := by
  refine (DE1_totalVariation_approx_le _ _ _ _).trans ?_
  rw [DE1_densityMeasure_univ, DE1_densityMeasure_univ]
  have hB : ∀ ρ : (Fin n → ℝ) → NNReal,
      Integrable (fun x => (ρ x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))) →
      Integrable (fun x => (ρ x : ℝ) + 2 * |f x|) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun ρ hρ => hρ.add (hf.abs.const_mul 2)
  have hP : (∫ x in (Ω : Set (Fin n → ℝ)), (DE1_dP ρP f j x : ℝ)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ)) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x| := by
    rw [← integral_const_mul, ← integral_add hiP (hf.abs.const_mul 2)]
    exact integral_mono (DE1_integrable_dP_dM hρPm hfm hiP hf j).1 (hB ρP hiP)
      fun x => (DE1_dP_dM_le ρP f j x).1
  have hM : (∫ x in (Ω : Set (Fin n → ℝ)), (DE1_dM ρM f j x : ℝ)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ)) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x| := by
    rw [← integral_const_mul, ← integral_add hiM (hf.abs.const_mul 2)]
    exact integral_mono (DE1_integrable_dP_dM hρMm hfm hiM hf j).2 (hB ρM hiM)
      fun x => (DE1_dP_dM_le ρM f j x).2
  gcongr

end PLaplace.DMOP

end
