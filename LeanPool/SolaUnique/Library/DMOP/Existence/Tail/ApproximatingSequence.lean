/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Energy
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# The approximating sequence

Ball averages approximate the singular measures narrowly. The associated
energy solutions have a common bound on the energies of their truncations.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

section

open Metric

variable {n : ℕ}

/-- The ball average of a measure `m` on `ℝⁿ` at radius `δ`: `ρ(x) = m(B(x, δ)) / |B(0, δ)|`. -/
@[expose] noncomputable def DE1_ballDensity (m : Measure (Fin n → ℝ)) (δ : ℝ) (x : Fin n → ℝ) :
    NNReal :=
  (m (ball x δ) / volume (ball (0 : Fin n → ℝ) δ)).toNNReal

/-- The pairs at distance `< δ` form a measurable set. -/
theorem DE1_measurableSet_dist_lt (δ : ℝ) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.2 q.1 < δ} :=
  (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet

/-- The ball average is measurable. -/
theorem DE1_measurable_ballDensity (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] (δ : ℝ) :
    Measurable (DE1_ballDensity m δ) := by
  have h := measurable_measure_prodMk_left (ν := m) (DE1_measurableSet_dist_lt (n := n) δ)
  exact (h.div_const _).ennreal_toNNReal

/-- The real value of the ball average. -/
theorem DE1_ballDensity_coe (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] (δ : ℝ)
    (x : Fin n → ℝ) :
    (DE1_ballDensity m δ x : ℝ) = m.real (ball x δ) / volume.real (ball (0 : Fin n → ℝ) δ) := by
  rw [DE1_ballDensity, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div, measureReal_def,
    measureReal_def]

/-- The ball average is bounded by `m(ℝⁿ) / |B(0, δ)|`. -/
theorem DE1_ballDensity_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] (δ : ℝ)
    (x : Fin n → ℝ) :
    (DE1_ballDensity m δ x : ℝ) ≤ m.real Set.univ / volume.real (ball (0 : Fin n → ℝ) δ) := by
  rw [DE1_ballDensity_coe]
  exact div_le_div_of_nonneg_right (measureReal_mono (Set.subset_univ _)) measureReal_nonneg

/-- The ball average has total mass `m(ℝⁿ)` (Tonelli). -/
theorem DE1_lintegral_ballDensity (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] {δ : ℝ}
    (hδ : 0 < δ) : ∫⁻ x, (DE1_ballDensity m δ x : ENNReal) = m Set.univ := by
  set C := volume (ball (0 : Fin n → ℝ) δ) with hC
  have hC0 : C ≠ 0 := (measure_ball_pos volume 0 hδ).ne'
  have hCt : C ≠ ⊤ := measure_ball_lt_top.ne
  have hS := DE1_measurableSet_dist_lt (n := n) δ
  have e1 : ∀ x, (DE1_ballDensity m δ x : ENNReal) = m (ball x δ) / C := fun x =>
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) hC0)
  have e2 : ∫⁻ x, m (ball x δ) = ∫⁻ _y, C ∂m := by
    have h1 := Measure.prod_apply (μ := (volume : Measure (Fin n → ℝ))) (ν := m) hS
    have h2 := Measure.prod_apply_symm (μ := (volume : Measure (Fin n → ℝ))) (ν := m) hS
    calc ∫⁻ x, m (ball x δ) = (volume.prod m) {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.2 q.1 < δ} :=
          h1.symm
      _ = _ := by
          rw [h2]
          refine lintegral_congr fun y => ?_
          have e : (fun x => (x, y)) ⁻¹' {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.2 q.1 < δ} =
              ball y δ := by
            ext x
            simp [dist_comm]
          rw [e, hC, Measure.addHaar_ball_center]
  simp_rw [e1, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hC0), e2, lintegral_const, ← mul_assoc,
    ENNReal.inv_mul_cancel hC0 hCt, one_mul]

/-- The ball average is integrable with integral `m(ℝⁿ)`. -/
theorem DE1_integral_ballDensity (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] {δ : ℝ}
    (hδ : 0 < δ) :
    Integrable (fun x => (DE1_ballDensity m δ x : ℝ)) ∧
      ∫ x, (DE1_ballDensity m δ x : ℝ) = m.real Set.univ := by
  have hl := DE1_lintegral_ballDensity m hδ
  have hm := DE1_measurable_ballDensity m δ
  have hi : Integrable (fun x => (DE1_ballDensity m δ x : ℝ)) := by
    have h := integrable_toReal_of_lintegral_ne_top hm.coe_nnreal_ennreal.aemeasurable
      (by rw [hl]; exact measure_ne_top _ _)
    simpa only [ENNReal.coe_toReal] using h
  refine ⟨hi, ?_⟩
  have h := lintegral_coe_eq_integral (DE1_ballDensity m δ) hi
  rw [hl] at h
  rw [measureReal_def, h]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun x => (DE1_ballDensity m δ x).2)).symm

/-- Averaging over balls of radius `δ` moves the action on a continuous compactly supported `ψ` by
at most `η m(ℝⁿ)` when `ψ` oscillates by at most `η` at distance `< δ` (Fubini). -/
theorem DE1_ballDensity_integral_sub (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] {δ η : ℝ}
    (hδ : 0 < δ) {ψ : (Fin n → ℝ) → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hη : ∀ x y, dist x y < δ → |ψ x - ψ y| ≤ η) :
    |(∫ x, (DE1_ballDensity m δ x : ℝ) * ψ x) - ∫ x, ψ x ∂m| ≤ η * m.real Set.univ := by
  set c := volume.real (ball (0 : Fin n → ℝ) δ) with hc
  have hc0 : 0 < c := by
    rw [hc, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  classical
  obtain ⟨K, hK⟩ : ∃ K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      ∀ x y, K x y = (ball y δ).indicator (1 : (Fin n → ℝ) → ℝ) x := ⟨_, fun _ _ => rfl⟩
  have hKc : ∀ x y, K x y = (ball x δ).indicator (1 : (Fin n → ℝ) → ℝ) y := by
    intro x y
    rw [hK]
    by_cases h : dist x y < δ
    · rw [Set.indicator_of_mem (mem_ball.2 h), Set.indicator_of_mem (mem_ball_comm.1 (mem_ball.2
        h))]
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (mem_ball.1 h')),
        Set.indicator_of_notMem (fun h' => h (mem_ball.1 (mem_ball_comm.1 h')))]
  have hK01 : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1 := by
    intro x y
    rw [hK]
    by_cases h : x ∈ ball y δ
    · rw [Set.indicator_of_mem h]
      norm_num
    · rw [Set.indicator_of_notMem h]
      norm_num
  have hKm : Measurable (Function.uncurry K) := by
    have e : Function.uncurry K =
        {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.1 q.2 < δ}.indicator
          (1 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) := by
      funext q
      change K q.1 q.2 = _
      rw [hK]
      by_cases h : dist q.1 q.2 < δ
      · rw [Set.indicator_of_mem (mem_ball.2 h), Set.indicator_of_mem
          (show q ∈ {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.1 q.2 < δ} from h)]
        rfl
      · rw [Set.indicator_of_notMem (fun h' => h (mem_ball.1 h')), Set.indicator_of_notMem
          (show q ∉ {q : (Fin n → ℝ) × (Fin n → ℝ) | dist q.1 q.2 < δ} from h)]
    rw [e]
    exact measurable_const.indicator
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  obtain ⟨B, hB⟩ := hψc.bounded_above_of_compact_support hψs
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
  have hψm : Integrable ψ m := Integrable.of_bound hψc.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have hKx : ∀ x, ∫ y, K x y ∂m = m.real (ball x δ) := fun x => by
    rw [show (fun y => K x y) = (ball x δ).indicator 1 from funext (hKc x)]
    exact integral_indicator_one measurableSet_ball
  have hKy : ∀ y, Integrable (fun x => K x y) ∧ ∫ x, K x y = c := fun y => by
    rw [show (fun x => K x y) = (ball y δ).indicator 1 from funext fun x => hK x y]
    refine ⟨(integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne), ?_⟩
    rw [integral_indicator_one measurableSet_ball, hc, measureReal_def, measureReal_def,
      Measure.addHaar_ball_center]
  set F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => ψ x * K x y with hF_def
  have hF : Integrable (Function.uncurry F) (volume.prod m) := by
    refine (hψi.norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_ (Eventually.of_forall fun q
        => ?_)
    · exact ((hψc.measurable.comp measurable_fst).mul hKm).aestronglyMeasurable
    · simp only [Function.uncurry, hF_def, norm_mul, mul_one]
      have h := hK01 q.1 q.2
      rw [Real.norm_of_nonneg h.1]
      exact mul_le_of_le_one_right (norm_nonneg _) h.2
  have hL : ∫ x, (DE1_ballDensity m δ x : ℝ) * ψ x = ∫ y, (∫ x, F x y) / c ∂m := by
    rw [integral_div, ← integral_integral_swap hF, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF_def]
    rw [integral_const_mul, hKx, DE1_ballDensity_coe]
    ring
  have hG : Integrable (fun y => ∫ x, F x y) m := hF.integral_prod_right
  have key : |(∫ x, (DE1_ballDensity m δ x : ℝ) * ψ x) - ∫ x, ψ x ∂m| =
      ‖∫ y, ((∫ x, F x y) / c - ψ y) ∂m‖ := by
    rw [integral_sub (hG.div_const c) hψm, ← hL, Real.norm_eq_abs]
  rw [key]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)).trans le_rfl
  have hFy : Integrable (fun x => F x y) := by
    refine hψi.norm.mono' (hψc.aestronglyMeasurable.mul
      (hKm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    simp only [hF_def, norm_mul]
    have h := hK01 x y
    rw [Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_right (norm_nonneg _) h.2
  have e : (∫ x, F x y) / c - ψ y = (∫ x, (ψ x - ψ y) * K x y) / c := by
    have h1 : ∫ x, (ψ x - ψ y) * K x y = (∫ x, F x y) - ψ y * c := by
      simp_rw [sub_mul]
      rw [integral_sub hFy ((hKy y).1.const_mul (ψ y)), integral_const_mul, (hKy y).2]
    rw [h1, sub_div, mul_div_assoc, div_self hc0.ne', mul_one]
  have hb : ‖∫ x, (ψ x - ψ y) * K x y‖ ≤ η * c := by
    rw [← (hKy y).2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hKy y).1.const_mul η) (Eventually.of_forall fun x => ?_)
    rw [hK]
    by_cases hx : x ∈ ball y δ
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, mul_one, Real.norm_eq_abs]
      exact hη x y (mem_ball.1 hx)
    · rw [Set.indicator_of_notMem hx]
      simp
  rw [e, norm_div, Real.norm_of_nonneg hc0.le, div_le_iff₀ hc0]
  exact hb

/-- The ball average at radius `δ` of a measure carried by `{y : δ < dist(y, ℝⁿ \ Ω)}` vanishes
off `Ω`. -/
theorem DE1_ballDensity_eq_zero (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    {Ω : Set (Fin n → ℝ)} (δ : ℝ) {x : Fin n → ℝ} (hx : x ∉ Ω) :
    DE1_ballDensity (m.restrict {y | ENNReal.ofReal δ < infEDist y Ωᶜ}) δ x = 0 := by
  have h : (m.restrict {y | ENNReal.ofReal δ < infEDist y Ωᶜ}) (ball x δ) = 0 := by
    rw [Measure.restrict_apply measurableSet_ball]
    convert measure_empty (μ := m)
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    have hyb : dist y x < δ := mem_ball.1 hy.1
    have hyE : ENNReal.ofReal δ < infEDist y Ωᶜ := hy.2
    have h1 : infEDist y Ωᶜ ≤ edist y x := infEDist_le_edist_of_mem hx
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (dist y x) < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hyb)).2 hyb
    exact absurd (hyE.trans_le h1) (not_lt.2 h2.le)
  rw [DE1_ballDensity, h, ENNReal.zero_div, ENNReal.toNNReal_zero]

/-- Rest of step 2 of the route: every finite measure `μ₀` on the carrier `Ω` is the narrow limit
of measures `ρ_j dx` with bounded measurable densities `ρ_j ≥ 0` and `∫_Ω ρ_j ≤ μ₀(Ω)`. Here `ρ_j`
is the ball average at radius `δ_j = 1/(j+1)` of `μ₀` restricted to `{x : δ_j < dist(x, ℝⁿ \ Ω)}`;
Vague convergence together with convergence of the masses yields narrow convergence. -/
theorem DE1_exists_density_approx {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ0 : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
    ∃ (ρ : ℕ → (Fin n → ℝ) → NNReal)
      (hi : ∀ j, Integrable (fun x => (ρ j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ)))),
      (∀ j, Measurable (ρ j)) ∧ (∀ j, ∃ C : ℝ, ∀ x, (ρ j x : ℝ) ≤ C) ∧
      (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) ≤ (μ0.mass : ℝ)) ∧
      Tendsto (fun j => DE1_densityMeasure (ρ j) (hi j)) atTop (𝓝 μ0) := by
  classical
  have hΩo : IsOpen (Problem.dirichlet.carrier Ω) := Ω.isOpen
  have hΩm : MeasurableSet (Problem.dirichlet.carrier Ω) := hΩo.measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ)) :=
    MeasurableEmbedding.subtype_coe hΩm
  set m : Measure (Fin n → ℝ) :=
    (μ0 : Measure ↥(Problem.dirichlet.carrier Ω)).map Subtype.val with hm
  have : IsFiniteMeasure m := by rw [hm]; infer_instance
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j => by positivity
  set E : ℕ → Set (Fin n → ℝ) := fun j =>
    {y | ENNReal.ofReal (δ j) < infEDist y (Ω : Set (Fin n → ℝ))ᶜ} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_lt measurable_const continuous_infEDist.measurable
  have hδmono : ∀ j k, j ≤ k → δ k ≤ δ j := by
    intro j k hjk
    have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hEmono : Monotone E := by
    intro j k hjk y hy
    change ENNReal.ofReal (δ k) < _
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hδmono j k hjk)) hy
  have hEU : ∀ x ∈ (Ω : Set (Fin n → ℝ)), ∃ j, x ∈ E j := by
    intro x hx
    have hpos : 0 < infEDist x (Ω : Set (Fin n → ℝ))ᶜ := by
      rw [infEDist_pos_iff_notMem_closure, Ω.isOpen.isClosed_compl.closure_eq]
      exact fun h => h hx
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.1 hr0)
    refine ⟨j, ?_⟩
    change ENNReal.ofReal (δ j) < _
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hj.le) hr
  have hmΩc : m (Ω : Set (Fin n → ℝ))ᶜ = 0 := by
    rw [hm, Measure.map_apply measurable_subtype_coe
      (show MeasurableSet (Ω : Set (Fin n → ℝ))ᶜ from hΩm.compl)]
    convert measure_empty (μ := (μ0 : Measure ↥(Problem.dirichlet.carrier Ω)))
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hx x.2
  have hmU : m (⋃ j, E j) = m Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    calc m Set.univ ≤ m ((⋃ j, E j) ∪ (Ω : Set (Fin n → ℝ))ᶜ) := by
          refine measure_mono fun x _ => ?_
          by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
          · exact Or.inl (Set.mem_iUnion.2 (hEU x hx))
          · exact Or.inr hx
      _ ≤ m (⋃ j, E j) + m (Ω : Set (Fin n → ℝ))ᶜ := measure_union_le _ _
      _ = m (⋃ j, E j) := by rw [hmΩc, add_zero]
  have hmE : Tendsto (fun j => m.real (E j)) atTop (𝓝 (m.real Set.univ)) := by
    have h := tendsto_measure_iUnion_atTop (μ := m) hEmono
    rw [hmU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top m Set.univ)).comp h
  have hmass : m.real Set.univ = (μ0.mass : ℝ) := by
    rw [measureReal_def, hm, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  set ρ : ℕ → (Fin n → ℝ) → NNReal := fun j => DE1_ballDensity (m.restrict (E j)) (δ j) with hρ
  have hρ0 : ∀ j x, x ∉ (Ω : Set (Fin n → ℝ)) → ρ j x = 0 := fun j x hx =>
    DE1_ballDensity_eq_zero m (δ j) hx
  have hint : ∀ j, Integrable (fun x => (ρ j x : ℝ)) ∧ ∫ x, (ρ j x : ℝ) = m.real (E j) := by
    intro j
    have h := DE1_integral_ballDensity (m.restrict (E j)) (hδ0 j)
    rw [measureReal_restrict_apply_univ] at h
    exact h
  have hiΩ : ∀ j, Integrable (fun x => (ρ j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun j => (hint j).1.restrict
  have hIΩ : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρ j x : ℝ) = m.real (E j) := fun j => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hρ0 j x hx, NNReal.coe_zero]]
    exact (hint j).2
  refine ⟨ρ, hiΩ, fun j => DE1_measurable_ballDensity _ _,
    fun j => ⟨_, DE1_ballDensity_le _ _⟩, fun j => ?_, ?_⟩
  · rw [hIΩ, ← hmass]
    exact measureReal_mono (Set.subset_univ _)
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) := hΩo.locallyCompactSpace
  refine Radon.narrow_of_vague_mass (fun φ => ?_) ?_
  · -- vague convergence: test against `φ ∈ C_c(Ω)`, extended by zero to `ψ ∈ C_c(ℝⁿ)`
    set ψ : (Fin n → ℝ) → ℝ := Function.extend Subtype.val (⇑φ) 0 with hψ
    have hψc : Continuous ψ :=
      HasCompactSupport.continuous_extend_zero hΩo φ.continuous φ.hasCompactSupport
    have hψs : HasCompactSupport ψ := φ.hasCompactSupport.extend_zero continuous_subtype_val
    have hψv : ∀ x : ↥(Problem.dirichlet.carrier Ω), ψ x = φ x := fun x =>
      Subtype.val_injective.extend_apply _ _ x
    have hψ0 : ∀ y, y ∉ (Ω : Set (Fin n → ℝ)) → ψ y = 0 := fun y hy => by
      rw [hψ, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hy (ha ▸ a.2)]
      rfl
    obtain ⟨B, hB⟩ := hψc.bounded_above_of_compact_support hψs
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hψm : Integrable ψ m :=
      Integrable.of_bound hψc.aestronglyMeasurable B (Eventually.of_forall hB)
    have hL : ∀ j, ∫ x, φ x ∂(DE1_densityMeasure (ρ j) (hiΩ j) :
        Measure ↥(Problem.dirichlet.carrier Ω)) = ∫ x, (ρ j x : ℝ) * ψ x := fun j => by
      have h := DE1_integral_density (Ω := Ω) (ρ j) (DE1_measurable_ballDensity _ _) ψ
      simp_rw [hψv] at h
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ0 x hx, mul_zero]] at h
      exact h
    have hR : ∫ x, φ x ∂(μ0 : Measure ↥(Problem.dirichlet.carrier Ω)) = ∫ y, ψ y ∂m := by
      rw [hm, hemb.integral_map]
      simp_rw [hψv]
    rw [show (fun j => ∫ x, φ x ∂(DE1_densityMeasure (ρ j) (hiΩ j) :
        Measure ↥(Problem.dirichlet.carrier Ω))) = fun j => ∫ x, (ρ j x : ℝ) * ψ x from
      funext hL, hR, Metric.tendsto_atTop]
    intro ε hε
    set M := m.real Set.univ with hM
    have hM0 : 0 ≤ M := measureReal_nonneg
    obtain ⟨δ0, hδ0pos, hδ0u⟩ := Metric.uniformContinuous_iff.1
      (hψs.uniformContinuous_of_continuous hψc) (ε / (2 * (M + 1))) (by positivity)
    obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hδ0pos
    have hconv : Tendsto (fun j => B * (M - m.real (E j))) atTop (𝓝 0) := by
      have h := (hmE.const_sub M).const_mul B
      rw [sub_self, mul_zero] at h
      exact h
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hconv.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨max N1 N2, fun j hj => ?_⟩
    have hj1 : δ j < δ0 := lt_of_le_of_lt (hδmono N1 j (le_of_max_le_left hj)) hN1
    have h1 := DE1_ballDensity_integral_sub (m.restrict (E j)) (hδ0 j)
      (η := ε / (2 * (M + 1))) hψc hψs fun x y hxy => by
        rw [← Real.dist_eq]
        exact (hδ0u (hxy.trans hj1)).le
    rw [measureReal_restrict_apply_univ] at h1
    have hsplit := integral_add_compl (hEm j) hψm
    have h2 : ‖∫ x in (E j)ᶜ, ψ x ∂m‖ ≤ B * (M - m.real (E j)) := by
      rw [← measureReal_compl (hEm j)]
      exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ => hB x
    have hmEj : m.real (E j) ≤ M := measureReal_mono (Set.subset_univ _)
    have h3 : ε / (2 * (M + 1)) * m.real (E j) < ε / 2 := by
      calc ε / (2 * (M + 1)) * m.real (E j) ≤ ε / (2 * (M + 1)) * M :=
            mul_le_mul_of_nonneg_left hmEj (by positivity)
        _ < ε / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have h4 := hN2 j (le_of_max_le_right hj)
    have e : (∫ x, (ρ j x : ℝ) * ψ x) - ∫ x, ψ x ∂m =
        ((∫ x, (ρ j x : ℝ) * ψ x) - ∫ x in E j, ψ x ∂m) - ∫ x in (E j)ᶜ, ψ x ∂m := by
      rw [← hsplit]
      ring
    rw [Real.dist_eq, e]
    have h5 := abs_sub ((∫ x, (ρ j x : ℝ) * ψ x) - ∫ x in E j, ψ x ∂m) (∫ x in (E j)ᶜ, ψ x ∂m)
    rw [Real.norm_eq_abs] at h2
    linarith
  · -- convergence of the masses
    have e1 : ∀ j, ((DE1_densityMeasure (ρ j) (hiΩ j)).mass : ENNReal) =
        ENNReal.ofReal (m.real (E j)) := fun j => by
      rw [FiniteMeasure.ennreal_mass, DE1_densityMeasure_univ, hIΩ]
    have e2 : (μ0.mass : ENNReal) = ENNReal.ofReal (m.real Set.univ) := by
      rw [hmass, ENNReal.ofReal_coe_nnreal]
    refine ENNReal.tendsto_coe.1 ?_
    rw [show (fun j => ((DE1_densityMeasure (ρ j) (hiΩ j)).mass : ENNReal)) =
      fun j => ENNReal.ofReal (m.real (E j)) from funext e1, e2]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hmE

end

open scoped ContDiff

/-- Steps 1–3 assembled, with the energy estimate of step 4: the diffuse data `μd = f - div g`
(`f` measurable), bounded densities `ρP_j, ρM_j` converging narrowly to `μp, μm` with masses at
most `μp(Ω), μm(Ω)` (`DE1_exists_density_approx`), and energy solutions `w_j ∈ W^{1,p}_0(Ω)` of
`-div a(x, Dw_j) = (T_{j+1} f + ρP_j - ρM_j) - div g`, whose truncations satisfy
`‖D T_k w_j‖ₚ^p ≤ C k` uniformly in `j` (the truncation energy and finiteness estimate applied to
the approximate data, whose masses are
bounded by `DE1_mass_approx_le`). -/
theorem DE1_exists_approxSeq {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm) :
    ∃ (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
      (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
      (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (w : ℕ → SobolevSpace Ω p),
      Measurable f ∧ Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
        Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
          (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1))) ∧
      (∀ j, Measurable (ρP j) ∧ Measurable (ρM j)) ∧
      (∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C) ∧
      (∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ)) ∧
      Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp) ∧
      Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm) ∧
      (∀ j, w j ∈ zeroTraceSubspace Ω p) ∧
      (∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
          (∫ x in (Ω : Set (Fin n → ℝ)),
            (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
              z.value x) +
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x))) ∧
      ∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
        v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => trunc k hk ((w j).value x)) ∧
        ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
        ‖v.grad‖ ^ p ≤ C * k := by
  obtain ⟨f, g, hfm, hf, hg, h⟩ := DE1_representsLoad_measurable hn Ω hΩ p hp μ μd μp μm hd
  obtain ⟨ρP, hiP, hPm, hPb, hPmass, hPlim⟩ := DE1_exists_density_approx μp
  obtain ⟨ρM, hiM, hMm, hMb, hMmass, hMlim⟩ := DE1_exists_density_approx μm
  choose CP hCP using hPb
  choose CM hCM using hMb
  have hsol := fun j => DE1_exists_approxSolution_trunc (hn := hn) hΩ hp hpn ha hν hΛ hk₀ hfield
    hd.2.1 hfm hf hg h (ρP j) (ρM j) (hPm j) (hMm j) (hiP j) (hiM j) (hCP j) (hCM j) j
  choose w hw heq U hT hdec using hsol
  -- the uniform mass bound of the approximate data
  set M0 : ℝ := (μd.totalVariation Set.univ +
    ENNReal.ofReal ((μp.mass : ℝ) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|) +
    ENNReal.ofReal ((μm.mass : ℝ) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|)).toReal with hM0
  have hM0top : μd.totalVariation Set.univ +
      ENNReal.ofReal ((μp.mass : ℝ) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|) +
      ENNReal.ofReal ((μm.mass : ℝ) + 2 * ∫ x in (Ω : Set (Fin n → ℝ)), |f x|) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩,
      ENNReal.ofReal_ne_top⟩
  refine ⟨f, g, ρP, ρM, hiP, hiM, w, hfm, hf, hg, h, fun j => ⟨hPm j, hMm j⟩,
    fun j => ⟨max (CP j) (CM j), fun x => ⟨(hCP j x).trans (le_max_left _ _),
      (hCM j x).trans (le_max_right _ _)⟩⟩, fun j => ⟨hPmass j, hMmass j⟩, hPlim, hMlim, hw, heq,
    M0 / ν, fun j k hk => ?_⟩
  obtain ⟨T, -, hTk⟩ := continuous_truncW (Ω := Ω) (r := p) k hk
  have hv := truncW_mem_zero k hk (hw j) (hTk (w j))
  refine ⟨T (w j), hv, (hTk (w j)).1, (hTk (w j)).2, ?_⟩
  have hE := (energy_and_qe_finite_of_isTail hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield _ _ 0 0
    (hdec j) (hT j)).1 k hk (T (w j)) hv (hTk (w j)).1
  have hmass := DE1_mass_approx_le μd hfm hf (ρP j) (ρM j) (hPm j) (hMm j) (hiP j) (hiM j) j
  have hmass' : (μd + ((DE1_densityMeasure (DE1_dP (ρP j) f j)
        (DE1_integrable_dP_dM (hPm j) hfm (hiP j) hf j).1 :
        FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
        Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure -
      ((DE1_densityMeasure (DE1_dM (ρM j) f j) (DE1_integrable_dP_dM (hMm j) hfm (hiM j) hf j).2 :
        FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
        Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure).totalVariation.real Set.univ ≤
      M0 := by
    rw [measureReal_def, hM0]
    refine ENNReal.toReal_mono hM0top (hmass.trans ?_)
    gcongr
    · exact hPmass j
    · exact hMmass j
  have hgrad : ‖(T (w j)).grad‖ ^ p =
      ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp ((T (w j)).grad x)) ^ p := by
    rw [← integral_Lp_norm_rpow]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_ofLp_eq_len]
  rw [hgrad, div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm]
  exact hE.trans (by rw [mul_comm M0 k]; exact mul_le_mul_of_nonneg_left hmass' hk.le)

end PLaplace.DMOP

end
