/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedGridWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmClockPermutation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSymmetries

/-! # Airy ordered grid time symmetries -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PathLaws.DL

-- This is the finite-grid derivation's substitution of stationary heights by
-- their parabolically shifted values in DOV line 663. The resulting symmetry
-- is used later for the passage readout in DOV `L:reverseW`.
private theorem parabolic_fiber_measurePreserving {d : ℕ} (y : Fin d → ℝ) :
    MeasurePreserving (fun p : Fin d × ℝ => (p.1, p.2 + (y p.1)^2))
      (Measure.count.prod volume) (Measure.count.prod volume) := by
  exact (MeasurePreserving.id (Measure.count : Measure (Fin d))).skew_product (by fun_prop)
    (Eventually.of_forall fun i => map_add_right_eq_self volume ((y i)^2))

-- Apply the fiber transport coordinatewise to a Fredholm coefficient.
private theorem parabolic_tuple_integral {d m : ℕ} (y : Fin d → ℝ)
    (F : (Fin m → Fin d × ℝ) → ℝ) :
    (∫ v : Fin m → Fin d × ℝ,
      F (fun i => ((v i).1, (v i).2 + (y (v i).1)^2))
      ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) =
    ∫ v : Fin m → Fin d × ℝ, F v
      ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
  let T : Fin d × ℝ ≃ᵐ Fin d × ℝ :=
    { toFun := fun p => (p.1, p.2 + (y p.1)^2)
      invFun := fun p => (p.1, p.2 - (y p.1)^2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := (parabolic_fiber_measurePreserving y).measurable
      measurable_invFun := by
        exact measurable_fst.prodMk (measurable_snd.sub
          (((measurable_of_finite y).comp measurable_fst).pow_const 2)) }
  let U := MeasurableEquiv.piCongrRight (fun _ : Fin m => T)
  have hU : MeasurePreserving U
      (Measure.pi fun _ : Fin m => (Measure.count : Measure (Fin d)).prod volume)
      (Measure.pi fun _ : Fin m => (Measure.count : Measure (Fin d)).prod volume) :=
    measurePreserving_pi _ _ (fun _ => parabolic_fiber_measurePreserving y)
  exact hU.integral_comp U.measurableEmbedding F


/-- The strict count cutoff transforms under the parabolic height change.
This is the coefficient transport for `tendsto_rescaledBrownianMelonLaw_finite_cdf`. -/
theorem parabolic_count_coefficient {d r m : ℕ} (y : Fin d → ℝ)
    (u : Fin d → Fin r → ℝ) (z : Fin (d * r) → ℝ) :
    (∫ v : Fin m → Fin d × ℝ,
      (Matrix.of fun i j =>
        physicalAirySpectralKernel (y (v j).1 - y (v i).1)
          ((v i).2 + (y (v i).1)^2) ((v j).2 + (y (v j).1)^2) *
        (1 - ∏ a : Fin r, if u (v j).1 a < (v j).2 then
          z (finProdFinEquiv ((v j).1, a)) else 1)).det
      ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) =
    ∫ v : Fin m → Fin d × ℝ,
      (Matrix.of fun i j =>
        physicalAirySpectralKernel (y (v j).1 - y (v i).1) (v i).2 (v j).2 *
        (1 - ∏ a : Fin r, if u (v j).1 a + (y (v j).1)^2 < (v j).2 then
          z (finProdFinEquiv ((v j).1, a)) else 1)).det
      ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
  classical
  let F (v : Fin m → Fin d × ℝ) :=
    (Matrix.of fun i j =>
      physicalAirySpectralKernel (y (v j).1 - y (v i).1) (v i).2 (v j).2 *
      (1 - ∏ a : Fin r, if u (v j).1 a + (y (v j).1)^2 < (v j).2 then
        z (finProdFinEquiv ((v j).1, a)) else 1)).det
  convert parabolic_tuple_integral y F using 1
  apply integral_congr_ae
  filter_upwards with v
  dsimp [F]
  congr 1
  ext i j
  simp only [add_lt_add_iff_right]

-- The translated preimage corner has exactly the original parabolic cutoff.
private theorem shifted_parabolic_cutoff (u y z : ℝ) :
    (u + 2 * z * y - z^2) + (y - z)^2 = u + y^2 := by
  ring

-- The finite count Fredholm series has the same value at the literal
-- translation preimage corner. The common weight retains every strict cutoff.
private theorem count_fredholm_shift {d r : ℕ} (y : Fin d → ℝ)
    (u : Fin d → Fin r → ℝ) (z : ℝ) (s : Fin (d * r) → ℝ) :
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel ((y (v j).1 - z) - (y (v i).1 - z))
            ((v i).2 + (y (v i).1 - z)^2) ((v j).2 + (y (v j).1 - z)^2) *
          (1 - ∏ a : Fin r,
            if u (v j).1 a + 2*z*y (v j).1 - z^2 < (v j).2 then
              s (finProdFinEquiv ((v j).1, a)) else 1)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) =
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel (y (v j).1 - y (v i).1)
            ((v i).2 + (y (v i).1)^2) ((v j).2 + (y (v j).1)^2) *
          (1 - ∏ a : Fin r, if u (v j).1 a < (v j).2 then
            s (finProdFinEquiv ((v j).1, a)) else 1)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
  classical
  let w : Fin d × ℝ → ℝ := fun p =>
    1 - ∏ a : Fin r, if u p.1 a + (y p.1)^2 < p.2 then
      s (finProdFinEquiv (p.1, a)) else 1
  have hc (i : Fin d) (a : Fin r) :
      u i a + 2*z*y i - z^2 + (y i - z)^2 = u i a + (y i)^2 := by
    exact shifted_parabolic_cutoff (u i a) (y i) z
  calc
    _ = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j =>
          physicalAirySpectralKernel ((y (v j).1 - z) - (y (v i).1 - z))
            (v i).2 (v j).2 * w (v j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
      apply tsum_congr
      intro m
      congr 1
      rw [parabolic_count_coefficient (m := m) (fun i => y i - z)
        (fun i a => u i a + 2*z*y i - z^2) s]
      apply integral_congr_ae
      filter_upwards with v
      congr 1
      ext i j
      simp only [w, hc]
    _ = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ v : Fin m → Fin d × ℝ,
        (Matrix.of fun i j => physicalAirySpectralKernel
          (y (v j).1 - y (v i).1) (v i).2 (v j).2 * w (v j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume) := by
      simpa only [sub_eq_add_neg] using physicalAiryFredholm_clock_translation y (-z) w
    _ = _ := by
      apply tsum_congr
      intro m
      congr 1
      exact (parabolic_count_coefficient (m := m) y u s).symm


-- The two finite-CDF witnesses have equal masses once their PGFs have the
-- accepted Fredholm form. The hypotheses are exactly the witness properties
-- furnished by tendsto_rescaledBrownianMelonLaw_finite_cdf.
private theorem shifted_count_mass_eq {d r : ℕ} (y : Fin d → ℝ)
    (u : Fin d → Fin r → ℝ) (z : ℝ)
    (p q : (Fin (d * r) → ℕ) → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c)
    (hps : Summable p) (hqs : Summable q)
    (hpm : ∑' c, p c = 1) (hqm : ∑' c, q c = 1)
    (hpgfp : ∀ s : Fin (d * r) → ℝ, (∀ a, 0 < s a) → (∀ a, s a ≤ 1) →
      (∑' c, p c * ∏ a, s a ^ c a) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → Fin d × ℝ,
            (Matrix.of fun i j =>
              physicalAirySpectralKernel ((y (v j).1 - z) - (y (v i).1 - z))
                ((v i).2 + (y (v i).1 - z)^2) ((v j).2 + (y (v j).1 - z)^2) *
              (1 - ∏ a : Fin r,
                if u (v j).1 a + 2*z*y (v j).1 - z^2 < (v j).2 then
                  s (finProdFinEquiv ((v j).1, a)) else 1)).det
            ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume))
    (hpgfq : ∀ s : Fin (d * r) → ℝ, (∀ a, 0 < s a) → (∀ a, s a ≤ 1) →
      (∑' c, q c * ∏ a, s a ^ c a) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → Fin d × ℝ,
            (Matrix.of fun i j =>
              physicalAirySpectralKernel (y (v j).1 - y (v i).1)
                ((v i).2 + (y (v i).1)^2) ((v j).2 + (y (v j).1)^2) *
              (1 - ∏ a : Fin r, if u (v j).1 a < (v j).2 then
                s (finProdFinEquiv ((v j).1, a)) else 1)).det
            ∂(Measure.pi fun _ => (Measure.count : Measure (Fin d)).prod volume)) :
    p = q := by
  -- The two PGFs agree at each common positive unit-cube point.
  apply multicount_eq_of_pgf (d * r) p q hp hq hps hqs hpm.le hqm.le
  intro s hs hs1
  exact (hpgfp s hs hs1).trans ((count_fredholm_shift y u z s).trans
    (hpgfq s hs hs1).symm)


-- At the two literal corners the finite CDF theorem supplies one common
-- count-orthant limit, after identifying its two count-mass witnesses.
private theorem shifted_finite_cdf_common_limit {d r : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y) (rank : Fin d → Fin r → ℕ)
    (u : Fin d → Fin r → ℝ) (z : ℝ) :
    let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
    let cdf (t : Fin d → ℝ) (v : Fin d → Fin r → ℝ) (m : ℕ) :=
      if h : ∀ a : Fin (d * r), rank (e.symm a).1 (e.symm a).2 < m + 1 then
        (rescaledBrownianMelonLaw (⟨m + 1, Nat.zero_lt_succ m⟩ : ℕ+)).toMeasure.real
          {f | ∀ a : Fin (d * r), f ⟨rank (e.symm a).1 (e.symm a).2, h a⟩
            (t (e.symm a).1) ≤ v (e.symm a).1 (e.symm a).2}
      else 0
    ∃ p : ℝ, Filter.Tendsto (cdf y u) Filter.atTop (nhds p) ∧
      Filter.Tendsto (cdf (fun i => y i - z)
        (fun i j => u i j + 2*z*y i - z^2)) Filter.atTop (nhds p) := by
  classical
  intro e cdf
  have hshift : StrictMono (fun i => y i - z) := fun i j hij => sub_lt_sub_right (hy hij) z
  obtain ⟨q, hq, hqs, hqm, hcq, hpgfq⟩ :=
    tendsto_rescaledBrownianMelonLaw_finite_cdf y hy rank u
  obtain ⟨p, hp, hps, hpm, hcp, hpgfp⟩ :=
    tendsto_rescaledBrownianMelonLaw_finite_cdf (fun i => y i - z) hshift rank
      (fun i j => u i j + 2*z*y i - z^2)
  -- The Fredholm identities identify the actual limiting count masses.
  have heq : p = q := shifted_count_mass_eq y u z p q hp hq hps hqs hpm hqm
    (fun s hs hs1 => (hpgfp s hs hs1).2) (fun s hs hs1 => (hpgfq s hs hs1).2)
  subst p
  -- Both CDF limits are the same finite rank-bounded count orthant.
  exact ⟨_, hcq, hcp⟩


/-- The ordered rectangle is the measurable preimage of the rank tests in
`tendsto_rescaledBrownianMelonLaw_finite_cdf`. -/
theorem ordered_rectangle_real_eq_cdf {d r N : ℕ}
    (y : Fin d → ℝ) (rank : Fin d → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (a : Fin (d * r) → ℝ) (m : ℕ) :
    let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
    let hr : ∀ i : Fin (d * r), rank (e.symm i).1 (e.symm i).2 < (m+N)+1 := by
      intro i
      have h := hN (e.symm i).1 (e.symm i).2
      omega
    (orderedRectangleLaw y rank hN m).toMeasure.real
      (Set.pi Set.univ (fun i => Set.Iic (a i))) =
    (rescaledBrownianMelonLaw (⟨(m+N)+1, Nat.zero_lt_succ _⟩ : ℕ+)).toMeasure.real
      {f | ∀ i : Fin (d * r), f ⟨rank (e.symm i).1 (e.symm i).2, hr i⟩
        (y (e.symm i).1) ≤ a i} := by
  classical
  intro e hr
  let μ := rescaledBrownianMelonLaw (⟨(m+N)+1, Nat.zero_lt_succ _⟩ : ℕ+)
  have hs : MeasurableSet (Set.pi Set.univ (fun i => Set.Iic (a i))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
  have hmap := Measure.map_apply (μ := μ.toMeasure)
    (measurable_orderedRectangleReadout y rank hN m) hs
  have he : (orderedRectangleReadout y rank hN m) ⁻¹'
      (Set.pi Set.univ (fun i => Set.Iic (a i))) =
      {f | ∀ i : Fin (d * r), f ⟨rank (e.symm i).1 (e.symm i).2, hr i⟩
        (y (e.symm i).1) ≤ a i} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Iic, orderedRectangleReadout, e]
  change ((μ.map (orderedRectangleReadout y rank hN m)).toMeasure).real _ = _
  have hmeasure : (μ.map (orderedRectangleReadout y rank hN m)).toMeasure
      (Set.pi Set.univ (fun i => Set.Iic (a i))) = μ.toMeasure
        {f | ∀ i : Fin (d * r), f ⟨rank (e.symm i).1 (e.symm i).2, hr i⟩
          (y (e.symm i).1) ≤ a i} := by
    exact (congrArg (fun ν : Measure (Fin (d * r) → ℝ) => ν _)
      (ProbabilityMeasure.toMeasure_map μ)).trans (hmap.trans (congrArg μ.toMeasure he))
  exact congrArg ENNReal.toReal hmeasure


-- The two actual grid laws therefore have the same rectangle limit at the
-- original corner and at the literal preimage corner, respectively.
private theorem shifted_ordered_rectangles_common_limit {d r N : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y) (rank : Fin d → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (a : Fin (d * r) → ℝ) (z : ℝ) :
    ∃ p : ℝ≥0∞,
      Filter.Tendsto (fun m => (orderedRectangleLaw y rank hN m).toMeasure
        (Set.pi Set.univ (fun i => Set.Iic (a i)))) Filter.atTop (nhds p) ∧
      Filter.Tendsto (fun m => (orderedRectangleLaw (fun i => y i - z) rank hN m).toMeasure
        (Set.pi Set.univ (fun i => Set.Iic
          (a i + 2*z*y (finProdFinEquiv.symm i).1 - z^2)))) Filter.atTop (nhds p) := by
  classical
  let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
  let u : Fin d → Fin r → ℝ := fun i j => a (e (i,j))
  obtain ⟨p, hp, hp'⟩ := shifted_finite_cdf_common_limit y hy rank u z
  let b : Fin (d * r) → ℝ := fun i => a i + 2*z*y (e.symm i).1 - z^2
  have hreal : Filter.Tendsto (fun m => (orderedRectangleLaw y rank hN m).toMeasure.real
      (Set.pi Set.univ (fun i => Set.Iic (a i)))) Filter.atTop (nhds p) := by
    have h := hp.comp (Filter.tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards with m
    have hr : ∀ i : Fin (d * r), rank (e.symm i).1 (e.symm i).2 < (m+N)+1 := by
      intro i
      have h := hN (e.symm i).1 (e.symm i).2
      omega
    simp only [Function.comp_def]
    rw [ordered_rectangle_real_eq_cdf]
    dsimp only [e] at hr
    rw [dite_eq_left hr]
    simp only [u, e, Prod.mk.eta, Equiv.apply_symm_apply]
  have hreal' : Filter.Tendsto (fun m =>
      (orderedRectangleLaw (fun i => y i - z) rank hN m).toMeasure.real
        (Set.pi Set.univ (fun i => Set.Iic (b i)))) Filter.atTop (nhds p) := by
    have h := hp'.comp (Filter.tendsto_add_atTop_nat N)
    apply h.congr'
    filter_upwards with m
    have hr : ∀ i : Fin (d * r), rank (e.symm i).1 (e.symm i).2 < (m+N)+1 := by
      intro i
      have h := hN (e.symm i).1 (e.symm i).2
      omega
    simp only [Function.comp_def]
    rw [ordered_rectangle_real_eq_cdf]
    dsimp only [e] at hr
    rw [dite_eq_left hr]
    simp only [u, b, e, Prod.mk.eta, Equiv.apply_symm_apply]
  refine ⟨ENNReal.ofReal p, ?_, ?_⟩
  · have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    convert h using 1
    funext m
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal'
    convert h using 1
    funext m
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm


/-- The ordered DOV `T:airy-line` grid weak limit is stationary after the
parabolic correction. This uses `tendsto_rescaledBrownianMelonLaw_finite_cdf`,
`multicount_eq_of_pgf`, and `physicalAiryFredholm_clock_translation`. -/
theorem orderedRectangleLaw_tendsto_shifted_stationarity {d r N : ℕ}
    (y : Fin d → ℝ) (hy : StrictMono y)
    (rank : Fin d → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1)
    (G : ProbabilityMeasure (Fin (d * r) → ℝ))
    (hG : Tendsto (orderedRectangleLaw y rank hN) atTop (𝓝 G))
    (z : ℝ) :
    let e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
    Tendsto (fun m =>
      (orderedRectangleLaw (fun i : Fin d => y i - z) rank hN m).map
        (fun v a => v a + (-2 * z * y (e.symm a).1 + z ^ 2)))
      atTop (𝓝 G) := by
  classical
  intro e
  let T : (Fin (d * r) → ℝ) → (Fin (d * r) → ℝ) := fun v a =>
    v a + (-2*z*y (e.symm a).1 + z^2)
  have hT : Continuous T := continuous_pi fun a => (continuous_apply a).add continuous_const
  have hy' : StrictMono (fun i => y i - z) := fun i j hij => sub_lt_sub_right (hy hij) z
  obtain ⟨Q, hQ, _⟩ := ordered_grid_weak_limit (fun i => y i - z) hy' rank hN
  have hmap : Tendsto (fun m => (orderedRectangleLaw (fun i => y i-z) rank hN m).map T)
      atTop (𝓝 (Q.map T)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hT
  have hpre (μ : ProbabilityMeasure (Fin (d * r) → ℝ)) (a : Fin (d * r) → ℝ) :
      (μ.map T).toMeasure (Set.pi Set.univ (fun i => Set.Iic (a i))) =
      μ.toMeasure (Set.pi Set.univ (fun i => Set.Iic
        (a i + 2*z*y (e.symm i).1 - z^2))) := by
    have hs : MeasurableSet (Set.pi Set.univ (fun i => Set.Iic (a i))) :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hT.measurable hs]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, T]
    constructor <;> intro h i <;> specialize h i <;> linarith
  -- Equal finite rectangle limits identify the weak laws at common
  -- continuity corners, including the possibility of atoms elsewhere.
  have hEQ : Q.map T = G := by
    apply probabilityMeasure_eq_of_common_continuity_rectangles
    intro a ha hb
    obtain ⟨p, hp, hp'⟩ := shifted_ordered_rectangles_common_limit y hy rank hN a z
    have hpmap : Tendsto (fun m => ((orderedRectangleLaw (fun i => y i-z) rank hN m).map
      T).toMeasure
        (Set.pi Set.univ (fun i => Set.Iic (a i)))) atTop (𝓝 p) := by
      simpa only [hpre] using hp'
    exact (lower_rectangle_limit_eq_of_tendsto hmap a ha hpmap).symm.trans
      (lower_rectangle_limit_eq_of_tendsto hG a hb hp)
  exact hEQ ▸ hmap


end PathLaws.DL
