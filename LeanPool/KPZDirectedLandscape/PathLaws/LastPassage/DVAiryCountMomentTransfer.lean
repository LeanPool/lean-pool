/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryOffDiagonalSquare
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualRayFactorialMoments

/-! # DV airy count moment transfer -/

@[expose] public section

open Filter MeasureTheory Set
open ProbabilityTheory
open scoped Topology BigOperators

namespace PathLaws.DL

/-- For each fixed cutoff `-a`, the closed count in Dauvergne–Virág §5
(lines 1313–1319) agrees almost surely with the strict count. The Lean law
identification uses `detrended_clock_readout_unique`, and
`detrended_clock_subseq_coordinate_atomless` excludes the cutoff at each rank. -/
theorem detrended_clock_ray_closed_count_ae_eq (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    (fun v : ℕ → ℝ => ({i | -a ≤ v i}.ncard : ℕ)) =ᵐ[(P : Measure _)]
      (fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℕ)) := by
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hread (r N : ℕ) (rank : Fin 1 → Fin r → ℕ)
      (hN : ∀ i j, rank i j < N + 1) :=
    detrended_clock_subseq_readout s Q φ hφ hQ rank hN
  have hEq : Q = P := detrended_clock_readout_unique s Q P hread hP
  subst P
  have hboundary : ∀ᵐ v ∂(Q : Measure (ℕ → ℝ)), ∀ i, v i ≠ -a := by
    apply ae_all_iff.mpr
    intro i
    have hz := detrended_clock_subseq_coordinate_atomless s Q φ hφ hQ i (-a)
    apply ae_iff.mpr
    simpa only [Set.mem_ofPred_eq, not_not] using hz
  filter_upwards [hboundary] with v hv
  have hsets : {i : ℕ | -a ≤ v i} = {i | -a < v i} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      exact lt_of_le_of_ne h (Ne.symm (hv i))
    · exact le_of_lt
  rw [hsets]


/-- Finite subsums transfer a centered exponential bound through atomwise convergence. -/
private theorem centered_exp_of_atomwise {μ : ℕ → Measure ℕ} {ν : Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (m v : ℕ → ℝ) (M V z : ℝ)
    (ha : ∀ k, Tendsto (fun n => (μ n).real {k}) atTop (𝓝 (ν.real {k})))
    (hm : Tendsto m atTop (𝓝 M)) (hv : Tendsto v atTop (𝓝 V))
    (hb : ∀ᶠ n in atTop,
      Integrable (fun k : ℕ => Real.exp (z * ((k : ℝ) - m n))) (μ n) ∧
      (∫ k : ℕ, Real.exp (z * ((k : ℝ) - m n)) ∂(μ n)) ≤
        Real.exp (v n * (Real.exp |z| - 1 - |z|))) :
    Integrable (fun k : ℕ => Real.exp (z * ((k : ℝ) - M))) ν ∧
      (∫ k : ℕ, Real.exp (z * ((k : ℝ) - M)) ∂ν) ≤
        Real.exp (V * (Real.exp |z| - 1 - |z|)) := by
  let f (a : ℝ) (k : ℕ) := Real.exp (z * ((k : ℝ) - a))
  let w (k : ℕ) := ν.real {k} * f M k
  let B := Real.exp (V * (Real.exp |z| - 1 - |z|))
  have hw (k : ℕ) : 0 ≤ w k := mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  -- Each finite atom sum converges, and is bounded by the finite integral.
  have hs (S : Finset ℕ) : ∑ k ∈ S, w k ≤ B := by
    have hlim : Tendsto (fun n => ∑ k ∈ S, (μ n).real {k} * f (m n) k)
        atTop (𝓝 (∑ k ∈ S, w k)) := by
      apply tendsto_finsetSum
      intro k hk
      exact (ha k).mul (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.sub
        hm).const_mul z))
    have hbound : Tendsto (fun n => Real.exp (v n * (Real.exp |z| - 1 - |z|)))
        atTop (𝓝 B) := Real.continuous_exp.continuousAt.tendsto.comp (hv.mul_const _)
    apply le_of_tendsto_of_tendsto hlim hbound
    filter_upwards [hb] with n hn
    have hi (k : ℕ) : Integrable (({k} : Set ℕ).indicator (fun _ => f (m n) k)) (μ n) :=
      (integrable_const _).indicator (measurableSet_singleton k)
    have hp (x : ℕ) : (∑ k ∈ S, ({k} : Set ℕ).indicator (fun _ => f (m n) k) x) ≤ f (m n) x := by
      by_cases hx : x ∈ S
      · rw [Finset.sum_eq_single x]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · exact fun h => (h hx).elim
      · rw [Finset.sum_eq_zero]
        · exact (Real.exp_pos _).le
        · intro k hk
          refine Set.indicator_of_notMem ?_ _
          intro hxk
          exact hx ((mem_singleton_iff.mp hxk) ▸ hk)
    calc
      _ = ∫ x, ∑ k ∈ S, ({k} : Set ℕ).indicator (fun _ => f (m n) k) x ∂(μ n) := by
        rw [integral_finsetSum _ (fun k _ => hi k)]
        apply Finset.sum_congr rfl
        intro k _
        rw [integral_indicator_const _ (measurableSet_singleton k), smul_eq_mul]
      _ ≤ ∫ x, f (m n) x ∂(μ n) :=
        integral_mono (integrable_finsetSum _ fun k _ => hi k) hn.1 hp
      _ ≤ _ := hn.2
  have hsum : Summable w := summable_of_sum_le hw hs
  -- Summability of the atom weights gives integrability and the desired bound.
  have hi : Integrable (f M) ν := by
    rw [← Measure.sum_smul_dirac ν]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    simpa only [← measureReal_def, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), w, f] using hsum
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  exact hsum.tsum_le_of_sum_le hs

/-- The first two actual ranked-clock ray factorial moments are the physical
ray integrals, by `detrended_ordered_clock_ray_factorial_moments` and
`physical_airy_ray_coefficient_integrals` (DV equation (3)). -/
theorem detrended_clock_ray_first_two_factorial_moments (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
    let K := physicalAirySpectralKernel 0
    Integrable C (P : Measure _) ∧
    Integrable (fun v => C v * (C v - 1)) (P : Measure _) ∧
    IntegrableOn (fun x => K x x) (Ici (-a)) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2 - K p.1 p.2 ^ 2)
      (Ici (-a) ×ˢ Ici (-a)) (volume.prod volume) ∧
    (∫ v, C v ∂(P : Measure _)) = ∫ x in Ici (-a), K x x ∧
    (∫ v, C v * (C v - 1) ∂(P : Measure _)) =
      ∫ p in Ici (-a) ×ˢ Ici (-a),
        (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 ^ 2) ∂(volume.prod volume) := by
  -- Evaluate the order-one and order-two determinants on the same strict ray.
  have h₁ := detrended_ordered_clock_ray_factorial_moments s P hP (-a) 1
  have h₂ := detrended_ordered_clock_ray_factorial_moments s P hP (-a) 2
  have hd := physical_airy_ray_coefficient_integrals a
  simp only [Nat.descFactorial_one] at h₁
  simp only [Nat.cast_descFactorial_two] at h₂
  exact ⟨h₁.2.1, h₂.2.1, hd.1, hd.2.1, h₁.2.2.trans hd.2.2.1,
    h₂.2.2.trans hd.2.2.2⟩

/-- Exact kernel identities for the mean and variance of the count appearing
in Dauvergne–Virág Lemma 5.1, which cites a mean asymptotic and a variance
bound. The Lean derivation uses `detrended_clock_ray_first_two_factorial_moments`
and the projection decomposition `physical_airy_off_diagonal_square`. -/
theorem detrended_clock_ray_count_moments (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
    let K := physicalAirySpectralKernel 0
    let B := Ici (-a)
    Integrable C (P : Measure _) ∧ Integrable (fun v => C v ^ 2) (P : Measure _) ∧
    IntegrableOn (fun x => K x x) B ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ B) (volume.prod volume) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ Bᶜ) (volume.prod volume) ∧
    (∫ v, C v ∂(P : Measure _)) = ∫ x in B, K x x ∧
    Var[C; (P : Measure _)] = ∫ p in B ×ˢ Bᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) := by
  dsimp only
  let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  let K := physicalAirySpectralKernel 0
  let B := Ici (-a)
  have h := detrended_clock_ray_first_two_factorial_moments s a P hP
  have hs := physical_airy_off_diagonal_square a
  -- Add the first factorial moment to obtain the raw second moment.
  have hsq : Integrable (fun v => C v ^ 2) (P : Measure _) := by
    convert h.2.1.add h.1 using 1
    ext v
    dsimp only [C, Pi.add_apply]
    ring
  have hprod : IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2)
      (B ×ˢ B) (volume.prod volume) := by
    convert h.2.2.2.1.add hs.1 using 1
    ext p
    dsimp only [K, Pi.add_apply]
    ring
  -- The product of diagonal integrals cancels the squared mean.
  have hprodint : (∫ p in B ×ˢ B, K p.1 p.1 * K p.2 p.2 ∂(volume.prod volume)) =
      (∫ x in B, K x x) ^ 2 := by
    rw [← Measure.prod_restrict]
    simpa only [pow_two] using (integral_prod_mul (fun x => K x x) (fun x => K x x))
  have hfac := h.2.2.2.2.2
  have hsub : (∫ p in B ×ˢ B,
      (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 ^ 2) ∂(volume.prod volume)) =
      (∫ x in B, K x x) ^ 2 -
        (∫ p in B ×ˢ B, K p.1 p.2 ^ 2 ∂(volume.prod volume)) := by
    rw [integral_sub hprod hs.1, hprodint]
  have hraw : (∫ v, C v ^ 2 ∂(P : Measure _)) =
      (∫ v, C v * (C v - 1) ∂(P : Measure _)) + ∫ v, C v ∂(P : Measure _) := by
    calc
      _ = ∫ v, C v * (C v - 1) + C v ∂(P : Measure _) := by congr 1; ext v; ring
      _ = _ := integral_add h.2.1 h.1
  have hlp : MemLp C 2 (P : Measure _) :=
    (memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).2 hsq
  refine ⟨h.1, hsq, h.2.2.1, hs.1, hs.2.1, h.2.2.2.2.1, ?_⟩
  rw [variance_eq_sub hlp]
  change (∫ v, C v ^ 2 ∂(P : Measure _)) - (∫ v, C v ∂(P : Measure _)) ^ 2 = _
  rw [hraw, h.2.2.2.2.1, hfac, hsub]
  linarith only [hs.2.2]

/-- The variances of the finite actual-clock counts converge to the variance
of the ranked count, using `finite_actual_clock_ray_factorial_moments` and
`detrended_clock_ray_count_moments` (DV equation (3)). -/
theorem tendsto_finite_actual_clock_ray_variance (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    Tendsto (fun n => Var[(fun w : Fin n → NonnegativePath =>
      (finiteClockCount s (r := 1) (fun _ => -a) n w 0 : ℝ));
        (brownianMelonLaw n : Measure _)]) atTop
      (𝓝 (Var[(fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℝ)); (P : Measure _)])) := by
  let C (n : ℕ) (w : Fin n → NonnegativePath) : ℝ :=
    (finiteClockCount s (r := 1) (fun _ => -a) n w 0 : ℝ)
  let L (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  let M := ∫ x in Ici (-a), physicalAirySpectralKernel 0 x x
  let D := ∫ p in Ici (-a) ×ˢ Ici (-a),
    (physicalAirySpectralKernel 0 p.1 p.1 * physicalAirySpectralKernel 0 p.2 p.2 -
      physicalAirySpectralKernel 0 p.1 p.2 ^ 2) ∂(volume.prod volume)
  -- Both finite factorial moments and their limiting counterparts use this ray.
  have hf := finite_actual_clock_ray_factorial_moments s (-a)
  have hl := detrended_clock_ray_first_two_factorial_moments s a P hP
  have hm : Tendsto (fun n => ∫ w, C n w ∂(brownianMelonLaw n : Measure _)) atTop (𝓝 M) :=
    hf.2.2.2.1
  have hd : Tendsto (fun n => ∫ w, C n w * (C n w - 1)
      ∂(brownianMelonLaw n : Measure _)) atTop (𝓝 D) := hf.2.2.2.2
  have hv : Var[L; (P : Measure _)] = D + M - M ^ 2 := by
    have hsq : Integrable (fun v => L v ^ 2) (P : Measure _) :=
      (detrended_clock_ray_count_moments s a P hP).2.1
    have hlp := (memLp_two_iff_integrable_sq hl.1.aestronglyMeasurable).2 hsq
    rw [variance_eq_sub hlp]
    change (∫ v, L v ^ 2 ∂(P : Measure _)) - (∫ v, L v ∂(P : Measure _)) ^ 2 = _
    have he : (∫ v, L v ^ 2 ∂(P : Measure _)) =
        (∫ v, L v * (L v - 1) ∂(P : Measure _)) + ∫ v, L v ∂(P : Measure _) := by
      calc
        _ = ∫ v, L v * (L v - 1) + L v ∂(P : Measure _) := by congr 1; ext v; ring
        _ = _ := integral_add hl.2.1 hl.1
    rw [he, hl.2.2.2.2.1, hl.2.2.2.2.2]
  rw [hv]
  apply ((hd.add hm).sub (hm.pow 2)).congr'
  filter_upwards [hf.2.2.1] with n hn
  have hsq : Integrable (fun w => C n w ^ 2) (brownianMelonLaw n : Measure _) := by
    convert hn.2.add hn.1 using 1
    ext w
    dsimp only [Pi.add_apply]
    ring
  have hlp := (memLp_two_iff_integrable_sq hn.1.aestronglyMeasurable).2 hsq
  rw [variance_eq_sub hlp]
  change (∫ w, C n w * (C n w - 1) ∂(brownianMelonLaw n : Measure _)) +
    (∫ w, C n w ∂(brownianMelonLaw n : Measure _)) - _ =
    (∫ w, C n w ^ 2 ∂(brownianMelonLaw n : Measure _)) - _
  congr 1
  calc
    _ = ∫ w, C n w * (C n w - 1) + C n w ∂(brownianMelonLaw n : Measure _) :=
      (integral_add hn.2 hn.1).symm
    _ = _ := by congr 1; ext w; ring

/-- A centered exponential concentration input derived through the finite-Hermite
approximation `finite_actual_clock_centered_mgf` and
`tendsto_finite_actual_clock_ray_variance`. DV Lemma 5.2 states a tail estimate
and cites an infinite determinantal Bernoulli representation. -/
theorem detrended_clock_ray_count_centered_mgf (s a z : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun v (i : Fin (1 * r)) =>
          v (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
    let μ : Measure (ℕ → ℝ) := P
    Integrable (fun v => Real.exp (z * (C v - ∫ x, C x ∂μ))) μ ∧
    (∫ v, Real.exp (z * (C v - ∫ x, C x ∂μ)) ∂μ) ≤
      Real.exp (Var[C; μ] * (Real.exp |z| - 1 - |z|)) := by
  let C (n : ℕ) (w : Fin n → NonnegativePath) : ℕ :=
    finiteClockCount s (r := 1) (fun _ => -a) n w 0
  let L (v : ℕ → ℝ) : ℕ := {i | -a < v i}.ncard
  let μ (n : ℕ) : Measure ℕ := (brownianMelonLaw n : Measure _).map (C n)
  let ν : Measure ℕ := (P : Measure _).map L
  have hC (n : ℕ) : Measurable (C n) := measurable_finite_actual_clock_ray_count s (-a) n
  have hL : Measurable L :=
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  let (n : ℕ) : IsProbabilityMeasure (μ n) := inferInstance
  let : IsProbabilityMeasure ν := inferInstance
  let m (n : ℕ) := ∫ w, (C n w : ℝ) ∂(brownianMelonLaw n : Measure _)
  let v (n : ℕ) := Var[(fun w => (C n w : ℝ)); (brownianMelonLaw n : Measure _)]
  let M := ∫ w, (L w : ℝ) ∂(P : Measure _)
  let V := Var[(fun w => (L w : ℝ)); (P : Measure _)]
  -- Push both counts forward to ℕ and specialize the joint atom convergence.
  have ha (k : ℕ) : Tendsto (fun n => (μ n).real {k}) atTop (𝓝 (ν.real {k})) := by
    have h := (detrended_ordered_clock_count_pgf s P hP (r := 1) (fun _ => -a)).2.2.1
      (fun _ => k)
    have he (n : ℕ) : {w | finiteClockCount s (r := 1) (fun _ => -a) n w = fun _ => k} =
        {w | C n w = k} := by
      ext w
      constructor
      · intro hw
        exact congrFun hw 0
      · intro hw
        funext i
        fin_cases i
        exact hw
    simp only [he] at h
    have hμ (n : ℕ) : (μ n).real {k} =
        (brownianMelonLaw n : Measure _).real {w | C n w = k} := by
      change ((brownianMelonLaw n : Measure _).map (C n)).real {k} = _
      rw [measureReal_def, Measure.map_apply (hC n) (measurableSet_singleton k)]
      rfl
    have hν : ν.real {k} = (P : Measure _).real {w | L w = k} := by
      change ((P : Measure _).map L).real {k} = _
      rw [measureReal_def, Measure.map_apply hL (measurableSet_singleton k)]
      rfl
    simpa only [hμ, hν, L, funext_iff, Nat.one_mul, Fin.forall_fin_one] using h
  have hm : Tendsto m atTop (𝓝 M) := by
    have hf := (finite_actual_clock_ray_factorial_moments s (-a)).2.2.2.1
    have hl := (detrended_clock_ray_first_two_factorial_moments s a P hP).2.2.2.2.1
    simpa only [m, M, C, L, hl] using hf
  have hv : Tendsto v atTop (𝓝 V) := tendsto_finite_actual_clock_ray_variance s a P hP
  -- The rescaled finite observation time is eventually positive.
  have hhlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htlim : Tendsto (fun n : ℕ => 1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhlim.const_mul (2 * s))
  have ht := htlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- Transfer the finite centered bound through the count pushforward.
  have hb : ∀ᶠ n in atTop,
      Integrable (fun k : ℕ => Real.exp (z * ((k : ℝ) - m n))) (μ n) ∧
      (∫ k : ℕ, Real.exp (z * ((k : ℝ) - m n)) ∂(μ n)) ≤
        Real.exp (v n * (Real.exp |z| - 1 - |z|)) := by
    filter_upwards [ht, eventually_gt_atTop 0] with n ht hn
    have hf := finite_actual_clock_centered_mgf s (-a) z n hn (Real.toNNReal_pos.mpr ht)
    have hmeas : AEStronglyMeasurable (fun k : ℕ => Real.exp (z * ((k : ℝ) - m n))) (μ n) :=
      (measurable_of_countable _).aestronglyMeasurable
    refine ⟨(integrable_map_measure hmeas (hC n).aemeasurable).2 hf.2.2.1, ?_⟩
    rw [integral_map (hC n).aemeasurable hmeas]
    exact hf.2.2.2
  -- Finite atom sums transfer the bound, then map back to the ranked law.
  have h := centered_exp_of_atomwise m v M V z ha hm hv hb
  have hmeas : AEStronglyMeasurable (fun k : ℕ => Real.exp (z * ((k : ℝ) - M))) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  refine ⟨(integrable_map_measure hmeas hL.aemeasurable).1 h.1, ?_⟩
  rw [← integral_map hL.aemeasurable hmeas]
  exact h.2

/-- The actual ranked-clock count has the logarithmic variance bound of DV
Lemma 5.1(ii), by `detrended_clock_ray_count_moments` and
`physical_airy_off_diagonal_log_bound`. -/
theorem detrended_clock_ray_count_variance_log_bound :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (s a : ℝ), 1 ≤ a →
    ∀ (P : ProbabilityMeasure (ℕ → ℝ)),
    (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun v (i : Fin (1 * r)) =>
          v (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
    Var[(fun v : ℕ → ℝ => ({i | -a < v i}.ncard : ℝ)); (P : Measure _)] ≤
      c₁ * Real.log a + c₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := physical_airy_off_diagonal_log_bound
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro s a ha P hP
  rw [(detrended_clock_ray_count_moments s a P hP).2.2.2.2.2.2]
  exact (h a ha).2

/-- The closed-ray factorial moments follow from `detrended_clock_ray_first_two_factorial_moments`
and `detrended_clock_ray_closed_count_ae_eq` (DV equation (3)). -/
theorem detrended_clock_ray_first_two_factorial_moments_closed (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
    let K := physicalAirySpectralKernel 0
    Integrable C (P : Measure _) ∧
    Integrable (fun v => C v * (C v - 1)) (P : Measure _) ∧
    IntegrableOn (fun x => K x x) (Ici (-a)) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.1 * K p.2 p.2 - K p.1 p.2 ^ 2)
      (Ici (-a) ×ˢ Ici (-a)) (volume.prod volume) ∧
    (∫ v, C v ∂(P : Measure _)) = ∫ x in Ici (-a), K x x ∧
    (∫ v, C v * (C v - 1) ∂(P : Measure _)) =
      ∫ p in Ici (-a) ×ˢ Ici (-a),
        (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 ^ 2) ∂(volume.prod volume) := by
  let Lclosed (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
  let Lopen (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  -- Lift the established equality of natural counts to real counts.
  have heq : Lopen =ᵐ[(P : Measure _)] Lclosed := by
    filter_upwards [detrended_clock_ray_closed_count_ae_eq s a P hP] with v hv
    exact congrArg (fun n : ℕ => (n : ℝ)) hv.symm
  have hf : (fun v => Lopen v * (Lopen v - 1)) =ᵐ[(P : Measure _)]
      (fun v => Lclosed v * (Lclosed v - 1)) := by
    filter_upwards [heq] with v hv
    rw [hv]
  have h := detrended_clock_ray_first_two_factorial_moments s a P hP
  exact ⟨h.1.congr heq, h.2.1.congr hf, h.2.2.1, h.2.2.2.1,
    (integral_congr_ae heq).symm.trans h.2.2.2.2.1,
    (integral_congr_ae hf).symm.trans h.2.2.2.2.2⟩

/-- The closed-ray mean and variance follow from `detrended_clock_ray_count_moments` and
`detrended_clock_ray_closed_count_ae_eq` (DV Lemma 5.1). -/
theorem detrended_clock_ray_count_moments_closed (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
    let K := physicalAirySpectralKernel 0
    let B := Ici (-a)
    Integrable C (P : Measure _) ∧ Integrable (fun v => C v ^ 2) (P : Measure _) ∧
    IntegrableOn (fun x => K x x) B ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ B) (volume.prod volume) ∧
    IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2 ^ 2) (B ×ˢ Bᶜ) (volume.prod volume) ∧
    (∫ v, C v ∂(P : Measure _)) = ∫ x in B, K x x ∧
    Var[C; (P : Measure _)] = ∫ p in B ×ˢ Bᶜ, K p.1 p.2 ^ 2 ∂(volume.prod volume) := by
  let Lclosed (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
  let Lopen (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  -- Lift the established equality of natural counts to real counts.
  have heq : Lopen =ᵐ[(P : Measure _)] Lclosed := by
    filter_upwards [detrended_clock_ray_closed_count_ae_eq s a P hP] with v hv
    exact congrArg (fun n : ℕ => (n : ℝ)) hv.symm
  have hsq : (fun v => Lopen v ^ 2) =ᵐ[(P : Measure _)]
      (fun v => Lclosed v ^ 2) := by
    filter_upwards [heq] with v hv
    rw [hv]
  have h := detrended_clock_ray_count_moments s a P hP
  exact ⟨h.1.congr heq, h.2.1.congr hsq, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    (integral_congr_ae heq).symm.trans h.2.2.2.2.2.1,
    (variance_congr heq).symm.trans h.2.2.2.2.2.2⟩

/-- Finite count variances converge to the closed-ray variance by
`tendsto_finite_actual_clock_ray_variance` and `detrended_clock_ray_closed_count_ae_eq` (DV equation
(3)). -/
theorem tendsto_finite_actual_clock_ray_variance_closed (s a : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    Tendsto (fun n => Var[(fun w : Fin n → NonnegativePath =>
      (finiteClockCount s (r := 1) (fun _ => -a) n w 0 : ℝ));
        (brownianMelonLaw n : Measure _)]) atTop
      (𝓝 (Var[(fun v : ℕ → ℝ => ({i | -a ≤ v i}.ncard : ℝ)); (P : Measure _)])) := by
  let Lclosed (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
  let Lopen (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  -- Lift the established equality of natural counts to real counts.
  have heq : Lopen =ᵐ[(P : Measure _)] Lclosed := by
    filter_upwards [detrended_clock_ray_closed_count_ae_eq s a P hP] with v hv
    exact congrArg (fun n : ℕ => (n : ℝ)) hv.symm
  -- Replace the limiting variance by its almost-everywhere equal counterpart.
  rw [← variance_congr heq]
  exact tendsto_finite_actual_clock_ray_variance s a P hP

/-- The closed-ray centered exponential input follows from `detrended_clock_ray_count_centered_mgf`
and `detrended_clock_ray_closed_count_ae_eq` (DV Lemma 5.2). -/
theorem detrended_clock_ray_count_centered_mgf_closed (s a z : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun v (i : Fin (1 * r)) =>
          v (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) :
    let C (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
    let μ : Measure (ℕ → ℝ) := P
    Integrable (fun v => Real.exp (z * (C v - ∫ x, C x ∂μ))) μ ∧
    (∫ v, Real.exp (z * (C v - ∫ x, C x ∂μ)) ∂μ) ≤
      Real.exp (Var[C; μ] * (Real.exp |z| - 1 - |z|)) := by
  let Lclosed (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
  let Lopen (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  -- Lift the established equality of natural counts to real counts.
  have heq : Lopen =ᵐ[(P : Measure _)] Lclosed := by
    filter_upwards [detrended_clock_ray_closed_count_ae_eq s a P hP] with v hv
    exact congrArg (fun n : ℕ => (n : ℝ)) hv.symm
  -- The centers agree before transferring the exponential functions.
  have hcenter : (∫ v, Lopen v ∂(P : Measure _)) =
      ∫ v, Lclosed v ∂(P : Measure _) := integral_congr_ae heq
  have hexp : (fun v => Real.exp (z * (Lopen v - ∫ x, Lopen x ∂(P : Measure _)))) =ᵐ[(P : Measure
    _)]
      (fun v => Real.exp (z * (Lclosed v - ∫ x, Lclosed x ∂(P : Measure _)))) := by
    rw [hcenter]
    filter_upwards [heq] with v hv
    rw [hv]
  have h := detrended_clock_ray_count_centered_mgf s a z P hP
  refine ⟨h.1.congr hexp, ?_⟩
  rw [← integral_congr_ae hexp, ← variance_congr heq]
  exact h.2

/-- The closed-ray logarithmic variance bound follows from
`detrended_clock_ray_count_variance_log_bound` and `detrended_clock_ray_closed_count_ae_eq` (DV
Lemma 5.1(ii)). -/
theorem detrended_clock_ray_count_variance_log_bound_closed :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (s a : ℝ), 1 ≤ a →
    ∀ (P : ProbabilityMeasure (ℕ → ℝ)),
    (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun v (i : Fin (1 * r)) =>
          v (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
    Var[(fun v : ℕ → ℝ => ({i | -a ≤ v i}.ncard : ℝ)); (P : Measure _)] ≤
      c₁ * Real.log a + c₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := detrended_clock_ray_count_variance_log_bound
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro s a ha P hP
  let Lclosed (v : ℕ → ℝ) : ℝ := ({i | -a ≤ v i}.ncard : ℝ)
  let Lopen (v : ℕ → ℝ) : ℝ := ({i | -a < v i}.ncard : ℝ)
  -- Lift the established equality of natural counts to real counts.
  have heq : Lopen =ᵐ[(P : Measure _)] Lclosed := by
    filter_upwards [detrended_clock_ray_closed_count_ae_eq s a P hP] with v hv
    exact congrArg (fun n : ℕ => (n : ℝ)) hv.symm
  -- Transfer the bound along equality of variances.
  rw [← variance_congr heq]
  exact h s a ha P hP

end PathLaws.DL
