/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedRowsUpperCount
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStrongGibbs

/-! # Brownian airy finite CDF -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

/-- The reciprocal square root of the DOV `T:airy-line` time scale is its
height scale. Source: `rescaledMelonScale` and the edge-count scaling in
`exists_brownianMelonLaw_edge_count_limit`. -/
theorem brownian_edge_reciprocal_sqrt_scale (N : ℕ) (hN : 0 < N) :
    1 / Real.sqrt ((N : ℝ) ^ (-(1 / 3 : ℝ))) = (N : ℝ) ^ (1 / 6 : ℝ) := by
  have hN' : 0 ≤ (N : ℝ) := by exact_mod_cast hN.le
  -- Combine the square-root and reciprocal powers, then simplify the exponent.
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN', one_div, ← Real.rpow_neg hN']
  congr 1
  norm_num

/-- At positive clocks, simultaneous upper-row tests of the actual melon are
exactly bounded strict-count tests in the DOV edge normalization. Source:
`brownianMelonLaw_reversed_ordered` and `ordered_row_upper_count_tests_iff`. -/
theorem brownianMelonLaw_rescaled_rows_iff_counts {n : ℕ+} {ι : Type*}
    [Fintype ι] (y : ι → ℝ) (rank : ι → Fin n) (u : ι → ℝ)
    (ht : ∀ a, 0 < rescaledMelonTime n (y a)) :
    ∀ᵐ w ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath)),
      (∀ a, rescaledBrownianMelonRow n (w (rank a)) (y a) ≤ u a) ↔
      (∀ a, (Finset.univ.filter fun i : Fin n => u a <
        (w i (Real.toNNReal (rescaledMelonTime n (y a))) -
          (2 * Real.sqrt (n : ℝ) + 2 * y a * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))).card ≤ (rank a).val) := by
  classical
  filter_upwards [brownianMelonLaw_reversed_ordered n] with w hw
  -- Reversing the increasing row order gives the original descending order.
  have hord (a : ι) : ∀ i j : Fin n, i ≤ j →
      rescaledBrownianMelonRow n (w j) (y a) ≤
        rescaledBrownianMelonRow n (w i) (y a) := by
    intro i j hij
    have hclock : 0 < Real.toNNReal (rescaledMelonTime n (y a)) := by
      exact Real.toNNReal_pos.mpr (ht a)
    have ho := (hw ⟨_, hclock⟩).monotone (Fin.rev_le_rev.mpr hij)
    simp only [Fin.rev_rev] at ho
    change rescaledMelonScale n * (w j _ - _ - _) ≤
      rescaledMelonScale n * (w i _ - _ - _)
    exact mul_le_mul_of_nonneg_left (by linarith) (by
      dsimp [rescaledMelonScale]
      positivity)
  -- The affine normalization identifies each rescaled strict exceedance.
  have hscale := brownian_edge_reciprocal_sqrt_scale n n.pos
  have hrow (a : ι) (i : Fin n) :
      rescaledBrownianMelonRow n (w i) (y a) =
        (w i (Real.toNNReal (rescaledMelonTime n (y a))) -
          (2 * Real.sqrt (n : ℝ) + 2 * y a * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) := by
    change (n : ℝ) ^ (1 / 6 : ℝ) * (w i _ - _ - _) = _
    dsimp only [rescaledMelonScale]
    rw [← hscale]
    ring
  simpa only [hrow] using
    (ordered_row_upper_count_tests_iff (fun a i => rescaledBrownianMelonRow n (w i) (y a))
      hord rank u)

/-- At positive clocks the simultaneous row event under the rescaled melon law
has the same probability as the bounded raw count event. Source:
`brownianMelonLaw_rescaled_rows_iff_counts` and `rescaledBrownianMelonLaw`. -/
theorem rescaledBrownianMelonLaw_rows_eq_counts {n : ℕ+} {ι : Type*}
    [Fintype ι] (y : ι → ℝ) (rank : ι → Fin n) (u : ι → ℝ)
    (ht : ∀ a, 0 < rescaledMelonTime n (y a)) :
    (rescaledBrownianMelonLaw n : Measure (Fin n → C(ℝ, ℝ))).real
      {f | ∀ a, f (rank a) (y a) ≤ u a} =
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | ∀ a, (Finset.univ.filter fun i : Fin n => u a <
        (w i (Real.toNNReal (rescaledMelonTime n (y a))) -
          (2 * Real.sqrt (n : ℝ) + 2 * y a * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))).card ≤ (rank a).val} := by
  classical
  let F := fun w : Fin n → NonnegativePath => fun i => rescaledBrownianMelonRow n (w i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (continuous_rescaledBrownianMelonRow n).measurable.comp (measurable_pi_apply i)
  have hS : MeasurableSet {f : Fin n → C(ℝ, ℝ) | ∀ a, f (rank a) (y a) ≤ u a} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_le
      ((ContinuousMap.measurable_eval (y a)).comp (measurable_pi_apply (rank a))) measurable_const
  -- Transfer the measurable row event through the rescaling map.
  change ((brownianMelonLaw n : Measure (Fin n → NonnegativePath)).map F).real _ = _
  rw [measureReal_def, Measure.map_apply hF hS, measureReal_def]
  -- The two preimage events agree on the common full-measure ordering event.
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [brownianMelonLaw_rescaled_rows_iff_counts y rank u ht] with w hw
  exact propext hw

/-- Every member of a finite family of DOV `T:airy-line` clocks is eventually
positive and every selected rank exists. Source: `rescaledMelonTime_pos_on_compact`. -/
theorem brownian_edge_finite_clocks_and_ranks {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (rank : ι → ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ a,
      0 < rescaledMelonTime ⟨m + 1, by omega⟩ (y a) ∧ rank a < m + 1 := by
  -- The finite range of observation times is compact.
  have hc : IsCompact (Set.range y) := (Set.finite_range y).isCompact
  have ht := rescaledMelonTime_pos_on_compact (Set.range y) hc
  -- Each fixed rank eventually lies in the growing finite melon.
  have hr : ∀ᶠ m : ℕ in atTop, ∀ a, rank a < m + 1 := by
    apply eventually_all.mpr
    intro a
    filter_upwards [eventually_ge_atTop (rank a)] with m hm
    omega
  filter_upwards [ht, hr] with m hm hr a
  exact ⟨hm (y a) ⟨a, rfl⟩, hr a⟩

open Classical in
/-- The finite lower-closed row CDF of the rescaled Brownian melon converges
 to the bounded orthant of the actual count law, whose generating function is
 the Airy Fredholm series. Source: DOV `T:airy-line`,
 `exists_brownianMelonLaw_edge_count_limit` and `tendsto_finite_count_orthant`. -/
theorem tendsto_rescaledBrownianMelonLaw_finite_cdf {k r : ℕ}
    (y : Fin k → ℝ) (hy : StrictMono y) (rank : Fin k → Fin r → ℕ)
    (u : Fin k → Fin r → ℝ) :
    let e : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
    let X := Fin k × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (z : Fin (k * r) → ℝ) (x x' : X) := physicalAirySpectralKernel (y x'.1-y x.1)
      (x.2+(y x.1)^2) (x'.2+(y x'.1)^2) *
        (1 - ∏ j : Fin r, if u x'.1 j < x'.2 then z (e (x'.1, j)) else 1)
    let n (m : ℕ) : ℕ+ := ⟨m + 1, Nat.zero_lt_succ m⟩
    let cdf (m : ℕ) :=
      if h : ∀ a : Fin (k * r), rank (e.symm a).1 (e.symm a).2 < m + 1 then
        (rescaledBrownianMelonLaw (n m) :
          Measure (Fin (n m) → C(ℝ, ℝ))).real
          {f | ∀ a : Fin (k * r),
            f ⟨rank (e.symm a).1 (e.symm a).2, h a⟩ (y (e.symm a).1) ≤
              u (e.symm a).1 (e.symm a).2}
      else 0
    ∃ q : (Fin (k * r) → ℕ) → ℝ, (∀ c, 0 ≤ q c) ∧ Summable q ∧
      (∑' c, q c = 1) ∧
      Tendsto cdf atTop (𝓝 (∑ c ∈ Finset.pi Finset.univ
        (fun a => Finset.Iic (rank (e.symm a).1 (e.symm a).2)),
          q (fun a => c a (Finset.mem_univ a)))) ∧
      ∀ z : Fin (k * r) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
        (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
          (Measure.pi fun _ => μ)) ∧
        (∑' c, q c * ∏ a, z a ^ c a) =
          ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
            ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det ∂(Measure.pi fun _ => μ)
              := by
  classical
  intro e X μ K n cdf
  -- Take the actual joint strict-count law and its Fredholm generating function.
  obtain ⟨q, hq, hsum, hone, hatom, hpgf⟩ :=
    exists_brownianMelonLaw_edge_count_limit y hy u
  refine ⟨q, hq, hsum, hone, ?_, hpgf⟩
  let count (n : ℕ) (w : Fin n → NonnegativePath) (a : Fin (k * r)) :=
    (Finset.univ.filter fun i : Fin n => u (e.symm a).1 (e.symm a).2 <
      (w i (Real.toNNReal (1 + 2 * y (e.symm a).1 * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
        (2 * Real.sqrt n + 2 * y (e.symm a).1 * (n : ℝ) ^ (1 / 6 : ℝ))) /
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))).card
  -- Each count coordinate is a finite sum of measurable exceedance indicators.
  have hmeas (n : ℕ) : Measurable (count n) := by
    apply Measurable.of_eval
    intro a
    let weight (i : Fin n) (w : Fin n → NonnegativePath) : ℕ :=
      if u (e.symm a).1 (e.symm a).2 <
        (w i (Real.toNNReal (1 + 2 * y (e.symm a).1 * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
          (2 * Real.sqrt n + 2 * y (e.symm a).1 * (n : ℝ) ^ (1 / 6 : ℝ))) /
          Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) then 1 else 0
    have hw (i : Fin n) : Measurable (weight i) := by
      have he : Measurable (fun w : Fin n → NonnegativePath =>
          w i (Real.toNNReal (1 + 2 * y (e.symm a).1 * (n : ℝ) ^ (-(1 / 3 : ℝ))))) :=
        (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
      exact measurable_const.ite (measurableSet_lt measurable_const
        ((he.sub_const _).div_const _)) measurable_const
    convert Finset.measurable_sum Finset.univ (fun i _ => hw i) using 1
    funext w
    exact (Finset.sum_boole (R := ℕ) _ _).symm
  -- Sum the converging count atoms over the finite rank orthant.
  let b : Fin (k * r) → ℕ := fun a => rank (e.symm a).1 (e.symm a).2
  let p (n : ℕ) (c : Fin (k * r) → ℕ) :=
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | count n w = c}
  have hlim := tendsto_finite_count_orthant atTop p q b hatom
  -- At each size the finite orthant sum equals the actual bounded-count probability.
  have hpoint (n : ℕ) :
      (∑ c ∈ Finset.pi Finset.univ (fun a => Finset.Iic (b a)),
          p n (fun a => c a (Finset.mem_univ a))) =
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | ∀ a, count n w a ≤ b a} := by
    have h := tendsto_measureReal_count_orthant (⊤ : Filter Unit)
      (fun _ : Unit => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)))
      (fun _ => count n) (fun _ => hmeas n) (p n) b
      (fun _ => tendsto_const_nhds)
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hshift := hlim.comp (tendsto_add_atTop_nat 1)
  have hshift' : Tendsto (fun m : ℕ =>
      (brownianMelonLaw (m + 1) : Measure (Fin (m + 1) → NonnegativePath)).real
        {w | ∀ a, count (m + 1) w a ≤ b a}) atTop (𝓝 (∑ c ∈ Finset.pi Finset.univ (fun a
          => Finset.Iic (b a)), q (fun a => c a (Finset.mem_univ a)))) := by
    simpa only [hpoint, Function.comp_def] using hshift
  -- On the eventual valid tail transfer the row event through the rescaling map.
  apply hshift'.congr'
  filter_upwards [brownian_edge_finite_clocks_and_ranks
    (fun a : Fin (k * r) => y (e.symm a).1)
    (fun a => rank (e.symm a).1 (e.symm a).2)] with m hm
  have hr : ∀ a : Fin (k * r), rank (e.symm a).1 (e.symm a).2 < m + 1 := fun a => (hm a).2
  have ht : ∀ a : Fin (k * r), 0 < rescaledMelonTime ⟨m + 1, by omega⟩ (y (e.symm a).1) :=
    fun a => (hm a).1
  have heq := rescaledBrownianMelonLaw_rows_eq_counts (n := ⟨m + 1, Nat.zero_lt_succ m⟩)
    (fun a : Fin (k * r) => y (e.symm a).1)
    (fun a => ⟨rank (e.symm a).1 (e.symm a).2, hr a⟩)
    (fun a => u (e.symm a).1 (e.symm a).2) ht
  simp only [cdf, dite_eq_left hr]
  convert heq.symm using 1
  congr 1

end PathLaws.DL

end
