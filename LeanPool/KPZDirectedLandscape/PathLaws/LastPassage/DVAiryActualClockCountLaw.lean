/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockLaw
public import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Set.Nat
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # DV airy actual clock count law -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace PathLaws.DL

/-- Finite singleton-clock counts from the physical normalization in
exists_brownianMelonLaw_edge_count_limit, with thresholds shifted by the parabola. -/
noncomputable def finiteClockCount (s : ℝ) {r : ℕ} (u : Fin (1 * r) → ℝ)
    (n : ℕ) (w : Fin n → NonnegativePath) (a : Fin (1 * r)) :=
  (Finset.univ.filter fun i : Fin n =>
      u a - s ^ 2 < (w i (Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
        (2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ))) /
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ)))).card

private theorem finite_clock_rectangle (s : ℝ) {r N : ℕ} (b : Fin (1 * r) → ℕ)
    (hb : ∀ a, b a < N + 1) (u : Fin (1 * r) → ℝ) (m : ℕ)
    (ht : 0 < rescaledMelonTime ⟨m + N + 1, by omega⟩ s) :
    let rank := fun (i : Fin 1) (j : Fin r) => b (finProdFinEquiv (i, j))
    let n := m + N + 1
    (orderedRectangleLaw (fun _ => s) rank (fun i j => hb (finProdFinEquiv (i, j))) m :
      Measure (Fin (1 * r) → ℝ)).real (pi univ fun a => Iic (u a - s ^ 2)) =
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | ∀ a, finiteClockCount s u n w a ≤ b a} := by
  classical
  intro rank n
  let L : ℕ+ := ⟨n, by dsimp [n]; omega⟩
  let row (a : Fin (1 * r)) : Fin L := ⟨b a, by have := hb a; dsimp [L, n]; omega⟩
  let R := pi univ fun a => Iic (u a - s ^ 2)
  have hR : MeasurableSet R := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic
  -- Pull the rectangle back to the selected rows at the positive physical clock.
  change (((rescaledBrownianMelonLaw L).map (orderedRectangleReadout (fun _ => s) rank
    (fun i j => hb (finProdFinEquiv (i, j))) m) : Measure _).real R) = _
  let E : (Fin L → C(ℝ, ℝ)) → Fin (1 * r) → ℝ :=
    orderedRectangleReadout (fun _ => s) rank (fun i j => hb (finProdFinEquiv (i, j))) m
  have hE : Measurable E := measurable_orderedRectangleReadout _ _ _ _
  change ((rescaledBrownianMelonLaw L).map E : Measure _).real R = _
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map (rescaledBrownianMelonLaw L) (f := E),
    Measure.map_apply hE hR,
    ← measureReal_def]
  have he := rescaledBrownianMelonLaw_rows_eq_counts (n := L)
    (fun _ => s) row (fun a => u a - s ^ 2) (fun _ => ht)
  have hpre : E ⁻¹' R = {f | ∀ a, f (row a) s ≤ u a - s ^ 2} := by
    ext f
    change E f ∈ R ↔ _
    simp only [R, Set.mem_pi, mem_univ, true_implies, mem_Iic, E,
      orderedRectangleReadout, rank, Prod.mk.eta, Equiv.apply_symm_apply, mem_ofPred_eq]
    rfl
  rw [hpre, he]
  rfl

private theorem clock_rectangle_limit (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r N : ℕ} (b : Fin (1 * r) → ℕ) (hb : ∀ a, b a < N + 1) (u : Fin (1 * r) → ℝ) :
    let rank := fun (i : Fin 1) (j : Fin r) => b (finProdFinEquiv (i, j))
    Tendsto (fun m => (orderedRectangleLaw (fun _ => s) rank (fun i j => hb (finProdFinEquiv (i,
      j))) m :
      Measure (Fin (1 * r) → ℝ)).real (pi univ fun a => Iic (u a - s ^ 2)))
      atTop (𝓝 ((P : Measure (ℕ → ℝ)).real {z | ∀ a, z (b a) ≤ u a})) := by
  intro rank
  let e : (ℕ → ℝ) → Fin (1 * r) → ℝ := fun z a => z (b a)-s ^ 2
  let R := pi univ fun a => Iic (u a - s ^ 2)
  have he : Measurable e := Measurable.of_eval fun a => (measurable_pi_apply _).sub_const _
  have hR : MeasurableSet R := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic
  have hread := detrended_clock_subseq_readout s P φ hφ hP rank (fun i j => hb (finProdFinEquiv (i,
    j)))
  have hread' : Tendsto (orderedRectangleLaw (fun _ => s) rank
      (fun i j => hb (finProdFinEquiv (i, j)))) atTop (𝓝 (P.map e)) := by
    simpa only [rank, Prod.mk.eta, Equiv.apply_symm_apply, e] using hread
  -- Every boundary point has a selected coordinate equal to its threshold.
  have hsub : frontier R ⊆ ⋃ a, {v | v a = u a - s ^ 2} := by
    intro v hv
    have hc : IsClosed R := isClosed_set_pi fun _ _ => isClosed_Iic
    have hvR := hc.frontier_subset hv
    by_contra h
    apply hv.2
    rw [show R = pi univ (fun a => Iic (u a - s ^ 2)) from rfl,
      interior_pi_set (finite_univ : (univ : Set (Fin (1 * r))).Finite)]
    simp only [Set.mem_pi, interior_Iic, mem_Iio]
    intro a ha
    exact lt_of_le_of_ne (hvR a ha) (fun eq => h (mem_iUnion.mpr ⟨a, eq⟩))
  have hz : (P.map e : Measure _ ) (frontier R) = 0 := by
    apply measure_mono_null hsub
    apply measure_iUnion_null
    intro a
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply he (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)]
    have hpre : e ⁻¹' {v | v a = u a - s ^ 2} = {z | z (b a) = u a} := by
      ext z
      simp [e]
    rw [hpre]
    exact detrended_clock_subseq_coordinate_atomless s P φ hφ hP (b a) (u a)
  have hl := (ENNReal.continuousAt_toReal (measure_ne_top (↑(P.map e)) R)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hread' hz)
  have hpre : e ⁻¹' R = {z | ∀ a, z (b a) ≤ u a} := by
    ext z
    simp only [mem_preimage, R, Set.mem_pi, mem_univ, true_implies, mem_Iic, e,
      sub_le_sub_iff_right, mem_ofPred_eq]
  simpa only [Function.comp_def, ← measureReal_def,
    show (P.map e : Measure _).real R = _ by
      rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply he hR,
        hpre, ← measureReal_def]] using hl

private theorem orthant_sum {d : ℕ} (q : (Fin d → ℕ) → ℝ) (b : Fin d → ℕ) :
    (∑ c ∈ Finset.pi Finset.univ (fun a => Finset.Iic (b a)),
      q (fun a => c a (Finset.mem_univ a))) = ∑ c ∈ Finset.Iic b, q c := by
  classical
  apply Finset.sum_bij (fun c _ a => c a (Finset.mem_univ a))
  · intro c hc
    exact Finset.mem_Iic.mpr fun a =>
      Finset.mem_Iic.mp (Finset.mem_pi.mp hc a (Finset.mem_univ a))
  · intro c _ c' _ h
    funext a ha
    exact congrFun h a
  · intro c hc
    exact ⟨fun a _ => c a, Finset.mem_pi.mpr fun a _ =>
      Finset.mem_Iic.mpr (Finset.mem_Iic.mp hc a), rfl⟩
  · intros
    rfl

theorem measurable_finiteClockCount (s : ℝ) {r : ℕ} (u : Fin (1 * r) → ℝ)
    (n : ℕ) : Measurable (finiteClockCount s u n) := by
  apply Measurable.of_eval
  intro a
  rw [show (fun w => finiteClockCount s u n w a) = fun w => ∑ i : Fin n,
      if u a - s ^ 2 < (w i (Real.toNNReal (1 + 2 * s * (n : ℝ) ^ (-(1 / 3 : ℝ)))) -
        (2 * Real.sqrt n + 2 * s * (n : ℝ) ^ (1 / 6 : ℝ))) /
        Real.sqrt ((n : ℝ) ^ (-(1 / 3 : ℝ))) then (1 : ℕ) else 0 by
    funext w
    exact (Finset.sum_boole (R := ℕ) _ _).symm]
  apply Finset.measurable_sum _ fun i _ => measurable_const.ite ?_ measurable_const
  exact measurableSet_lt measurable_const
    ((((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).sub_const _).div_const _)

private theorem clock_count_orthant (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r : ℕ} (u : Fin (1 * r) → ℝ)
    (q : (Fin (1 * r) → ℕ) → ℝ)
    (hatom : ∀ c, Tendsto (fun n : ℕ =>
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s u n w = c}) atTop (𝓝 (q c)))
    (b : Fin (1 * r) → ℕ) :
    (P : Measure (ℕ → ℝ)).real {z | ∀ a, z (b a) ≤ u a} =
      ∑ c ∈ Finset.Iic b, q c := by
  classical
  let count := finiteClockCount s u
  -- Sum the accepted finite atoms over a bounded orthant.
  let p (n : ℕ) (c : Fin (1 * r) → ℕ) :=
    (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real {w | count n w = c}
  have hpoint (n : ℕ) :
      (∑ c ∈ Finset.pi Finset.univ (fun a => Finset.Iic (b a)),
        p n (fun a => c a (Finset.mem_univ a))) =
      (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | ∀ a, count n w a ≤ b a} := by
    have h := tendsto_measureReal_count_orthant (⊤ : Filter Unit)
      (fun _ => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)))
      (fun _ => count n) (fun _ => measurable_finiteClockCount s u n) (p n) b
      (fun _ => tendsto_const_nhds)
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hc := tendsto_finite_count_orthant atTop p q b hatom
  simp only [hpoint] at hc
  let N := ∑ a, b a
  have hb (a : Fin (1 * r)) : b a < N + 1 :=
    Nat.lt_succ_of_le (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ a))
  let F (m : ℕ) := (orderedRectangleLaw (fun _ => s)
    (fun i j => b (finProdFinEquiv (i, j))) (fun i j => hb (finProdFinEquiv (i, j))) m :
      Measure (Fin (1 * r) → ℝ)).real (pi univ fun a => Iic (u a - s ^ 2))
  have hl : Tendsto F atTop _ := clock_rectangle_limit s P φ hφ hP b hb u
  have hs : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
    simpa only [Nat.add_assoc] using tendsto_add_atTop_nat (N + 1)
  have ht : ∀ᶠ m : ℕ in atTop, 0 < rescaledMelonTime ⟨m + N + 1, by omega⟩ s := by
    have hp := rescaledMelonTime_pos_on_compact ({s} : Set ℝ) isCompact_singleton
    have hshift := (tendsto_add_atTop_nat N).eventually hp
    exact hshift.mono fun _ h => h s (mem_singleton s)
  -- The two limits have the same eventually positive-clock rectangle probabilities.
  have heq : ∀ᶠ m in atTop, (brownianMelonLaw (m + N + 1) :
      Measure (Fin (m + N + 1) → NonnegativePath)).real
        {w | ∀ a, count (m + N + 1) w a ≤ b a} = F m := by
    filter_upwards [ht] with m hmt
    exact (finite_clock_rectangle s b hb u m hmt).symm
  have hc' := (hc.comp hs).congr' heq
  exact (tendsto_nhds_unique hl hc').trans (orthant_sum q b)

private theorem exists_clock_count_orthants (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r : ℕ} (u : Fin (1 * r) → ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let K (z : Fin (1 * r) → ℝ) (x x' : X) :=
      physicalAirySpectralKernel 0 (x.2+s ^ 2) (x'.2+s ^ 2) *
      (1 - ∏ j : Fin r, if u (finProdFinEquiv (x'.1, j))-s ^ 2 < x'.2
        then z (finProdFinEquiv (x'.1, j)) else 1)
    ∃ q : (Fin (1 * r) → ℕ) → ℝ, Summable q ∧ (∑' c, q c = 1) ∧
      (∀ c, Tendsto (fun n => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s u n w = c}) atTop (𝓝 (q c))) ∧
      (∀ b, (P : Measure (ℕ → ℝ)).real {v | ∀ a, v (b a) ≤ u a} =
        ∑ c ∈ Finset.Iic b, q c) ∧
      ∀ z : Fin (1 * r) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
        (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
          (Measure.pi fun _ => μ)) ∧
        (∑' c, q c * ∏ a, z a ^ c a) =
          ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
            ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det
              ∂(Measure.pi fun _ => μ) := by
  intro X μ K
  let y : Fin 1 → ℝ := fun _ => s
  have hy : StrictMono y := fun i j hij => False.elim ((ne_of_lt hij) (Subsingleton.elim i j))
  obtain ⟨q, _, hsum, hone, hatom, hpgf⟩ :=
    exists_brownianMelonLaw_edge_count_limit y hy
      (fun i j => u (finProdFinEquiv (i, j))-s ^ 2)
  have ha : ∀ c, Tendsto (fun n => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
        {w | finiteClockCount s u n w = c}) atTop (𝓝 (q c)) := by
    have h := hatom
    simp only [y, Prod.mk.eta, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨q, hsum, hone, ha, clock_count_orthant s P φ hφ hP u q ha, ?_⟩
  -- The singleton clock specializes the accepted kernel to time gap zero.
  intro z hz₀ hz₁
  simpa only [y, sub_self, K] using hpgf z hz₀ hz₁

private theorem diagonal_orthants_tendsto {d : ℕ}
    (q : (Fin d → ℕ) → ℝ) (hq : Summable q) :
    Tendsto (fun n : ℕ => ∑ c ∈ Finset.Iic (fun _ => n), q c)
      atTop (𝓝 (∑' c, q c)) := by
  classical
  apply hq.hasSum.comp
  apply tendsto_atTop.mpr
  intro B
  let M := ∑ c ∈ B, ∑ a, c a
  filter_upwards [eventually_ge_atTop M] with n hn
  intro c hc
  apply Finset.mem_Iic.mpr
  intro a
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ a)).trans
    ((Finset.single_le_sum (fun x _ => Nat.zero_le (∑ j, x j)) hc).trans hn)

/-- The actual singleton ranks decay to minus infinity almost surely.
The finite orthants of exists_brownianMelonLaw_edge_count_limit exhaust its
probability mass at each fixed threshold of the ranked process in DV Definition 2.3. -/
theorem detrended_clock_subseq_tendsto_atBot (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P)) :
    ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), Tendsto v atTop atBot := by
  have ho := detrended_clock_subseq_strictAnti s P φ hφ hP
  have hcut (k : ℕ) : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), ∃ n, v n ≤ -(k : ℝ) := by
    obtain ⟨q, hq, hqone, _, hbox, _⟩ :=
      exists_clock_count_orthants s P φ hφ hP (r := 1) (fun _ => -(k : ℝ))
    let A (n : ℕ) : Set (ℕ → ℝ) := {v | v n ≤ -(k : ℝ)}
    have hbox' (n : ℕ) : (P : Measure (ℕ → ℝ)).real (A n) =
        ∑ c ∈ Finset.Iic (fun _ : Fin (1 * 1) => n), q c := by
      convert hbox (fun _ => n) using 2
      ext v
      simp [A]
    have hlim := diagonal_orthants_tendsto q hq
    rw [hqone] at hlim
    have hlim' : Tendsto (fun n => (P : Measure (ℕ → ℝ)).real (A n)) atTop (𝓝 1) := by
      simpa only [hbox'] using hlim
    have hfull : (1 : ℝ) ≤ (P : Measure (ℕ → ℝ)).real (⋃ n, A n) :=
      le_of_tendsto hlim' (Eventually.of_forall fun n =>
      measureReal_mono (μ := (P : Measure _)) (subset_iUnion A n) (measure_ne_top _ _))
    have hμ : (P : Measure (ℕ → ℝ)) (⋃ n, A n) = 1 := by
      apply le_antisymm (by simpa using measure_mono (μ := (P : Measure _)) (subset_univ (⋃ n,
        A n)))
      exact (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).mp (by
        simpa only [ENNReal.toReal_one, measureReal_def] using hfull)
    have hm : MeasurableSet (⋃ n, A n) :=
      MeasurableSet.iUnion fun n => measurableSet_le (measurable_pi_apply n) measurable_const
    have hae : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), v ∈ ⋃ n, A n :=
      (mem_ae_iff_prob_eq_one hm).2 hμ
    simpa only [mem_iUnion, A, mem_ofPred_eq] using hae
  -- A countable cofinal family of lower thresholds suffices by antitonicity.
  filter_upwards [ho, ae_all_iff.mpr hcut] with v hv h
  apply (tendsto_atTop_atBot_iff_of_antitone hv.antitone).2
  intro x
  obtain ⟨k, hk⟩ := exists_nat_ge (-x)
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, hn.trans (by linarith)⟩

private theorem antitone_upper_ray (v : ℕ → ℝ) (hv : Antitone v)
    (hd : Tendsto v atTop atBot) (u : ℝ) :
    ∃ n : ℕ, {i | u < v i} = Iio n ∧ ∀ b, n ≤ b ↔ v b ≤ u := by
  have hex : ∃ i, v i ≤ u := by
    obtain ⟨i, hi⟩ := tendsto_atTop_atBot.mp hd u
    exact ⟨i, hi i le_rfl⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · ext i
    exact ⟨fun hi => lt_of_not_ge fun h =>
      (not_le_of_gt hi) ((hv h).trans (Nat.find_spec hex)),
      fun hi => lt_of_not_ge (fun h => (not_le_of_gt hi) (Nat.find_min' hex h))⟩
  · intro b
    exact ⟨fun h => (hv h).trans (Nat.find_spec hex), Nat.find_min' hex⟩

/-- Every upper ray has finitely many actual ranks almost surely, by
detrended_clock_subseq_tendsto_atBot and detrended_clock_subseq_strictAnti. -/
theorem detrended_clock_subseq_finite_upper_rays (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P)) :
    ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), ∀ u : ℝ, {i | u < v i}.Finite := by
  filter_upwards [detrended_clock_subseq_strictAnti s P φ hφ hP,
    detrended_clock_subseq_tendsto_atBot s P φ hφ hP] with v hv hd
  intro u
  obtain ⟨n, hn, _⟩ := antitone_upper_ray v hv.antitone hd u
  rw [hn]
  exact finite_Iio n

private theorem count_mass_from_orthants {d : ℕ} (p q : (Fin d → ℕ) → ℝ)
    (h : ∀ b, ∑ c ∈ Finset.Iic b, p c = ∑ c ∈ Finset.Iic b, q c)
    (b : Fin d → ℕ) : p b = q b := by
  classical
  refine (measure (fun c : Fin d → ℕ => ∑ i, c i)).wf.induction (C := fun c => p c = q c) b ?_
  intro b ih
  have hb : b ∈ Finset.Iic b := Finset.mem_Iic.mpr le_rfl
  have he : ∑ c ∈ (Finset.Iic b).erase b, p c =
      ∑ c ∈ (Finset.Iic b).erase b, q c := by
    apply Finset.sum_congr rfl
    intro c hc
    have hcb := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hc)
    have hne := Finset.ne_of_mem_erase hc
    apply ih c
    change ∑ i, c i < ∑ i, b i
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_lt_sum (fun j _ => hcb j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hcb i) hi⟩
  have hs := h b
  rw [← Finset.sum_erase_add _ _ hb, ← Finset.sum_erase_add _ _ hb, he] at hs
  exact add_left_cancel hs

private theorem clock_count_mass (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r : ℕ} (u : Fin (1 * r) → ℝ) (q : (Fin (1 * r) → ℕ) → ℝ)
    (hbox : ∀ b, (P : Measure (ℕ → ℝ)).real {v | ∀ a, v (b a) ≤ u a} =
        ∑ c ∈ Finset.Iic b, q c) (c : Fin (1 * r) → ℕ) :
    (P : Measure (ℕ → ℝ)).real {v | (fun a => {i | u a < v i}.ncard) = c} = q c := by
  let C (v : ℕ → ℝ) (a : Fin (1 * r)) := {i | u a < v i}.ncard
  have hC : Measurable C := Measurable.of_eval fun a =>
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  let p (c : Fin (1 * r) → ℕ) := (P : Measure (ℕ → ℝ)).real {v | C v = c}
  apply count_mass_from_orthants p q _ c
  intro b
  -- Partition the count orthant into singleton fibers and recover the rank tests.
  have hsum := tendsto_measureReal_count_orthant (⊤ : Filter Unit)
    (fun _ => (P : Measure (ℕ → ℝ))) (fun _ => C) (fun _ => hC) p b
    (fun _ => tendsto_const_nhds)
  have heq := tendsto_nhds_unique hsum tendsto_const_nhds
  rw [← orthant_sum, heq, ← hbox]
  rw [measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [detrended_clock_subseq_strictAnti s P φ hφ hP,
    detrended_clock_subseq_tendsto_atBot s P φ hφ hP] with v hv hd
  change (∀ a, C v a ≤ b a) ↔ (∀ a, v (b a) ≤ u a)
  apply forall_congr'
  intro a
  obtain ⟨n, hn, hb⟩ := antitone_upper_ray v hv.antitone hd (u a)
  simpa only [C, hn, ncard_Iio_nat] using hb (b a)

/-- The actual singleton clock law for DV Definition 2.3 has strictly ordered ranks
decaying to minus infinity, and is uniquely determined by its finite readouts.
The construction uses `detrended_clock_subseq_tendsto_atBot`. -/
theorem existsUnique_detrended_ordered_clock_law (s : ℝ) :
    ∃! P : ProbabilityMeasure (ℕ → ℝ),
      (∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v ∧ Tendsto v atTop atBot) ∧
      ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))) := by
  obtain ⟨P, φ, hφ, hP⟩ := exists_detrended_clock_subseq s
  have hread (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) :=
    detrended_clock_subseq_readout s P φ hφ hP rank hN
  refine ⟨P, ⟨?_, hread⟩, fun Q hQ => detrended_clock_readout_unique s Q P hQ.2 hread⟩
  exact (detrended_clock_subseq_strictAnti s P φ hφ hP).and
    (detrended_clock_subseq_tendsto_atBot s P φ hφ hP)


/-- Subsequence form of the count argument, used after identifying the
subsequential law with the law characterized by finite readouts. -/
private theorem detrended_ordered_clock_count_pgf_subseq (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hP : Tendsto (fun n => detrendedPaddedClockLaw s (φ n)) atTop (𝓝 P))
    {r : ℕ} (u : Fin (1 * r) → ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let p (c : Fin (1 * r) → ℕ) :=
      (P : Measure (ℕ → ℝ)).real {v | (fun a => {i | u a < v i}.ncard) = c}
    let K (z : Fin (1 * r) → ℝ) (x x' : X) :=
      physicalAirySpectralKernel 0 x.2 x'.2 *
      (1 - ∏ j : Fin r, if u (finProdFinEquiv (x'.1, j)) < x'.2
        then z (finProdFinEquiv (x'.1, j)) else 1)
    Summable p ∧ (∑' c, p c = 1) ∧
    (∀ c, Tendsto (fun n => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | finiteClockCount s u n w = c}) atTop (𝓝 (p c))) ∧
    ∀ z : Fin (1 * r) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
      (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
        (Measure.pi fun _ => μ)) ∧
      (∑' c, p c * ∏ a, z a ^ c a) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det
            ∂(Measure.pi fun _ => μ) := by
  intro X μ p K
  obtain ⟨q, hq, hqone, hatom, hbox, hpgf⟩ := exists_clock_count_orthants s P φ hφ hP u
  -- The ranked count mass and the prelimit count mass agree on every atom.
  have hmass : p = q := funext (clock_count_mass s P φ hφ hP u q hbox)
  rw [hmass]
  refine ⟨hq, hqone, hatom, ?_⟩
  intro z hz₀ hz₁
  obtain ⟨hI, hG⟩ := hpgf z hz₀ hz₁
  -- Translate each height by s². Counting measure and Lebesgue measure are preserved.
  let E : X ≃ᵐ X := (MeasurableEquiv.refl (Fin 1)).prodCongr
    (MeasurableEquiv.addRight (s ^ 2))
  have hE : MeasurePreserving E μ μ :=
    (MeasurePreserving.id Measure.count).prod
      (measurePreserving_add_right (volume : Measure ℝ) (s ^ 2))
  let T (m : ℕ) : (Fin m → X) ≃ᵐ (Fin m → X) :=
    MeasurableEquiv.piCongrRight (fun _ => E)
  have hT (m : ℕ) : MeasurePreserving (T m) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_pi _ _ (fun _ => hE)
  let D (m : ℕ) (v : Fin m → X) := (Matrix.of fun i j => K z (v i) (v j)).det
  have hT_apply (m : ℕ) (v : Fin m → X) (i : Fin m) :
      T m v i = ((v i).1, (v i).2+s ^ 2) := rfl
  have hD (m : ℕ) : Integrable (D m ∘ T m) (Measure.pi fun _ => μ) := by
    simpa only [D, Function.comp_def, hT_apply, K, sub_lt_iff_lt_add] using hI m
  refine ⟨fun m => ((hT m).integrable_comp_emb (T m).measurableEmbedding).mp (hD m), ?_⟩
  refine hG.trans (tsum_congr fun m => congrArg ((-1 : ℝ)^m / m.factorial * ·) ?_)
  simpa only [D, hT_apply, K, sub_lt_iff_lt_add] using (hT m).integral_comp' (D m)

/-- Count mass and the equal-time Fredholm PGF for the ranked law characterized
by its finite singleton-clock readouts. Dauvergne–Virág, Definition 2.3 and
equation (3), give the equal-time kernel. The proof obtains the PGF from
`exists_brownianMelonLaw_edge_count_limit` and the ranked-count comparison. -/
theorem detrended_ordered_clock_count_pgf (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u : Fin (1 * r) → ℝ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let p (c : Fin (1 * r) → ℕ) :=
      (P : Measure (ℕ → ℝ)).real {v | (fun a => {i | u a < v i}.ncard) = c}
    let K (z : Fin (1 * r) → ℝ) (x x' : X) :=
      physicalAirySpectralKernel 0 x.2 x'.2 *
      (1 - ∏ j : Fin r, if u (finProdFinEquiv (x'.1, j)) < x'.2
        then z (finProdFinEquiv (x'.1, j)) else 1)
    Summable p ∧ (∑' c, p c = 1) ∧
    (∀ c, Tendsto (fun n => (brownianMelonLaw n : Measure (Fin n → NonnegativePath)).real
      {w | finiteClockCount s u n w = c}) atTop (𝓝 (p c))) ∧
    ∀ z : Fin (1 * r) → ℝ, (∀ a, 0 < z a) → (∀ a, z a ≤ 1) →
      (∀ m, Integrable (fun v : Fin m → X => (Matrix.of fun i j => K z (v i) (v j)).det)
        (Measure.pi fun _ => μ)) ∧
      (∑' c, p c * ∏ a, z a ^ c a) =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
          ∫ v : Fin m → X, (Matrix.of fun i j => K z (v i) (v j)).det
            ∂(Measure.pi fun _ => μ) := by
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
  have hread (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) :=
    detrended_clock_subseq_readout s Q φ hφ hQ rank hN
  have hEq : Q = P := detrended_clock_readout_unique s Q P hread hP
  subst P
  exact detrended_ordered_clock_count_pgf_subseq s Q φ hφ hQ u

end PathLaws.DL
