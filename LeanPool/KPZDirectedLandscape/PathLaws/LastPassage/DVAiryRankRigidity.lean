/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryCountRigidity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryTopClockTails
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRankTailMean

/-! # DV airy rank rigidity -/

@[expose] public section
open Filter MeasureTheory Set
open ProbabilityTheory
open scoped Topology
namespace PathLaws.DL

/-- The absolute rank tail in Dauvergne–Virág Corollary 5.3 combines the lower
tail in equation (42) with the two upper-tail regimes following equation (43).
The count argument gives the lower tail and the moderate upper tail via
`detrended_clock_rank_tails_with_downward`. The large upper tail follows from
`detrended_clock_top_right_tail_fixed`. -/
theorem detrended_clock_rank_tail :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (s : ℝ) (i : ℕ+) (m : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)),
        (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
            (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
              z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
        β * Real.log ((i.val : ℝ) + 1) < m →
        (P : Measure (ℕ → ℝ)).real {v |
          m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
            |v (i.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
              (i.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-m / 5) := by
  obtain ⟨β, A, hβ, hA, htails⟩ := detrended_clock_rank_tails_with_downward
  obtain ⟨B, hB, htop⟩ := detrended_clock_top_right_tail_fixed
  refine ⟨β, 2 * A + B, hβ, by positivity, ?_⟩
  intro s i m P hP hm
  let k := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let d := m * (i.val : ℝ) ^ (-(1 : ℝ) / 3)
  let a := k * (i.val : ℝ) ^ ((2 : ℝ) / 3)
  let r := -(a - d)
  have hi : 0 < (i.val : ℝ) := by exact_mod_cast i.pos
  have hlog : 0 < Real.log ((i.val : ℝ) + 1) := Real.log_pos (by linarith)
  have hmpos : 0 < m := lt_trans (mul_pos hβ hlog) hm
  have hpair := htails s i m P hP hm
  have hupper : (P : Measure (ℕ → ℝ)).real {v | r ≤ v (i.val - 1)} ≤
      (A + B) * Real.exp (-m / 5) := by
    by_cases hmoderate : m ≤ 5 * i.val
    · calc
        _ ≤ A * Real.exp (-m / 5) := hpair.2 hmoderate
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    · have hlarge : 5 * (i.val : ℝ) ≤ m := le_of_not_ge hmoderate
      have hscale := (dv_rigidity_count_scale_pi_bounds hi hmpos).2.2 hlarge
      change 2 * m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) / 5 ≤ r at hscale
      have hr : 0 ≤ r := le_trans (by positivity) hscale
      have hexponent := dv_rigidity_large_tail_exponent hi hlarge hscale
      -- Transfer ordering and coordinate atomlessness to the actual law.
      obtain ⟨Q, φ, hφ, hQ⟩ := exists_detrended_clock_subseq s
      have hPQ : P = Q := detrended_clock_readout_unique s P Q hP
        (fun _ _ rank hN => detrended_clock_subseq_readout s Q φ hφ hQ rank hN)
      have hord : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), StrictAnti v := by
        rw [hPQ]
        exact detrended_clock_subseq_strictAnti s Q φ hφ hQ
      have hnull : (P : Measure (ℕ → ℝ)) {v | v (i.val - 1) = r} = 0 := by
        rw [hPQ]
        exact detrended_clock_subseq_coordinate_atomless s Q φ hφ hQ (i.val - 1) r
      have hne : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)), v (i.val - 1) ≠ r := by
        apply ae_iff.mpr
        simpa only [Set.mem_ofPred_eq, not_not] using hnull
      have hsub : ∀ᵐ v ∂(P : Measure (ℕ → ℝ)),
          r ≤ v (i.val - 1) → r < v 0 := by
        filter_upwards [hord, hne] with v hv hne' h
        have hv' : r < v (i.val - 1) := lt_of_le_of_ne h (Ne.symm hne')
        exact lt_of_lt_of_le hv' (hv.antitone (Nat.zero_le _))
      -- The top particle estimate has exponent at least m / 5.
      have he : Real.exp (-(2 / 3 : ℝ) * r ^ ((3 : ℝ) / 2)) ≤
          Real.exp (-m / 5) := Real.exp_le_exp.mpr (by linarith)
      calc
        _ ≤ (P : Measure (ℕ → ℝ)).real {v | r < v 0} := by
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          exact hsub
        _ ≤ B * Real.exp (-(2 / 3 : ℝ) * r ^ ((3 : ℝ) / 2)) := htop s r P hr hP
        _ ≤ B * Real.exp (-m / 5) := mul_le_mul_of_nonneg_left he hB.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  -- The absolute event is contained in the union of the two nonstrict tails.
  calc
    _ ≤ (P : Measure (ℕ → ℝ)).real
        ({v | v (i.val - 1) ≤ -(a + d)} ∪ {v | r ≤ v (i.val - 1)}) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro v hv
      change d ≤ |v (i.val - 1) + a| at hv
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases le_abs.mp hv with h | h
      · right; dsimp [r]; linarith
      · left; linarith
    _ ≤ (P : Measure (ℕ → ℝ)).real {v | v (i.val - 1) ≤ -(a + d)} +
        (P : Measure (ℕ → ℝ)).real {v | r ≤ v (i.val - 1)} := measureReal_union_le _ _
    _ ≤ _ := by
      have hdown := hpair.1
      change (P : Measure (ℕ → ℝ)).real {v | v (i.val - 1) ≤ -(a + d)} ≤
        A * Real.exp (-m / 5) at hdown
      nlinarith [Real.exp_pos (-m / 5)]

/-- The absolute rank tail in Dauvergne–Virág Corollary 5.3, equations
(42)–(43), implies integrability and the corresponding per-rank expectation
bound through `dv_airy_rank_mean_of_normalized_tail`. -/
theorem detrended_clock_rank_mean_bound :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (s : ℝ) (i : ℕ+) (P : ProbabilityMeasure (ℕ → ℝ)),
        (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
            (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
              z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
        Integrable (fun v : ℕ → ℝ => v (i.val - 1)) (P : Measure _) ∧
        |(∫ v : ℕ → ℝ, v (i.val - 1) ∂(P : Measure _)) +
          (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (i.val : ℝ) ^ ((2 : ℝ) / 3)| ≤
          (β * Real.log (i.val + 1) + 5 * C) * (i.val : ℝ) ^ (-(1 : ℝ) / 3) := by
  obtain ⟨β, C, hβ, hC, htail⟩ := detrended_clock_rank_tail
  refine ⟨β, C, hβ, hC, ?_⟩
  intro s i P hP
  -- Specialize the absolute tail to the coordinate readout of the actual law.
  have hmean := dv_airy_rank_mean_of_normalized_tail
    (μ := (P : Measure (ℕ → ℝ))) i (fun v => v (i.val - 1))
    (measurable_pi_apply _) ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3)) β C
    (by positivity) hβ hC (fun m hm => htail s i m P hP hm)
  -- The helper's conclusion has exactly the literal coordinate expectation.
  simpa only using hmean

/-- The rank expectations have a uniform detrended error, from the actual
rectangular projection hypotheses and `detrended_clock_rank_mean_bound`
(Dauvergne–Virág Corollary 5.3, equations (42)–(43)). -/
theorem detrended_clock_rank_mean_uniform_bound :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ (s : ℝ) (i : ℕ+) (P : ProbabilityMeasure (ℕ → ℝ)),
        (∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
            (𝓝 (P.map (fun z (i : Fin (1 * r)) =>
              z (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) - s ^ 2)))) →
        Integrable (fun v : ℕ → ℝ => v (i.val - 1)) (P : Measure _) ∧
        |(∫ v : ℕ → ℝ, v (i.val - 1) ∂(P : Measure _)) +
          (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (i.val : ℝ) ^ ((2 : ℝ) / 3)| ≤
          3 * β + 5 * C := by
  obtain ⟨β, C, hβ, hC, hmean⟩ := detrended_clock_rank_mean_bound
  refine ⟨β, C, hβ, hC, ?_⟩
  intro s i P hP
  obtain ⟨hint, hbound⟩ := hmean s i P hP
  refine ⟨hint, ?_⟩
  have hi : 1 ≤ (i.val : ℝ) := by exact_mod_cast i.pos
  have hx : 0 ≤ (i.val : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have hlog : Real.log ((i.val : ℝ) + 1) ≤ 3 * (i.val : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((i.val : ℝ) + 1) ^ ((1 : ℝ) / 3) ≤
        (i.val : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
      have hroot : ((i.val : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = i.val := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (i.val : ℝ))]
        norm_num
      have hroot' : (((i.val : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ 3 = i.val + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      apply not_lt.mp
      intro h
      have hcubeSq : ((i.val : ℝ) ^ ((1 : ℝ) / 3) + 1) ^ 3 ≤
          (((i.val : ℝ) + 1) ^ ((1 : ℝ) / 3)) ^ 3 := by
        exact pow_le_pow_left₀ (by positivity) (le_of_lt h) 3
      nlinarith [sq_nonneg ((i.val : ℝ) ^ ((1 : ℝ) / 3))]
    have hpos : 0 < (i.val : ℝ) + 1 := by positivity
    have hlog' := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
    rw [show Real.log (((i.val : ℝ) + 1) ^ ((1 : ℝ) / 3)) =
      ((1 : ℝ) / 3) * Real.log ((i.val : ℝ) + 1) from Real.log_rpow hpos _] at hlog'
    have hlog' : Real.log ((i.val : ℝ) + 1) ≤
        3 * (((i.val : ℝ) + 1) ^ ((1 : ℝ) / 3) - 1) := by
      nlinarith
    calc
      _ ≤ 3 * (((i.val : ℝ) ^ ((1 : ℝ) / 3) + 1) - 1) := by nlinarith [hcube]
      _ = _ := by ring
  have hscale : (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos hi (by norm_num)
  have hprod : (β * Real.log ((i.val : ℝ) + 1) + 5 * C) *
      (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤ 3 * β + 5 * C := by
    have hlogterm : β * Real.log ((i.val : ℝ) + 1) *
        (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤ 3 * β := by
      have hcancel : (i.val : ℝ) ^ ((1 : ℝ) / 3) *
          (i.val : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add (by positivity : 0 < (i.val : ℝ))]
        norm_num
      calc
        _ ≤ β * (3 * (i.val : ℝ) ^ ((1 : ℝ) / 3)) * (i.val : ℝ) ^ (-(1 : ℝ) / 3) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hβ.le)
            (Real.rpow_nonneg (by positivity : 0 ≤ (i.val : ℝ)) (-(1 : ℝ) / 3))
        _ = β * (3 * ((i.val : ℝ) ^ ((1 : ℝ) / 3) *
            (i.val : ℝ) ^ (-(1 : ℝ) / 3))) := by ring
        _ = 3 * β := by rw [hcancel]; ring
    have hcterm : 5 * C * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤ 5 * C := by
      calc
        _ ≤ 5 * C * 1 := mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = _ := by ring
    nlinarith [hlogterm, hcterm]
  exact hbound.trans hprod

end PathLaws.DL
