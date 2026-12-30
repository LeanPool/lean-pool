/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAirySameLawClockReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryWindowJammedInjection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVRigidityCountScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # DV airy rank window incidence -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage
open PathLaws.LastPassage.AiryBridgeGraph

/-- The actual padded path law supplies the rank and interval jammed tails on
one centered path witness. This applies `actual_padded_singleton_clock_readout`
and `exists_actual_centered_path_interval_source` to the bounds
`detrended_clock_rank_tail` (DV Corollary 5.3) and
`actual_airy_interval_jammed_tail` (DV Proposition 5.7). -/
theorem actual_centered_path_rank_jammed_readout :
    ∃ β C d : ℝ, 0 < β ∧ 0 < C ∧ 0 < d ∧
    ∀ (P : ProbabilityMeasure LineEnsemble)
      (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
        ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
          Tendsto (orderedRectangleLaw y rank hN) atTop
            (𝓝 (P.map (fun f (i : Fin (k * r)) =>
              f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                (y (finProdFinEquiv.symm i).1)))))
      (s : ℝ),
    ∃ μ : Measure (PathLaws.LastPassage.AiryIntervalSource s),
      μ.map Subtype.val = (P : Measure LineEnsemble).map
        (fun L j => L j + ContinuousMap.const ℝ (s ^ 2)) ∧
      IsProbabilityMeasure μ ∧
      μ.map (fun L j => L.val j s) =
        ((P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) :
          Measure (ℕ → ℝ)) ∧
      (∀ (i : ℕ+) (m : ℝ), β * Real.log ((i.val : ℝ) + 1) < m →
        ((P.map (fun L j => L j s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) :
          Measure (ℕ → ℝ)).real {v |
          m * (i.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
            |v (i.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
              (i.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ C * Real.exp (-m / 5)) ∧
      (∀ (a L δ T : ℝ) (ha : 1 ≤ a) (hL : 0 < L) (hδ : 0 < δ)
        (hT : 0 < T),
        let hac : -a ≤ -a + L := by linarith
        let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
        ν {z | T < (coordinateJammed z.2.val δ : ℝ)} ≤
          ENNReal.ofReal (2 * Real.exp (-d * T / (1 + a ^ 2 * δ ^ 3 * L)))) := by
  obtain ⟨β, C, hβ, hC, hrank⟩ := detrended_clock_rank_tail
  obtain ⟨d, hd, hjam⟩ := actual_airy_interval_jammed_tail
  refine ⟨β, C, d, hβ, hC, hd, ?_⟩
  intro P hrect s
  -- The interval source retains the full centered path law and the clock law.
  obtain ⟨μ, hclock, hpath, hprob⟩ :=
    exists_actual_centered_path_interval_source P hrect s
  let : IsProbabilityMeasure μ := hprob
  have hread := actual_padded_singleton_clock_readout P hrect s
  refine ⟨μ, hpath, hprob, hclock, ?_, ?_⟩
  · intro i m hm
    exact hrank s i m _ hread hm
  · intro a L δ T ha hL hδ hT
    exact hjam s a L δ T ha hL hδ hT _ hread μ hclock

private theorem rank_window_scales {H : ℝ} (hH : 1 ≤ H) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (k i j : ℝ), 1 ≤ k → 1 ≤ j → j ≤ i → i ≤ 2 * k →
      k ^ ((1 : ℝ) / 7) ≤ i → i - j ≤ H * k ^ ((1 : ℝ) / 7) →
      let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
      let u := k ^ ((1 : ℝ) / 14)
      let a := κ * i ^ ((2 : ℝ) / 3) + u * i ^ (-(1 : ℝ) / 3)
      let L := A * k ^ ((8 : ℝ) / 7) / a ^ 2
      let δ := k ^ (-(8 : ℝ) / 21)
      1 ≤ a ∧ 0 < L ∧
        a - κ * j ^ ((2 : ℝ) / 3) + u * j ^ (-(1 : ℝ) / 3) ≤ L ∧
        a ^ 2 * δ ^ 3 * L = A := by
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let B := (2 * H) ^ ((1 : ℝ) / 3)
  let D := κ * H + 2 * B
  have hκ : 1 ≤ κ := by
    rw [← Real.one_rpow ((2 : ℝ) / 3)]
    exact Real.rpow_le_rpow zero_le_one (by linarith [Real.pi_gt_three]) (by norm_num)
  have hB : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hD : 0 < D := add_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  let A := 2 * (κ + 1) ^ 2 * D
  have hA : 0 < A := by positivity
  refine ⟨A, hA, ?_⟩
  intro k i j hk hj hji hik hKi hwindow
  dsimp only
  let K := k ^ ((1 : ℝ) / 7)
  let u := k ^ ((1 : ℝ) / 14)
  let a := κ * i ^ ((2 : ℝ) / 3) + u * i ^ (-(1 : ℝ) / 3)
  let L := A * k ^ ((8 : ℝ) / 7) / a ^ 2
  let δ := k ^ (-(8 : ℝ) / 21)
  change 1 ≤ a ∧ 0 < L ∧
    a - κ * j ^ ((2 : ℝ) / 3) + u * j ^ (-(1 : ℝ) / 3) ≤ L ∧
    a ^ 2 * δ ^ 3 * L = A
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < j := by linarith
  have hi1 : 1 ≤ i := hj.trans hji
  have hi0 : 0 < i := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hk0 _
  have hK : 0 < K := Real.rpow_pos_of_pos hk0 _
  have huK : u ≤ K := Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have ha1 : 1 ≤ a := by
    have hipow : 1 ≤ i ^ ((2 : ℝ) / 3) := Real.one_le_rpow hi1 (by norm_num)
    exact (one_le_mul_of_one_le_of_one_le hκ hipow).trans
      (le_add_of_nonneg_right (mul_nonneg hu.le (Real.rpow_nonneg hi0.le _)))
  have ha : 0 < a := by linarith
  have hL : 0 < L := by positivity
  -- The depth is at most (κ + 1)i^(2/3), as in DV (73).
  have hi_scale : i * i ^ (-(1 : ℝ) / 3) = i ^ ((2 : ℝ) / 3) := by
    calc
      i * i ^ (-(1 : ℝ) / 3) = i ^ (1 : ℝ) * i ^ (-(1 : ℝ) / 3) := by
        rw [Real.rpow_one]
      _ = i ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hi0]; norm_num
  have ha_upper : a ≤ (κ + 1) * i ^ ((2 : ℝ) / 3) := by
    unfold a
    rw [add_mul, one_mul, ← hi_scale]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (huK.trans hKi)
      (Real.rpow_nonneg hi0.le _))
  -- Bound the error at rank j, splitting according to the size of i.
  have hshift : u * j ^ (-(1 : ℝ) / 3) ≤ B * K * i ^ (-(1 : ℝ) / 3) := by
    have hH0 : 0 ≤ 2 * H := by linarith
    by_cases hsmall : i ≤ 2 * H * K
    · have hjpow : j ^ (-(1 : ℝ) / 3) ≤ 1 := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos zero_lt_one hj (by norm_num : -(1 : ℝ) / 3 ≤ 0)
      have hipow : i ^ ((1 : ℝ) / 3) ≤ B * k ^ ((1 : ℝ) / 21) := by
        calc
          i ^ ((1 : ℝ) / 3) ≤ (2 * H * K) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hi0.le hsmall (by norm_num)
          _ = B * k ^ ((1 : ℝ) / 21) := by
            rw [Real.mul_rpow hH0 hK.le, ← Real.rpow_mul hk0.le]
            norm_num [B, K]
      have hprod : u * i ^ ((1 : ℝ) / 3) ≤ B * K := by
        calc
          u * i ^ ((1 : ℝ) / 3) ≤ u * (B * k ^ ((1 : ℝ) / 21)) :=
            mul_le_mul_of_nonneg_left hipow hu.le
          _ = B * k ^ ((5 : ℝ) / 42) := by
            rw [mul_left_comm, show u = k ^ ((1 : ℝ) / 14) from rfl, ← Real.rpow_add hk0]
            norm_num
          _ ≤ B * K := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hk (by norm_num)) hB.le
      have hcancel : i ^ ((1 : ℝ) / 3) * i ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hi0]
        norm_num
      calc
        u * j ^ (-(1 : ℝ) / 3) ≤ u := mul_le_of_le_one_right hu.le hjpow
        _ = (u * i ^ ((1 : ℝ) / 3)) * i ^ (-(1 : ℝ) / 3) := by
          rw [mul_assoc, hcancel, mul_one]
        _ ≤ B * K * i ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hi0.le _)
    · have hjhalf : i / 2 ≤ j := by linarith [lt_of_not_ge hsmall]
      have hjpow : j ^ (-(1 : ℝ) / 3) ≤ (i / 2) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hjhalf (by norm_num)
      have hhalf : (i / 2) ^ (-(1 : ℝ) / 3) =
          (2 : ℝ) ^ ((1 : ℝ) / 3) * i ^ (-(1 : ℝ) / 3) := by
        rw [Real.div_rpow hi0.le (by norm_num)]
        rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
          Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
        rw [div_inv_eq_mul, mul_comm]
      have htwo : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ B :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      calc
        u * j ^ (-(1 : ℝ) / 3) ≤ K * ((i / 2) ^ (-(1 : ℝ) / 3)) :=
          mul_le_mul huK hjpow (Real.rpow_nonneg hj0.le _) hK.le
        _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * K * i ^ (-(1 : ℝ) / 3) := by
          rw [hhalf]; ring
        _ ≤ B * K * i ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hK.le)
            (Real.rpow_nonneg hi0.le _)
  have hspread : κ * (i ^ ((2 : ℝ) / 3) - j ^ ((2 : ℝ) / 3)) ≤
      κ * H * K * i ^ (-(1 : ℝ) / 3) := by
    rw [mul_assoc κ H K, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((dv_rank_window_width i j hi0 hj0.le hji).trans
        (mul_le_mul_of_nonneg_right hwindow (Real.rpow_nonneg hi0.le _))) (by linarith)
  have hshift_i : u * i ^ (-(1 : ℝ) / 3) ≤ B * K * i ^ (-(1 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hj0 hji (by norm_num)) hu.le).trans hshift
  have hwidth : a - κ * j ^ ((2 : ℝ) / 3) + u * j ^ (-(1 : ℝ) / 3) ≤
      D * K * i ^ (-(1 : ℝ) / 3) := by
    dsimp only [a, D]
    linarith only [hspread, hshift, hshift_i]
  -- Compare this upper bound with the interval length in DV (72)–(74).
  have hL_lower : D * K * i ^ (-(1 : ℝ) / 3) ≤ L := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).2
    have hpow : i ^ (-(1 : ℝ) / 3) * (i ^ ((2 : ℝ) / 3)) ^ 2 = i := by
      rw [← Real.rpow_mul_natCast hi0.le, ← Real.rpow_add hi0]
      norm_num
    calc
      D * K * i ^ (-(1 : ℝ) / 3) * a ^ 2 ≤
          D * K * i ^ (-(1 : ℝ) / 3) * ((κ + 1) * i ^ ((2 : ℝ) / 3)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha_upper _) (by positivity)
      _ = (κ + 1) ^ 2 * D * K * (i ^ (-(1 : ℝ) / 3) * (i ^ ((2 : ℝ) / 3)) ^ 2) := by
        rw [mul_pow]
        ring
      _ = (κ + 1) ^ 2 * D * K * i := by rw [hpow]
      _ ≤ (κ + 1) ^ 2 * D * K * (2 * k) := mul_le_mul_of_nonneg_left hik (by positivity)
      _ = A * k ^ ((8 : ℝ) / 7) := by
        have hKk : K * k = k ^ ((8 : ℝ) / 7) := by
          dsimp only [K]
          rw [← Real.rpow_add_one hk0.ne']
          norm_num
        rw [← hKk]
        dsimp only [A]
        ring
  refine ⟨ha1, hL, hwidth.trans hL_lower, ?_⟩
  -- At γ = 4/21 the spacing cubed cancels the entire k^(8/7) factor.
  have hcancel : δ ^ 3 * k ^ ((8 : ℝ) / 7) = 1 := by
    dsimp only [δ]
    rw [← Real.rpow_mul_natCast hk0.le, ← Real.rpow_add hk0]
    norm_num
  change a ^ 2 * δ ^ 3 * (A * k ^ ((8 : ℝ) / 7) / a ^ 2) = A
  rw [← mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero 2 ha.ne')).2
  calc
    a ^ 2 * δ ^ 3 * (A * k ^ ((8 : ℝ) / 7)) =
        a ^ 2 * A * (δ ^ 3 * k ^ ((8 : ℝ) / 7)) := by ring
    _ = A * a ^ 2 := by rw [hcancel, mul_one, mul_comm]

private theorem eventually_rank_window_log_lt {β : ℝ} (hβ : 0 < β) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ i : ℕ, i ≤ 2 * k →
      β * Real.log ((i : ℝ) + 1) < (k : ℝ) ^ ((1 : ℝ) / 14) := by
  -- Bound all log(i + 1) by log(3k), then use log = o(rpow).
  have hbound := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 14 by norm_num)).bound
    (show 0 < 1 / (6 * β) by positivity)
  have htop : Tendsto (fun k : ℕ => 3 * (k : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).2
      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually hbound)
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro k hk i hi
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left 1 N).trans hk
  have hi' : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hi
  have hki : (i : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog := hN k ((le_max_right 1 N).trans hk)
  change ‖Real.log (3 * (k : ℝ))‖ ≤
    1 / (6 * β) * ‖(3 * (k : ℝ)) ^ ((1 : ℝ) / 14)‖ at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hlog
  have hpow : (3 * (k : ℝ)) ^ ((1 : ℝ) / 14) ≤ 3 * (k : ℝ) ^ ((1 : ℝ) / 14) := by
    rw [Real.mul_rpow (by norm_num) hkpos.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hkpos.le _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (1 : ℝ) / 14 ≤ 1)
  have hscaled := mul_le_mul_of_nonneg_left
    (hlog.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hβ.le
  have heq : β * (1 / (6 * β) * (3 * (k : ℝ) ^ ((1 : ℝ) / 14))) =
      (k : ℝ) ^ ((1 : ℝ) / 14) / 2 := by field_simp; norm_num
  rw [heq] at hscaled
  exact ((mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hki) hβ.le).trans
    hscaled).trans_lt (half_lt_self (Real.rpow_pos_of_pos hkpos _))

private def centerAt (s : ℝ) (L : LineEnsemble) : LineEnsemble :=
  fun q => L q + ContinuousMap.const ℝ (s ^ 2)

private theorem measurable_centerAt (s : ℝ) : Measurable (centerAt s) :=
  Measurable.of_eval fun q => (measurable_pi_apply q).add measurable_const

private theorem measurableSet_clock_support (s : ℝ) :
    MeasurableSet {L : LineEnsemble |
      StrictAnti (fun q => L q s) ∧ Tendsto (fun q => L q s) atTop atBot} := by
  have he (q : ℕ) : Measurable (fun L : LineEnsemble => L q s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply q)
  have hanti : MeasurableSet {L : LineEnsemble | StrictAnti (fun q => L q s)} := by
    simp only [StrictAnti, Set.ofPred_forall, imp_iff_not_or, Set.ofPred_or]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.union ?_ (measurableSet_lt (he j) (he i))
    by_cases h : i < j <;> simp [h]
  have hbot (L : LineEnsemble) : Tendsto (fun q => L q s) atTop atBot ↔
      ∀ n : ℕ, ∃ N : ℕ, ∀ q : ℕ, N ≤ q → L q s ≤ -(n : ℝ) := by
    rw [tendsto_atTop_atBot]
    refine ⟨fun h n => h _, fun h x => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    obtain ⟨N, hN⟩ := h n
    exact ⟨N, fun q hq => (hN q hq).trans (by linarith)⟩
  have hdown : MeasurableSet {L : LineEnsemble | Tendsto (fun q => L q s) atTop atBot} := by
    simp only [hbot, Set.ofPred_forall, Set.ofPred_exists, imp_iff_not_or, Set.ofPred_or]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun q => MeasurableSet.union ?_
        (measurableSet_le (he q) measurable_const)
    by_cases h : N ≤ q <;> simp [h]
  exact hanti.inter hdown

private theorem clock_window_bad_event (P : ProbabilityMeasure LineEnsemble)
    (s a L δ T u J R : ℝ) (hL : 0 < L) (hJ : 0 ≤ J)
    (μ : Measure (AiryIntervalSource s))
    (hpath : μ.map Subtype.val = (P : Measure LineEnsemble).map (centerAt s))
    (j i : ℕ+)
    (hrank : ∀ q : ℕ+, q = j ∨ q = i →
      ((P.map (fun X r => X r s + s ^ 2) : ProbabilityMeasure (ℕ → ℝ)) :
        Measure (ℕ → ℝ)).real {v | u * (q.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
          |v (q.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            (q.val : ℝ) ^ ((2 : ℝ) / 3)|} ≤ R)
    (hjam : let hab : -a ≤ -a + L := le_add_of_nonneg_right hL.le
      (μ.map (intervalConfiguration s (-a) (-a + L) hab))
        {z | T < (coordinateJammed z.2.val δ : ℝ)} ≤ ENNReal.ofReal J) :
    ∃ B : Set LineEnsemble, MeasurableSet B ∧ (P : Measure LineEnsemble).real B ≤ J + R + R ∧
      (∀ᵐ X ∂(P : Measure LineEnsemble), centerAt s X ∈
        {Y : LineEnsemble | StrictAnti (fun q => Y q s) ∧
          Tendsto (fun q => Y q s) atTop atBot}) ∧
      ∀ (X : LineEnsemble) (hX : StrictAnti (fun q => centerAt s X q s) ∧
          Tendsto (fun q => centerAt s X q s) atTop atBot), X ∉ B →
        (coordinateJammed
          (intervalConfiguration s (-a) (-a + L) (le_add_of_nonneg_right hL.le)
            ⟨centerAt s X, hX⟩).2.val δ : ℝ)
            ≤ T ∧
        ∀ q : ℕ+, q = j ∨ q = i →
          |X (q.val - 1) s + s ^ 2 + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            (q.val : ℝ) ^ ((2 : ℝ) / 3)| < u * (q.val : ℝ) ^ (-(1 : ℝ) / 3) := by
  classical
  let hab : -a ≤ -a + L := le_add_of_nonneg_right hL.le
  let c := intervalConfiguration s (-a) (-a + L) hab
  let F : Set (IntervalConfiguration (-a) (-a + L)) := {z | T < (coordinateJammed z.2.val δ : ℝ)}
  have hF : MeasurableSet F :=
    measurableSet_lt measurable_const ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_configurationJammed δ))
  have hc : Measurable c := measurable_intervalConfiguration s _ _ hab
  -- Represent the subtype excursion as the preimage of a measurable centered-path event.
  obtain ⟨G, hG, hGpre⟩ :=
    MeasurableSpace.measurableSet_comap.1 (hF.preimage hc :
      MeasurableSet[MeasurableSpace.comap Subtype.val inferInstance] (c ⁻¹' F))
  let E := centerAt s ⁻¹' G
  have hE : MeasurableSet E := hG.preimage (measurable_centerAt s)
  have hjamE : (P : Measure LineEnsemble).real E ≤ J := by
    calc
      (P : Measure LineEnsemble).real E = ((P : Measure LineEnsemble).map (centerAt s)).real G :=
        (map_measureReal_apply (measurable_centerAt s) hG).symm
      _ = (μ.map c).real F := by
        rw [← hpath, map_measureReal_apply measurable_subtypeVal hG, hGpre,
          map_measureReal_apply hc hF]
      _ ≤ J := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hjam).trans_eq (ENNReal.toReal_ofReal hJ)
  -- The full centered-path marginal gives conull support on the original path law.
  have hsupport : ∀ᵐ X ∂(P : Measure LineEnsemble), centerAt s X ∈
      {Y : LineEnsemble | StrictAnti (fun q => Y q s) ∧
        Tendsto (fun q => Y q s) atTop atBot} := by
    refine (ae_map_iff (measurable_centerAt s).aemeasurable (measurableSet_clock_support s)).1 ?_
    rw [← hpath]
    exact (ae_map_iff measurable_subtypeVal.aemeasurable (measurableSet_clock_support s)).2
      (Eventually.of_forall fun Z => Z.property)
  -- Pull each rank failure back by the actual detrended evaluation.
  let e : LineEnsemble → ℕ → ℝ := fun X q => X q s + s ^ 2
  have he : Measurable e := Measurable.of_eval fun q =>
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply q)).add measurable_const
  let D (q : ℕ+) : Set (ℕ → ℝ) := {v | u * (q.val : ℝ) ^ (-(1 : ℝ) / 3) ≤
    |v (q.val - 1) + (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * (q.val : ℝ) ^ ((2 : ℝ) / 3)|}
  have hD (q : ℕ+) : MeasurableSet (D q) :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply _).add measurable_const))
  have hmass (q : ℕ+) (hq : q = j ∨ q = i) : (P : Measure LineEnsemble).real (e ⁻¹' D q) ≤ R := by
    rw [← map_measureReal_apply he (hD q)]
    exact hrank q hq
  refine ⟨(E ∪ e ⁻¹' D j) ∪ e ⁻¹' D i, (hE.union ((hD j).preimage he)).union
    ((hD i).preimage he), ?_, hsupport, ?_⟩
  · exact (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hjamE (hmass j (Or.inl rfl))))
      (hmass i (Or.inr rfl)))
  · intro X hX hnot
    constructor
    · apply le_of_not_gt
      intro hjamX
      have hmem : (⟨centerAt s X, hX⟩ : AiryIntervalSource s) ∈ c ⁻¹' F := hjamX
      rw [← hGpre] at hmem
      exact hnot (Or.inl (Or.inl hmem))
    · intro q hq
      apply lt_of_not_ge
      intro hrankX
      rcases hq with rfl | rfl
      · exact hnot (Or.inl (Or.inr hrankX))
      · exact hnot (Or.inr hrankX)

/-- The selected incident count from DOV Proposition P:edge-spread defines a
measurable excursion by `AiryBridgeGraph.measurable_observations` and
`AiryBridgeGraph.measurable_incident` on the full observation graph. -/
theorem measurableSet_airy_rank_window_incident {k ℓ : ℕ} (t δ M : ℝ)
    (cell : Fin ℓ) (S : Finset (Fin (2 * k))) :
    let x := observations (2 * k) ℓ t
    MeasurableSet {X | M < ((S.filter (fun q => incident δ (x X) (q, cell) = true)).card : ℝ)} := by
  classical
  dsimp only
  let b (X : LineEnsemble) (q : Fin (2 * k)) := incident δ (observations (2 * k) ℓ t X) (q, cell)
  have hb : Measurable b := Measurable.of_eval fun q =>
    (measurable_pi_apply (q, cell)).comp ((measurable_incident δ).comp
      (measurable_observations (2 * k) ℓ t))
  let F (v : Fin (2 * k) → Bool) : ℝ := (S.filter (fun q => v q = true)).card
  exact measurableSet_lt measurable_const ((measurable_of_countable F).comp hb)

/-- DV Proposition 7.4, (69)–(74), at the DOV Step 3 spacing
`γ = 4/21`. In each cell, selected ranks whose full-grid neighbors stay in
the padded rank window have an exponential incidence tail, with a separate
rigidity error. The two clock laws are marginals of the same Airy path law. -/
theorem airy_rank_window_incident_tail (H : ℝ) (hH : 1 ≤ H) :
    ∃ (C d : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < d ∧
      ∀ (P : ProbabilityMeasure LineEnsemble),
        (hrect : ∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
          ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
            Tendsto (orderedRectangleLaw y rank hN) atTop
              (𝓝 (P.map (fun f (i : Fin (k * r)) =>
                f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
                  (y (finProdFinEquiv.symm i).1))))) →
        ∀ (k : ℕ), k₀ ≤ k → ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (t : ℝ), 0 < t →
        ∀ (cell : Fin ℓ) (S : Finset (Fin (2 * k))) (j i : ℕ),
          1 ≤ j → j ≤ i → i ≤ 2 * k → (k : ℝ) ^ ((1 : ℝ) / 7) ≤ (i : ℝ) →
          (i : ℝ) - (j : ℝ) ≤ H * (k : ℝ) ^ ((1 : ℝ) / 7) →
          (∀ q ∈ S, ∀ w : Fin (2 * k),
            w.val = q.val ∨ w.val + 1 = q.val ∨ q.val + 1 = w.val →
              j ≤ w.val + 1 ∧ w.val + 1 ≤ i) →
          ∀ M : ℝ, 0 < M →
            let x := observations (2 * k) ℓ t
            let δ := (k : ℝ) ^ (-(8 : ℝ) / 21)
            (P : Measure LineEnsemble).real
              {X | M < ((S.filter (fun q => incident δ (x X) (q, cell) = true)).card : ℝ)} ≤
              C * Real.exp (-d * M) + C * Real.exp (-(k : ℝ) ^ ((1 : ℝ) / 14) / 5) := by
  classical
  obtain ⟨β, C₀, d₀, hβ, hC₀, hd₀, hread⟩ := actual_centered_path_rank_jammed_readout
  obtain ⟨A, hA, hscales⟩ := rank_window_scales hH
  obtain ⟨k₀, hk₀, hlog⟩ := eventually_rank_window_log_lt hβ
  let C := max 4 (4 * C₀)
  let d := d₀ / (1 + A) / 2
  refine ⟨C, d, k₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), by positivity, ?_⟩
  intro P hrect k hk ℓ _ t _ cell S j i hj hji hi hKi hwidth hneighbors M hM
  dsimp only
  let x := observations (2 * k) ℓ t
  let δ := (k : ℝ) ^ (-(8 : ℝ) / 21)
  let κ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  let u := (k : ℝ) ^ ((1 : ℝ) / 14)
  let a := κ * (i : ℝ) ^ ((2 : ℝ) / 3) + u * (i : ℝ) ^ (-(1 : ℝ) / 3)
  let L := A * (k : ℝ) ^ ((8 : ℝ) / 7) / a ^ 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk₀.trans hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hδ : 0 < δ := Real.rpow_pos_of_pos hkpos _
  obtain ⟨ha, hL, hupper, hcal⟩ := hscales k i j hk1 (by exact_mod_cast hj)
    (by exact_mod_cast hji) (by exact_mod_cast hi) hKi hwidth
  change 1 ≤ a at ha
  change 0 < L at hL
  change a - κ * (j : ℝ) ^ ((2 : ℝ) / 3) + u * (j : ℝ) ^ (-(1 : ℝ) / 3) ≤ L at hupper
  change a ^ 2 * δ ^ 3 * L = A at hcal
  let hab : -a ≤ -a + L := le_add_of_nonneg_right hL.le
  let j' : ℕ+ := ⟨j, by omega⟩
  let i' : ℕ+ := ⟨i, by omega⟩
  -- Use the actual centered path law at both endpoints of this cell.
  let node (r : Fin 2) : Fin (ℓ + 1) :=
    if r = 0 then ⟨cell.val, by omega⟩ else ⟨cell.val + 1, by omega⟩
  let s (r : Fin 2) := meshTime t ℓ (node r)
  have hlaws (r : Fin 2) := hread P hrect (s r)
  choose μ hpath _hprob _hclock hrank hjam using hlaws
  have hqlog (q : ℕ+) (hq : q = j' ∨ q = i') : β * Real.log ((q.val : ℝ) + 1) < u := by
    apply hlog k hk q.val
    rcases hq with rfl | rfl
    · exact hji.trans hi
    · exact hi
  -- Calibrate DV Proposition 5.7 at M/2 using a² δ³ L = A.
  let J := 2 * Real.exp (-d * M)
  let R := C₀ * Real.exp (-u / 5)
  have htail (r : Fin 2) :
      ((μ r).map (intervalConfiguration (s r) (-a) (-a + L) hab))
        {z | M / 2 < (coordinateJammed z.2.val δ : ℝ)} ≤ ENNReal.ofReal J := by
    have h := hjam r a L δ (M / 2) ha hL hδ (half_pos hM)
    dsimp only at h
    rw [hcal] at h
    have hexp : -d₀ * (M / 2) / (1 + A) = -d * M := by dsimp only [d]; ring
    rwa [hexp] at h
  have hbad (r : Fin 2) := clock_window_bad_event P (s r) a L δ (M / 2) u J R hL
    (by positivity) (μ r) (hpath r) j' i'
    (fun q hq => hrank r q u (hqlog q hq)) (htail r)
  choose B _hB hmass hgood hnotbad using hbad
  have hall : ∀ᵐ X ∂(P : Measure LineEnsemble), ∀ r : Fin 2,
      StrictAnti (fun q => centerAt (s r) X q (s r)) ∧
        Tendsto (fun q => centerAt (s r) X q (s r)) atTop atBot := ae_all_iff.2 hgood
  -- On the conull support, absence of both bad events confines all the
  -- indicated ranks and bounds both jammed counts by M/2.
  have hsubset : {X | M <
        ((S.filter (fun q => incident δ (x X) (q, cell) = true)).card : ℝ)}
      ≤ᵐ[(P : Measure LineEnsemble)] (B 0 ∪ B 1) := by
    filter_upwards [hall] with X hX
    intro hlarge
    by_contra hbadX
    have hg (r : Fin 2) : X ∉ B r := by
      fin_cases r
      · exact fun h => hbadX (Or.inl h)
      · exact fun h => hbadX (Or.inr h)
    let Z (r : Fin 2) : AiryIntervalSource (s r) := ⟨centerAt (s r) X, hX r⟩
    have hconfined (r : Fin 2) (w : Fin (2 * k))
        (hw : j ≤ w.val + 1 ∧ w.val + 1 ≤ i) :
        (Z r).val w.val (s r) ∈ Icc (-a) (-a + L) := by
      have hrig := (hnotbad r X (hX r) (hg r)).2
      have hlo := (abs_lt.mp (hrig i' (Or.inr rfl))).1
      have hhi := (abs_lt.mp (hrig j' (Or.inl rfl))).2
      change -(u * (i : ℝ) ^ (-(1 : ℝ) / 3)) <
        X (i - 1) (s r) + s r ^ 2 + κ * (i : ℝ) ^ ((2 : ℝ) / 3) at hlo
      change X (j - 1) (s r) + s r ^ 2 + κ * (j : ℝ) ^ ((2 : ℝ) / 3) <
        u * (j : ℝ) ^ (-(1 : ℝ) / 3) at hhi
      have hlow : -a ≤ (Z r).val (i - 1) (s r) := by
        change -a ≤ X (i - 1) (s r) + s r ^ 2
        dsimp only [a]
        linarith only [hlo]
      have hhigh : (Z r).val (j - 1) (s r) ≤ -a + L := by
        change X (j - 1) (s r) + s r ^ 2 ≤ -a + L
        linarith only [hhi, hupper]
      exact ⟨hlow.trans ((Z r).property.1.antitone (by omega : w.val ≤ i - 1)),
        ((Z r).property.1.antitone (by omega : j - 1 ≤ w.val)).trans hhigh⟩
    -- Keep both adjacent-rank cases of the full graph, including neighbors outside S.
    have hfit (p q : Fin (2 * k)) (hp : p ∈ S)
        (he : adjacency δ (x X) (p, cell) (q, cell) = true) :
        ∃ r : Fin 2, |x X p (node r) - x X q (node r)| ≤ δ ∧
          (Z r).val p.val (s r) ∈ Icc (-a) (-a + L) ∧
          (Z r).val q.val (s r) ∈ Icc (-a) (-a + L) := by
      have hedge : (q.val + 1 = p.val ∨ p.val + 1 = q.val) ∧
          ∃ r : Fin 2, |x X p (node r) - x X q (node r)| ≤ δ := by
        have h1 : (1 : Fin 2) ≠ 0 := by decide
        rcases (of_decide_eq_true he).2 with ⟨hpq, hleft | hright⟩ | ⟨hqp, hleft | hright⟩
        · exact ⟨Or.inr hpq, 0, by simpa only [node, ite_eq_left rfl] using hleft⟩
        · exact ⟨Or.inr hpq, 1, by simpa only [node, ite_eq_right h1] using hright⟩
        · exact ⟨Or.inl hqp, 0, by simpa only [node, ite_eq_left rfl, abs_sub_comm] using hleft⟩
        · exact ⟨Or.inl hqp, 1, by simpa only [node, ite_eq_right h1, abs_sub_comm] using hright⟩
      obtain ⟨hadj, r, hgap⟩ := hedge
      exact ⟨r, hgap, hconfined r p (hneighbors p hp p (Or.inl rfl)),
        hconfined r q (hneighbors p hp q (Or.inr hadj))⟩
    have hcount := airy_window_incident_le_two_jammed (x X) cell S s (fun r => s r ^ 2)
      (fun _ => -a) (fun _ => -a + L) (fun _ => hab) Z (by intro r q; rfl) hfit
    have hcount' := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast at hcount'
    have hsum := add_le_add (hnotbad 0 X (hX 0) (hg 0)).1 (hnotbad 1 X (hX 1) (hg 1)).1
    change M < ((S.filter (fun q => incident δ (x X) (q, cell) = true)).card : ℝ) at hlarge
    linarith only [hlarge, hcount', hsum]
  -- The two jammed tails and the four rank tails give the claimed real bound.
  calc
    _ ≤ (P : Measure LineEnsemble).real (B 0 ∪ B 1) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
    _ ≤ (J + R + R) + (J + R + R) :=
      (measureReal_union_le _ _).trans (add_le_add (hmass 0) (hmass 1))
    _ = 4 * Real.exp (-d * M) + (4 * C₀) * Real.exp (-u / 5) := by
      dsimp only [J, R]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end PathLaws.DL
