/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeGlobalCoercivity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicCellTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Continuum landscape global parabolic bound -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PathLaws.DL

local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}

private def dyadicRadius (n : ℕ) : ℝ := 2 ^ (n + 1)

private theorem two_le_dyadicRadius (n : ℕ) : 2 ≤ dyadicRadius n := by
  rw [dyadicRadius, pow_succ]
  exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

-- Split the shell exponent between geometric summability and the tail in m.
private theorem dyadic_box_excursion_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Ω → ℝ) (A a m : ℝ) (hA : 0 ≤ A) (hm : 0 < m)
    (hlarge : 13 ≤ (a / 2) * m ^ ((3 : ℝ) / 2)) (n : ℕ)
    (htail : ∀ r : ℝ, 0 < r → μ.real {ω | r < H ω} ≤
      A * (dyadicRadius n)^12 * Real.exp (-a * r ^ ((3 : ℝ) / 2))) :
    μ.real {ω | m < H ω / (Real.log (dyadicRadius n)) ^ ((2 : ℝ) / 3)} ≤
      A * Real.exp (-(a * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2)) *
        ((1 : ℝ) / 2) ^ (n + 1) := by
  let b := dyadicRadius n
  have hb : 2 ≤ b := two_le_dyadicRadius n
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hlog : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb
  have hlpos : 0 < Real.log b := (Real.log_pos (by norm_num)).trans_le hlog
  have hw : 0 < (Real.log b) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlpos _
  have hevent : {ω | m < H ω / (Real.log b) ^ ((2 : ℝ) / 3)} =
      {ω | m * (Real.log b) ^ ((2 : ℝ) / 3) < H ω} := by
    ext ω
    exact lt_div_iff₀ hw
  have hpow : ((Real.log b) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = Real.log b := by
    rw [← Real.rpow_mul hlpos.le, show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hpoly : b ^ (12 : ℕ) = Real.exp (12 * Real.log b) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hbpos]
  have hgeom : Real.exp (-Real.log b) = ((1 : ℝ) / 2) ^ (n + 1) := by
    rw [Real.exp_neg, Real.exp_log hbpos]
    change ((2 : ℝ) ^ (n + 1))⁻¹ = _
    rw [one_div, inv_pow]
  have hsplit : (12 - a * m ^ ((3 : ℝ) / 2)) * Real.log b ≤
      -(a * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2) - Real.log b := by
    have hfirst := mul_le_mul_of_nonneg_right hlarge hlpos.le
    have hsecond := mul_le_mul_of_nonneg_left hlog (show 0 ≤ a / 2 * m ^ ((3 : ℝ) / 2) by
      linarith only [hlarge])
    linarith only [hfirst, hsecond]
  change μ.real {ω | m < H ω / (Real.log b) ^ ((2 : ℝ) / 3)} ≤ _
  rw [hevent]
  calc
    _ ≤ A * b^12 * Real.exp (-a * (m * (Real.log b) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) :=
      htail _ (mul_pos hm hw)
    _ = A * Real.exp ((12 - a * m ^ ((3 : ℝ) / 2)) * Real.log b) := by
      rw [Real.mul_rpow hm.le hw.le, hpow, hpoly, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ A * Real.exp (-(a * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2) - Real.log b) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit) hA
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, hgeom]

-- Assemble one measurable constant for all the normalized dyadic box heights.
private theorem dyadic_box_random_constant (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (H : ℕ → Ω → ℝ),
        (∀ n, Measurable (H n)) → (∀ n ω, 0 ≤ H n ω) →
        (∀ n (m : ℝ), 0 < m → μ.real {ω | m < H n ω} ≤
          A * (dyadicRadius n)^12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) →
        ∃ B : Ω → ℝ, Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < B ω} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2))) ∧
          ∀ᵐ ω ∂μ, ∀ n, H n ω ≤ B ω * (Real.log (dyadicRadius n)) ^ ((2 : ℝ) / 3) := by
  -- The cutoff depends only on the box tail rate.
  let M : ℝ := max 1 (26 / a)
  let d : ℝ := a * Real.log 2 / 2
  let c : ℝ := max A (Real.exp (d * M ^ ((3 : ℝ) / 2)))
  have hM : 1 ≤ M := le_max_left _ _
  have hd : 0 < d := div_pos (mul_pos ha (Real.log_pos (by norm_num))) (by norm_num)
  have hc : 0 < c := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨c, d, hc, hd, ?_⟩
  intro Ω _ μ _ H hmeas hnonneg htail
  let w (n : ℕ) : ℝ := (Real.log (dyadicRadius n)) ^ ((2 : ℝ) / 3)
  have hw (n : ℕ) : 0 < w n :=
    Real.rpow_pos_of_pos (Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_dyadicRadius n))) _
  let B (n : ℕ) (ω : Ω) : ℝ := H n ω / w n
  let S (ω : Ω) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (B n ω)
  have hS : Measurable S := Measurable.iSup fun n => ((hmeas n).div_const _).ennreal_ofReal
  -- Strict exceedance of the supremum is the union of the shell excursions.
  have hevent (m : ℝ) (hm : 0 ≤ m) :
      {ω | ENNReal.ofReal m < S ω} = ⋃ n, {ω | m < B n ω} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, lt_iSup_iff, Set.mem_iUnion,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm]
  have hlarge (m : ℝ) (hm : M ≤ m) :
      μ.real {ω | ENNReal.ofReal m < S ω} ≤ A * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
    have hm1 : 1 ≤ m := hM.trans hm
    have hmpos : 0 < m := zero_lt_one.trans_le hm1
    have hbase : 26 ≤ M * a := (div_le_iff₀ ha).mp (le_max_right 1 _)
    have hpower : m ≤ m ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hcut : 13 ≤ (a / 2) * m ^ ((3 : ℝ) / 2) := by
      linarith only [hbase, mul_le_mul_of_nonneg_left (hm.trans hpower) ha.le]
    let F := A * Real.exp (-d * m ^ ((3 : ℝ) / 2))
    have hs : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) := by
      simpa only [pow_succ] using summable_geometric_two.mul_right ((1 : ℝ) / 2)
    have hsum : (∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1)) = 1 := by
      simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
      norm_num
    rw [hevent m hmpos.le]
    calc
      _ ≤ ∑' n : ℕ, F * ((1 : ℝ) / 2) ^ (n + 1) :=
        measureReal_iUnion_le_tsum_majorant μ _ _
          (fun _ => mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (by positivity))
          (hs.mul_left F) (fun n => dyadic_box_excursion_bound μ (H n) A a m hA hmpos hcut n
            (htail n))
      _ = _ := by rw [tsum_mul_left, hsum, mul_one]
  -- Infinite values exceed every finite threshold, and the upper bound tends to zero.
  have hnull : μ {ω | S ω = ⊤} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    apply le_antisymm ?_ (by positivity)
    have hexp := Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ) / 2)).const_mul_atTop_of_neg
        (neg_neg_of_pos hd))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [mul_zero] using hexp.const_mul A)
    filter_upwards [eventually_ge_atTop M] with m hm
    calc
      _ ≤ μ.real {ω | ENNReal.ofReal m < S ω} := by
        refine measureReal_mono ?_ (measure_ne_top μ _)
        intro ω hω
        change S ω = ⊤ at hω
        change ENNReal.ofReal m < S ω
        rw [hω]
        exact ENNReal.ofReal_lt_top
      _ ≤ _ := hlarge m hm
  -- Convert the supremum to a real witness that dominates all levels almost surely.
  refine ⟨fun ω => (S ω).toReal, hS.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro m hm
    by_cases hmM : M ≤ m
    · have hsubset : {ω | m < (S ω).toReal} ⊆ {ω | ENNReal.ofReal m < S ω} := by
        intro ω hω
        change m < (S ω).toReal at hω
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hm.le).2 hω).trans_le
          ENNReal.ofReal_toReal_le
      calc
        _ ≤ μ.real {ω | ENNReal.ofReal m < S ω} := measureReal_mono hsubset
        _ ≤ A * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := hlarge m hmM
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · -- For small positive thresholds, use the unit bound on the probability.
      have hdecay : d * m ^ ((3 : ℝ) / 2) ≤ d * M ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm.le (le_of_not_ge hmM) (by norm_num)) hd.le
      calc
        _ ≤ 1 := measureReal_le_one
        _ ≤ Real.exp (d * M ^ ((3 : ℝ) / 2)) * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          linarith only [hdecay]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hfinite : ∀ᵐ ω ∂μ, S ω ≠ ⊤ := ae_iff.mpr (by simpa only [not_not] using hnull)
    filter_upwards [hfinite] with ω hω
    intro n
    have hle := ENNReal.toReal_mono hω
      (le_iSup (fun k => ENNReal.ofReal (B k ω)) n)
    rw [ENNReal.toReal_ofReal (div_nonneg (hnonneg n ω) (hw n).le)] at hle
    exact (div_le_iff₀ (hw n)).mp hle

/-- The Euclidean coordinate norm is at most twice the sup norm, as used in
the distant-seam consequence of DOV L:metric-strong. -/
theorem continuum_landscape_euclidean_norm_le (p : Fin 4 → ℝ) :
    Real.sqrt (∑ j, (p j)^2) ≤ 2 * ‖p‖ := by
  have h (i : Fin 4) : |p i| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
  have hs : 0 ≤ ∑ j : Fin 4, (p j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq (i : Fin 4) : (p i)^2 ≤ ‖p‖^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p i)) (norm_nonneg p)).2 (h i)
  have ht : (∑ j : Fin 4, (p j)^2) ≤ (2 * ‖p‖)^2 := by
    rw [Fin.sum_univ_four]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3]
  have hr := Real.sq_sqrt hs
  nlinarith [Real.sqrt_nonneg (∑ j : Fin 4, (p j)^2), norm_nonneg p]

/-- The time increment is bounded by the Euclidean coordinate norm, as used in
DOV C:infty-blowup. -/
theorem continuum_landscape_duration_euclidean_bound (p : Fin 4 → ℝ)
    :
    p 3 - p 2 ≤ Real.sqrt 2 * Real.sqrt (∑ j, (p j)^2) := by
  have hs : 0 ≤ ∑ j : Fin 4, (p j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Expand the four coordinates and compare squared lengths.
  have hsq : (p 3 - p 2)^2 ≤ 2 * (∑ j : Fin 4, (p j)^2) := by
    rw [Fin.sum_univ_four]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2 + p 3)]
  have hr : (Real.sqrt 2 * Real.sqrt (∑ j : Fin 4, (p j)^2))^2 =
      2 * (∑ j : Fin 4, (p j)^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hs]
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (∑ j : Fin 4, (p j)^2),
    mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (∑ j : Fin 4, (p j)^2))]

/-- The logarithm in DOV C:infty-blowup is uniformly bounded away from zero
on the strict-time domain. -/
theorem continuum_landscape_euclidean_log_lower_bound (p : Fin 4 → ℝ)
    (h : p 2 < p 3) :
    Real.log (Real.sqrt 2) ≤
      Real.log (2 * (2 + Real.sqrt (∑ j, (p j)^2)) / (p 3 - p 2)) := by
  have hd : 0 < p 3 - p 2 := sub_pos.mpr h
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  -- The duration comparison makes the logarithm's argument at least sqrt 2.
  have hb := continuum_landscape_duration_euclidean_bound p
  have hq : 0 ≤ Real.sqrt (∑ j : Fin 4, (p j)^2) := Real.sqrt_nonneg _
  apply Real.log_le_log hs
  apply (le_div_iff₀ hd).2
  nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hb)]

-- Choose the first dyadic radius that contains the point.
private theorem exists_dyadicRadius (r : ℝ) :
    ∃ n : ℕ, r ≤ dyadicRadius n ∧ dyadicRadius n ≤ 2 * max 2 r := by
  classical
  have hex : ∃ n : ℕ, r ≤ dyadicRadius n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, hn.le.trans ?_⟩
    rw [dyadicRadius, pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by norm_num)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero =>
    have hr := le_max_left 2 r
    rw [dyadicRadius, pow_one]
    linarith only [hr]
  | succ n =>
    have hpred : n < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self n
    have hlt : dyadicRadius n < r := lt_of_not_ge (Nat.find_min hex hpred)
    have heq : dyadicRadius n.succ = dyadicRadius n * 2 := by
      simp only [dyadicRadius, Nat.succ_eq_add_one, pow_succ _ (n + 1)]
    rw [heq]
    linarith only [hlt, le_max_right 2 r]

private theorem sup_norm_le_euclidean (p : Fin 4 → ℝ) :
    ‖p‖ ≤ Real.sqrt (∑ j, (p j)^2) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i))

private noncomputable def boxLogFactor : ℝ :=
  (5 : ℝ) ^ ((4 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)

private theorem boxLogFactor_pos : 0 < boxLogFactor := by
  unfold boxLogFactor
  positivity

-- Both time coordinates lie in the box, so the duration is at most twice its radius.
private theorem box_duration_log_nonneg (p : X) (b : ℝ) (hb : 0 ≤ b) (hbox : ‖p.val‖ ≤ b) :
    0 ≤ Real.log (4 * b / (p.val 3 - p.val 2)) := by
  have ht (i : Fin 4) : |p.val i| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm p.val i).trans hbox
  apply Real.log_nonneg
  apply (le_div_iff₀ (sub_pos.mpr p.property)).2
  linarith only [ht 2, ht 3, neg_abs_le (p.val 2), le_abs_self (p.val 3), hb]

-- Compare the two box logarithms to the Euclidean logarithms in the global estimate.
private theorem box_log_weight_le (p : X) (b : ℝ) (hb : 2 ≤ b) (hbox : ‖p.val‖ ≤ b)
    (hupper : b ≤ 2 * max 2 ‖p.val‖) :
    let d := p.val 3 - p.val 2
    let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
    (Real.log b) ^ ((2 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3) ≤
      boxLogFactor * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
        (Real.log N) ^ ((2 : ℝ) / 3) := by
  let d := p.val 3 - p.val 2
  let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
  change (Real.log b) ^ ((2 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3) ≤ _
  have hd : 0 < d := sub_pos.mpr p.property
  have hN : 2 ≤ N := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hbN : b ≤ 2 * N := by
    apply hupper.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le hN ((sup_norm_le_euclidean p.val).trans (by dsimp [N]; linarith))
  have hlogBox := box_duration_log_nonneg p b hbpos.le hbox
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith only [hN])
  have hlogb : Real.log b ≤ 2 * Real.log N := by
    calc
      _ ≤ Real.log (2 * N) := Real.log_le_log hbpos hbN
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNpos.ne'
      _ ≤ _ := by linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN]
  -- The positive lower bound absorbs the fixed additive log 4.
  have hlow : Real.log (Real.sqrt 2) ≤ Real.log (2 * N / d) :=
    continuum_landscape_euclidean_log_lower_bound p.val p.property
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hL : 0 ≤ Real.log (2 * N / d) :=
    (Real.log_pos hsqrt).le.trans hlow
  have hlog4 : Real.log 4 = 4 * Real.log (Real.sqrt 2) := by
    have hfour : (Real.sqrt 2)^4 = 4 := calc
      _ = ((Real.sqrt 2)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    simpa only [hfour, Nat.cast_ofNat] using Real.log_pow (Real.sqrt 2) 4
  have hlogd : Real.log (4 * b / d) ≤ 5 * Real.log (2 * N / d) := by
    calc
      _ ≤ Real.log (4 * (2 * N / d)) := by
        apply Real.log_le_log (div_pos (mul_pos (by norm_num) hbpos) hd)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbN (by norm_num)) hd.le
      _ = Real.log 4 + Real.log (2 * N / d) := Real.log_mul (by norm_num)
        (div_pos (mul_pos (by norm_num) hNpos) hd).ne'
      _ ≤ _ := by linarith only [hlog4, hlow]
  have hp := Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hb])) hlogb
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hq := Real.rpow_le_rpow hlogBox hlogd (by norm_num : (0 : ℝ) ≤ 4 / 3)
  rw [Real.mul_rpow (by norm_num) hlogN] at hp
  rw [Real.mul_rpow (by norm_num) hL] at hq
  calc
    _ ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3)) *
        ((5 : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3)) :=
      mul_le_mul hp hq (Real.rpow_nonneg hlogBox _) (by positivity)
    _ = _ := by unfold boxLogFactor; ring

/-- DOV `C:infty-blowup` follows from the uniform box bounds of `P:zero-decay`.
One measurable random constant has a stretched-exponential tail and controls
the parabolically centered landscape simultaneously at every strict-time point. -/
theorem continuum_landscape_global_parabolic_bound (A a : ℝ) (hA : 0 < A) (ha : 0 < a) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (g : Ω → C(X, ℝ)),
        (∀ b : ℝ, 2 ≤ b → ∃ H : Ω → ℝ, Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < H ω} ≤
            A * b^12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
          (∀ᵐ ω ∂μ, ∀ p : X, ‖p.val‖ ≤ b →
            let d := p.val 3 - p.val 2
            |g ω p + (p.val 0 - p.val 1)^2 / d| ≤
              H ω * d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3))) →
        ∃ C : Ω → ℝ, Measurable C ∧ (∀ ω, 0 ≤ C ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < C ω} ≤ c * Real.exp (-δ * m ^ ((3 : ℝ) / 2))) ∧
          ∀ᵐ ω ∂μ, ∀ p : X,
            let d := p.val 3 - p.val 2
            let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
            |g ω p + (p.val 0 - p.val 1)^2 / d| ≤
              C ω * d ^ ((1 : ℝ) / 3) * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
                (Real.log N) ^ ((2 : ℝ) / 3) := by
  obtain ⟨c, δ, hc, hδ, hconstant⟩ := dyadic_box_random_constant A a hA.le ha
  let K := boxLogFactor
  have hK : 0 < K := boxLogFactor_pos
  refine ⟨c, δ / K ^ ((3 : ℝ) / 2), hc, div_pos hδ (Real.rpow_pos_of_pos hK _), ?_⟩
  intro Ω _ μ _ g hbox
  -- Choose the countably many box witnesses and their common normalized bound.
  choose H hHmeas hHnonneg hHtail hHbox using fun n => hbox (dyadicRadius n) (two_le_dyadicRadius n)
  obtain ⟨B, hBmeas, hBnonneg, hBtail, hBbox⟩ := hconstant μ H hHmeas hHnonneg hHtail
  refine ⟨fun ω => K * B ω, measurable_const.mul hBmeas, fun ω => mul_nonneg hK.le (hBnonneg ω),
    ?_, ?_⟩
  · -- Rescaling the witness rescales only the rate in its tail.
    intro m hm
    have hevent : {ω | m < K * B ω} = {ω | m / K < B ω} := by
      ext ω
      exact (div_lt_iff₀' hK).symm
    rw [hevent]
    have h := hBtail (m / K) (div_pos hm hK)
    rw [Real.div_rpow hm.le hK.le] at h
    have hrate : -δ * (m ^ ((3 : ℝ) / 2) / K ^ ((3 : ℝ) / 2)) =
        -(δ / K ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2) := by ring
    rwa [hrate] at h
  · -- Intersect the box events once, before choosing any space-time point.
    filter_upwards [ae_all_iff.mpr hHbox, hBbox] with ω hω hBω
    intro p
    obtain ⟨n, hn, hnupper⟩ := exists_dyadicRadius ‖p.val‖
    let b := dyadicRadius n
    let d := p.val 3 - p.val 2
    let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
    have hb : 2 ≤ b := two_le_dyadicRadius n
    have hweight := box_log_weight_le p b hb hn hnupper
    have hd : 0 < d := sub_pos.mpr p.property
    have hlog := box_duration_log_nonneg p b (by linarith only [hb]) hn
    change |g ω p + (p.val 0 - p.val 1)^2 / d| ≤ _
    calc
      _ ≤ H n ω * d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3) :=
        hω n p hn
      _ ≤ (B ω * (Real.log b) ^ ((2 : ℝ) / 3)) *
          d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hBω n) (Real.rpow_nonneg hd.le _))
          (Real.rpow_nonneg hlog _)
      _ = (B ω * d ^ ((1 : ℝ) / 3)) *
          ((Real.log b) ^ ((2 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3)) := by ring
      _ ≤ (B ω * d ^ ((1 : ℝ) / 3)) * (K * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
          (Real.log N) ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hweight (mul_nonneg (hBnonneg ω) (Real.rpow_nonneg hd.le _))
      _ = _ := by ring

/-- The Euclidean estimate of DOV `C:infty-blowup` gives the uniform
distant-seam decay used in `L:metric-strong`. The logarithmic error is at
most linear on each bounded time band, and the negative parabola dominates. -/
theorem continuum_landscape_global_parabolic_bound_distant_seam
    (g : C(X, ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ p : X,
      let d := p.val 3 - p.val 2
      let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
      |g p + (p.val 0 - p.val 1)^2 / d| ≤
        C * d ^ ((1 : ℝ) / 3) * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
          (Real.log N) ^ ((2 : ℝ) / 3)) :
    ∀ R a b A : ℝ, ∃ Z : ℝ, ∀ x z t u : ℝ,
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x,z,t,u], htu⟩ ≤ A ∧ g ⟨![z,x,t,u], htu⟩ ≤ A := by
  intro R a b A
  -- Fix the duration and bounded-coordinate constants for the band.
  let D := max 1 (b - a)
  let M := max (max |a| |b|) (max R 0)
  let E := (8 : ℝ) ^ ((4 : ℝ) / 3) * (8 : ℝ) ^ ((2 : ℝ) / 3) *
    (2 : ℝ) ^ ((1 : ℝ) / 6)
  let K := C * E * (2 + 2 * M) * D ^ ((1 : ℝ) / 6)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hM : 0 ≤ M := (le_max_right R 0).trans (le_max_right _ _)
  have hRM : R ≤ M := (le_max_left R 0).trans (le_max_right _ _)
  obtain ⟨Z, hZ⟩ := continuum_landscape_quadratic_dominance D K R A hD
  refine ⟨max Z R, ?_⟩
  intro x z t u hx hz hat hub htu
  have hzR : R ≤ |z| := (le_max_right _ _).trans hz
  have hzZ : Z ≤ |z| := (le_max_left _ _).trans hz
  have htime (v : ℝ) (hav : a ≤ v) (hvb : v ≤ b) : |v| ≤ M := by
    have ha : |a| ≤ M := (le_max_left |a| |b|).trans (le_max_left _ _)
    have hb : |b| ≤ M := (le_max_right |a| |b|).trans (le_max_left _ _)
    exact abs_le.mpr
      ⟨by linarith only [neg_abs_le a, ha, hav], by linarith only [le_abs_self b, hb, hvb]⟩
  have htM := htime t hat (htu.le.trans hub)
  have huM := htime u (hat.trans htu.le) hub
  have hdD : u - t ≤ D := (show u - t ≤ b - a by linarith only [hat, hub]).trans (le_max_right _ _)
  -- The Euclidean size is controlled by twice the sup norm in either endpoint order.
  have hnorm (v w : ℝ) (hv : |v| ≤ M + |z|) (hw : |w| ≤ M + |z|) :
      ‖(![v,w,t,u] : Fin 4 → ℝ)‖ ≤ M + |z| := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hM (abs_nonneg z))).2
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact hv
    · exact hw
    · exact htM.trans (le_add_of_nonneg_right (abs_nonneg z))
    · exact huM.trans (le_add_of_nonneg_right (abs_nonneg z))
  have hxM : |x| ≤ M + |z| := (hx.trans hRM).trans (le_add_of_nonneg_right (abs_nonneg z))
  have hzM : |z| ≤ M + |z| := le_add_of_nonneg_left hM
  -- Bound the squared separation using the difference of the endpoint radii.
  have hdist : |z| - R ≤ |x - z| := by
    have h := (le_abs_self (|z| - |x|)).trans (abs_abs_sub_abs_le_abs_sub z x)
    rw [abs_sub_comm z x] at h
    linarith only [h, hx]
  have hsq : (|z| - R)^2 ≤ (x - z)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (sub_nonneg.mpr hzR) (abs_nonneg (x - z))).mpr hdist
  have hpar : (|z| - R)^2 / D ≤ (x - z)^2 / (u - t) :=
    (div_le_div_of_nonneg_right hsq hD.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr htu) hdD)
  have hsingle (p : X) (htime : p.val 3 - p.val 2 = u - t) (hn : ‖p.val‖ ≤ M + |z|)
      (hp : (|z| - R)^2 / D ≤ (p.val 0 - p.val 1)^2 / (p.val 3 - p.val 2)) : g p ≤ A := by
    let d := p.val 3 - p.val 2
    let N := 2 + Real.sqrt (∑ j, (p.val j)^2)
    have hd : 0 < d := sub_pos.mpr p.property
    have hN : 1 ≤ N := by dsimp [N]; linarith [Real.sqrt_nonneg (∑ j, (p.val j)^2)]
    have hdN : d ≤ 2 * N := by
      have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      calc
        _ ≤ Real.sqrt 2 * Real.sqrt (∑ j, (p.val j)^2) :=
          continuum_landscape_duration_euclidean_bound p.val
        _ ≤ 2 * Real.sqrt (∑ j, (p.val j)^2) :=
          mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
        _ ≤ _ := by dsimp [N]; linarith
    -- The accepted logarithmic bound reduces the error to powers of size and duration.
    have hNlin : N ^ ((1 : ℝ) / 4) ≤ (2 + 2 * M) * (1 + |z|) := by
      calc
        _ ≤ N := Real.rpow_le_self_of_one_le hN (by norm_num)
        _ ≤ 2 + 2 * (M + |z|) := by
          dsimp [N]
          linarith only [continuum_landscape_euclidean_norm_le p.val, hn]
        _ ≤ _ := by nlinarith only [mul_nonneg hM (abs_nonneg z)]
    have hdlin : d ^ ((1 : ℝ) / 6) ≤ D ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hd.le (htime.trans_le hdD) (by norm_num)
    have hmul : N ^ ((1 : ℝ) / 4) * d ^ ((1 : ℝ) / 6) ≤
        ((2 + 2 * M) * (1 + |z|)) * D ^ ((1 : ℝ) / 6) :=
      mul_le_mul hNlin hdlin (Real.rpow_nonneg hd.le _) (by positivity)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hlin : C * d ^ ((1 : ℝ) / 3) * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
        (Real.log N) ^ ((2 : ℝ) / 3) ≤ K * (1 + |z|) := calc
      _ ≤ C * (E * N ^ ((1 : ℝ) / 4) * d ^ ((1 : ℝ) / 6)) := by
        rw [mul_assoc C, mul_assoc C]
        exact mul_le_mul_of_nonneg_left (continuum_landscape_logarithmic_bound N d hN hd hdN) hC
      _ = (C * E) * (N ^ ((1 : ℝ) / 4) * d ^ ((1 : ℝ) / 6)) := by ring
      _ ≤ (C * E) * (((2 + 2 * M) * (1 + |z|)) * D ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hmul (mul_nonneg hC hE)
      _ = _ := by dsimp [K]; ring
    -- The same threshold makes the upper bound at most A in either order.
    have hcenter : g p + (p.val 0 - p.val 1)^2 / d ≤ K * (1 + |z|) :=
      ((le_abs_self _).trans (hg p)).trans hlin
    exact le_trans (by linarith only [hcenter, hp]) (hZ |z| hzZ)
  constructor
  · exact hsingle ⟨![x,z,t,u], htu⟩ rfl (hnorm x z hxM hzM) hpar
  · apply hsingle ⟨![z,x,t,u], htu⟩ rfl (hnorm z x hzM hxM)
    change (|z| - R)^2 / D ≤ (z - x)^2 / (u - t)
    have hrev : (z - x)^2 = (x - z)^2 := by ring
    rwa [hrev]

end PathLaws.DL
