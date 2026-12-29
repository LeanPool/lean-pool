/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicPositiveEdgeTail

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Continuum zero decay nearby random constant -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace PathLaws.DL

-- The level union below uses this normalized geometric majorant.
private theorem zeroDecay_geometric_tsum (K : ℝ) :
    (∑' n : ℕ, K * ((1 : ℝ) / 2) ^ (n + 1)) = K := by
  have hsum : (∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1)) = 1 := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  rw [tsum_mul_left, hsum, mul_one]

/-- DOV `P:zero-decay`, first inequality of `E:Ck-bound`: from the raw level tail
supplied by the compact estimate `E:Ku1` (whose compact-pair input is `P:mod-land`),
this lemma substitutes the logarithmically normalized threshold. -/
theorem zeroDecay_scaled_level_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : ℕ → Ω → ℝ) (b c d : ℝ) (hb : 2 ≤ b)
    (htail : ∀ (n : ℕ) (m : ℝ), 0 < m →
      μ.real {ω | m < C n ω} ≤ c * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
        Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (n : ℕ) (m : ℝ) (hm : 0 < m) :
    μ.real {ω | m < C n ω / (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)} ≤
      c * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
        Real.exp (-d * m ^ ((3 : ℝ) / 2) * Real.log ((2 : ℝ) ^ (n + 1) * b)) := by
  have hlog : 0 < Real.log ((2 : ℝ) ^ (n + 1) * b) := by
    apply Real.log_pos
    have hp : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hw : 0 < (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hlog _
  have hevent : {ω | m < C n ω / (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)} =
      {ω | m * (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3) < C n ω} := by
    ext ω
    exact lt_div_iff₀ hw
  rw [hevent]
  have hpower : (m * (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)) ^
      ((3 : ℝ) / 2) = m ^ ((3 : ℝ) / 2) * Real.log ((2 : ℝ) ^ (n + 1) * b) := by
    rw [Real.mul_rpow hm.le (Real.rpow_nonneg hlog.le _), ← Real.rpow_mul hlog.le]
    norm_num
  simpa only [hpower, mul_assoc] using htail n _ (mul_pos hm hw)

-- Split the scaled level exponent into a geometric shell factor and a tail in m.
private theorem zeroDecay_shell_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : ℕ → Ω → ℝ) (b c d m : ℝ)
    (hb : 2 ≤ b) (hc : 0 ≤ c) (hm : 0 < m)
    (hlarge : 11 ≤ (d / 2) * m ^ ((3 : ℝ) / 2)) (n : ℕ)
    (htail : ∀ (n : ℕ) (r : ℝ), 0 < r →
      μ.real {ω | r < C n ω} ≤ c * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
        Real.exp (-d * r ^ ((3 : ℝ) / 2))) :
    μ.real {ω | m < C n ω / (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)} ≤
      c * Real.exp (-(d * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2)) *
        ((1 : ℝ) / 2) ^ (n + 1) := by
  let R : ℝ := (2 : ℝ) ^ (n + 1) * b
  have hp : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hR : 2 ≤ R := by dsimp [R]; nlinarith
  have hRpos : 0 < R := by linarith
  have hlog : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlpos : 0 < Real.log R := (Real.log_pos (by norm_num)).trans_le hlog
  have hpoly : b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) ≤ R ^ 10 := by
    have hpow : (2 : ℝ) ^ (6 * (n + 1)) ≤ ((2 : ℝ) ^ (n + 1)) ^ 10 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ b ^ 10 * ((2 : ℝ) ^ (n + 1)) ^ 10 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = R ^ 10 := by dsimp [R]; rw [mul_pow]; ring
  have hexp : R ^ (10 : ℕ) = Real.exp (10 * Real.log R) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hRpos]
  have hgeom : Real.exp (-Real.log R) ≤ ((1 : ℝ) / 2) ^ (n + 1) := by
    rw [Real.exp_neg, Real.exp_log hRpos, one_div, inv_pow]
    dsimp [R]
    rw [mul_inv_rev]
    have : b⁻¹ ≤ 1 := by exact inv_le_one_of_one_le₀ (by linarith)
    nlinarith [inv_nonneg.mpr (show 0 ≤ (2 : ℝ) ^ (n + 1) by positivity)]
  have hsplit : (10 - d * m ^ ((3 : ℝ) / 2)) * Real.log R ≤
      -(d * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2) - Real.log R := by
    have hfirst := mul_le_mul_of_nonneg_right hlarge hlpos.le
    have hfactor : 0 ≤ d / 2 * m ^ ((3 : ℝ) / 2) := by linarith only [hlarge]
    have hsecond := mul_le_mul_of_nonneg_left hlog hfactor
    linarith only [hfirst, hsecond]
  calc
    _ ≤ c * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
        Real.exp (-d * m ^ ((3 : ℝ) / 2) * Real.log R) :=
      zeroDecay_scaled_level_tail μ C b c d hb htail n m hm
    _ ≤ c * R ^ 10 * Real.exp (-d * m ^ ((3 : ℝ) / 2) * Real.log R) := by
      rw [mul_assoc c]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hc) (Real.exp_pos _).le
    _ = c * Real.exp ((10 - d * m ^ ((3 : ℝ) / 2)) * Real.log R) := by
      rw [hexp, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ c * Real.exp (-(d * Real.log 2 / 2) * m ^ ((3 : ℝ) / 2) - Real.log R) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit) hc
    _ ≤ _ := by
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg hc (Real.exp_pos _).le)

/-- DOV `P:zero-decay`, second inequality of `E:Ck-bound`: the first inequality is
normalized using the compact estimate `E:Ku1`, whose compact-pair input is `P:mod-land`;
the shell estimate then supplies a geometric factor. Lean identifies strict exceedance
of the normalized supremum with a countable union and sums those geometric bounds.
It proves almost-sure finiteness before taking `toReal`, giving the explicit measurable
real representative used for `E:L-bd`. -/
theorem zeroDecay_random_constant (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (b : ℝ), 2 ≤ b → ∀ (H : ℕ → Ω → ℝ),
        (∀ n, Measurable (H n)) → (∀ n ω, 0 ≤ H n ω) →
        (∀ n (m : ℝ), 0 < m → μ.real {ω | m < H n ω} ≤
          A * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) * Real.exp (-a * m ^ ((3 : ℝ) / 2))) →
        ∃ B : Ω → ℝ, Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < B ω} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2))) ∧
          ∀ᵐ ω ∂μ, ∀ n, H n ω ≤ B ω * (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3) := by
  -- The cutoff depends only on the box tail rate.
  let M : ℝ := max 1 (22 / a)
  let d : ℝ := a * Real.log 2 / 2
  let c : ℝ := max A (Real.exp (d * M ^ ((3 : ℝ) / 2)))
  have hM : 1 ≤ M := le_max_left _ _
  have hd : 0 < d := div_pos (mul_pos ha (Real.log_pos (by norm_num))) (by norm_num)
  have hc : 0 < c := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨c, d, hc, hd, ?_⟩
  intro Ω _ μ _ b hb H hmeas hnonneg htail
  let w (n : ℕ) : ℝ := (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)
  have hw (n : ℕ) : 0 < w n := by
    have hp : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    exact Real.rpow_pos_of_pos (Real.log_pos (by nlinarith)) _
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
    have hbase : 22 ≤ M * a := (div_le_iff₀ ha).mp (le_max_right 1 _)
    have hpower : m ≤ m ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hcut : 11 ≤ (a / 2) * m ^ ((3 : ℝ) / 2) := by
      linarith only [hbase, mul_le_mul_of_nonneg_left (hm.trans hpower) ha.le]
    let F := A * Real.exp (-d * m ^ ((3 : ℝ) / 2))
    have hs : Summable (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) := by
      simpa only [pow_succ] using summable_geometric_two.mul_right ((1 : ℝ) / 2)
    rw [hevent m hmpos.le]
    calc
      _ ≤ ∑' n : ℕ, F * ((1 : ℝ) / 2) ^ (n + 1) :=
        measureReal_iUnion_le_tsum_majorant μ _ _
          (fun _ => mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (by positivity))
          (hs.mul_left F) (fun n => zeroDecay_shell_tail μ H b A a m hb hA hmpos hcut n htail)
      _ = _ := zeroDecay_geometric_tsum F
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

-- Select the first dyadic scale below the clipped positive duration.
private theorem zeroDecay_nearby_level {D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) :
    ∃ n : ℕ, ((2 : ℝ) ^ (n + 1))⁻¹ ≤ D ∧
      D / 2 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by
  by_cases hlarge : 1 / 2 ≤ D
  · refine ⟨0, ?_, ?_⟩ <;> norm_num at * <;> linarith
  · have hex : ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ ≤ D := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hD (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨k, by simpa only [inv_pow] using hk.le⟩
    let k := Nat.find hex
    have hk : ((2 : ℝ) ^ k)⁻¹ ≤ D := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h
      rw [h] at hk
      norm_num at hk
      linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hp : D < ((2 : ℝ) ^ j)⁻¹ :=
      lt_of_not_ge (Nat.find_min hex (show j < k by omega))
    have hs : ((2 : ℝ) ^ j)⁻¹ = 2 * ((2 : ℝ) ^ k)⁻¹ := by
      rw [hj, pow_succ]
      field_simp
    rw [hs] at hp
    refine ⟨j, ?_, ?_⟩
    · simpa only [hj] using hk
    · change D / 2 ≤ ((2 : ℝ) ^ j.succ)⁻¹
      rw [← hj]
      linarith

-- Cubing the nearness condition gives the compact-modulus cutoff.
private theorem zeroDecay_nearby_cutoff {b δ : ℝ} (n : ℕ)
    (hb : 0 < b) (hδ : 0 < δ)
    (hnear : b * δ ^ ((1 : ℝ) / 3) ≤ ((2 : ℝ) ^ (n + 1))⁻¹) :
    δ ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 := by
  have hcube := pow_le_pow_left₀ (show 0 ≤ b * δ ^ ((1 : ℝ) / 3) by positivity) hnear 3
  have hrpow : (δ ^ ((1 : ℝ) / 3)) ^ 3 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  rw [mul_pow, hrpow] at hcube
  exact (le_div_iff₀ (by positivity : 0 < b ^ 3)).2 (by nlinarith only [hcube])

-- The cutoff also absorbs the level logarithm into the distance logarithm.
private theorem zeroDecay_nearby_log {b δ : ℝ} (n : ℕ)
    (hb : 0 < b) (hδ : 0 < δ)
    (hnear : b * δ ^ ((1 : ℝ) / 3) ≤ ((2 : ℝ) ^ (n + 1))⁻¹) :
    Real.log ((2 : ℝ) ^ (n + 1) * b) ≤ Real.log δ⁻¹ / 3 := by
  let R : ℝ := (2 : ℝ) ^ (n + 1) * b
  have hR : 0 < R := by dsimp [R]; positivity
  have hcut := zeroDecay_nearby_cutoff n hb hδ hnear
  have heq : (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 = (R ^ 3)⁻¹ := by
    dsimp [R]
    rw [mul_pow, mul_inv_rev, inv_pow, div_eq_mul_inv]
    ring
  rw [heq] at hcut
  have hi : R ^ 3 ≤ δ⁻¹ := by
    have := (inv_le_inv₀ (show 0 < (R ^ 3)⁻¹ by positivity) hδ).2 hcut
    simpa only [inv_inv] using this
  have hl := Real.log_le_log (show 0 < R ^ 3 by positivity) hi
  rw [Real.log_pow] at hl
  norm_num at hl
  rw [Real.log_inv]
  change Real.log R ≤ -Real.log δ / 3
  linarith

-- Combine the compact estimates with the common random constant.
/-- DOV `P:zero-decay`, using `E:L-bd` and `E:u1u2`: choose the duration level
bracketing the clipped positive duration so that the supplied compact-pair estimate
`E:Ku1` (from `P:mod-land`) applies. The logarithm comparison and two 2/3 powers
combine to give the 4/3 modulus with the same measurable random constant. -/
theorem zeroDecay_nearby_random_constant (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (b : ℝ), 2 ≤ b →
        ∀ (F : Ω → {z : Fin 4 → ℝ // z 2 < z 3} → ℝ) (C : ℕ → Ω → ℝ),
        (∀ n, Measurable (C n)) → (∀ n ω, 0 ≤ C n ω) →
        (∀ n (m : ℝ), 0 < m → μ.real {ω | m < C n ω} ≤
          A * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) * Real.exp (-a * m ^ ((3 : ℝ) / 2))) →
        (∀ n, ∀ᵐ ω ∂μ, ∀ p q, (∀ i, |p.val i| ≤ b) → (∀ i, |q.val i| ≤ b) →
          ((2 : ℝ) ^ (n + 1))⁻¹ ≤ p.val 3 - p.val 2 →
          ((2 : ℝ) ^ (n + 1))⁻¹ ≤ q.val 3 - q.val 2 →
          0 < ‖p.val - q.val‖ →
          ‖p.val - q.val‖ ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 →
          |F ω p - F ω q| ≤ C n ω * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3)) →
        ∃ H : Ω → ℝ, Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < H ω} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2))) ∧
          ∀ᵐ ω ∂μ, ∀ p q, (∀ i, |p.val i| ≤ b) → (∀ i, |q.val i| ≤ b) →
            0 < ‖p.val - q.val‖ →
            b * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) ≤
              min (min (p.val 3 - p.val 2) (q.val 3 - q.val 2)) 1 / 2 →
            |F ω p - F ω q| ≤ H ω * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
              (Real.log (‖p.val - q.val‖⁻¹)) ^ ((4 : ℝ) / 3) := by
  obtain ⟨c, d, hc, hd, hconstant⟩ := zeroDecay_random_constant A a hA ha
  refine ⟨c, d, hc, hd, ?_⟩
  intro Ω _ μ _ b hb F C hmeas hnonneg htail hcompact
  obtain ⟨H, hHm, hHn, hHt, hlevels⟩ := hconstant μ b hb C hmeas hnonneg htail
  refine ⟨H, hHm, hHn, hHt, ?_⟩
  have hcompactAll : ∀ᵐ ω ∂μ, ∀ n, ∀ p q, (∀ i, |p.val i| ≤ b) → (∀ i, |q.val i| ≤ b) →
      ((2 : ℝ) ^ (n + 1))⁻¹ ≤ p.val 3 - p.val 2 →
      ((2 : ℝ) ^ (n + 1))⁻¹ ≤ q.val 3 - q.val 2 →
      0 < ‖p.val - q.val‖ →
      ‖p.val - q.val‖ ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 →
      |F ω p - F ω q| ≤ C n ω * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
        (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
    exact ae_all_iff.mpr hcompact
  filter_upwards [hlevels, hcompactAll] with ω hlevel hcomp
  intro p q hp hq hδ hnear
  let D := min (min (p.val 3 - p.val 2) (q.val 3 - q.val 2)) 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_min (lt_min (sub_pos.mpr p.property) (sub_pos.mpr q.property)) zero_lt_one
  obtain ⟨n, hn, hnnear⟩ := zeroDecay_nearby_level hD (min_le_right _ _)
  have hscale : b * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := hnear.trans hnnear
  have hcut := zeroDecay_nearby_cutoff n (by linarith : 0 < b) hδ hscale
  have hlog := zeroDecay_nearby_log n (by linarith : 0 < b) hδ hscale
  have hpD : D ≤ p.val 3 - p.val 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hqD : D ≤ q.val 3 - q.val 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hL : 0 ≤ Real.log ((2 : ℝ) ^ (n + 1) * b) := by
    apply Real.log_nonneg
    have : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlogpos : 0 ≤ Real.log (‖p.val - q.val‖⁻¹) := by linarith
  have hlogle : Real.log ((2 : ℝ) ^ (n + 1) * b) ≤ Real.log (‖p.val - q.val‖⁻¹) := by linarith
  have hpow := Real.rpow_le_rpow hL hlogle (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hcombine : (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) *
      (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) =
      (Real.log (‖p.val - q.val‖⁻¹)) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add_of_nonneg hlogpos (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ C n ω * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
        (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) :=
      hcomp n p q hp hq (hn.trans hpD) (hn.trans hqD) hδ hcut
    _ ≤ (H ω * (Real.log ((2 : ℝ) ^ (n + 1) * b)) ^ ((2 : ℝ) / 3)) *
        ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
        (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
      gcongr
      exact hlevel n
    _ ≤ (H ω * (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3)) *
        ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
        (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
      gcongr
      exact hHn ω
    _ = _ := by rw [← hcombine]; ring

end PathLaws.DL
