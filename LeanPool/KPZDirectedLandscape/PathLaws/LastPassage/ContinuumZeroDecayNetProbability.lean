/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicPositiveEdgeTail

/-! # Uniform probability bounds for zero-decay nets -/

@[expose] public section

open MeasureTheory

namespace PathLaws

private theorem min_one_le_three_quarters_rpow (v : ℝ) (hv : 0 ≤ v) :
    min 1 v ≤ v ^ ((3 : ℝ) / 4) := by
  by_cases h : v ≤ 1
  · rw [min_eq_right h]
    exact Real.self_le_rpow_of_le_one hv h (by norm_num)
  · rw [min_eq_left (le_of_not_ge h)]
    exact Real.one_le_rpow (le_of_not_ge h) (by norm_num)

/-- One measurable random constant controls the increments on all levels of the
net in DOV Proposition `P:zero-decay`, equation `E:L-bd-Z`. The geometric union
bound is supplied by `positiveEdge_random_constant`. With the corrected width
power 16 in the count, interpolation with the probability bound one gives the
printed width power 12 in the tail. -/
theorem zeroDecay_net_random_constant (A M c d : ℝ)
    (hA : 0 < A) (hM : 0 < M) (hc : 0 < c) (hd : 0 < d) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (b : ℝ) (_hb : 2 ≤ b) (E : ℕ → Type*) [∀ n, Fintype (E n)]
        (dur : ∀ n, E n → ℝ) (F : ∀ n, E n → Ω → ℝ),
        (∀ n, (Fintype.card (E n) : ℝ) ≤ A * b ^ 16 * (2 : ℝ) ^ (12 * ((n : ℝ) + 1))) →
        (∀ (n : ℕ) e, (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ dur n e ∧
          dur n e ≤ M * b * (2 : ℝ) ^ (-((n : ℝ) + 1)) ∧ dur n e ≤ 2 * b) →
        (∀ n e, Measurable (F n e)) →
        (∀ n e u, 0 < u → μ.real {ω | u * (dur n e) ^ ((1 : ℝ) / 3) < |F n e ω|} ≤
          c * Real.exp (-d * u ^ ((3 : ℝ) / 2))) →
        ∃ H : Ω → ℝ, Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧
          (∀ᵐ ω ∂μ, ∀ n e, |F n e ω| ≤
            H ω * (dur n e) ^ ((1 : ℝ) / 3) * (Real.log (4 * b / dur n e)) ^ ((2 : ℝ) / 3)) ∧
          ∀ m, 0 < m → μ.real {ω | m < H ω} ≤ C * b ^ 12 * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
  -- Fix the count and logarithmic constants before choosing the box or nets.
  obtain ⟨C₀, D₀, hC₀, hD₀, hedge⟩ := positiveEdge_random_constant c d 12 hc hd (by norm_num)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N := max 1 (A * (2 : ℝ) ^ (12 : ℝ))
  let T := max 0 (Real.log (M / 4))
  let L := (1 + T / Real.log 2) / Real.log 2
  let S := L ^ ((2 : ℝ) / 3)
  let Q := C₀ * N
  let R := D₀ / S ^ ((3 : ℝ) / 2)
  have hT : 0 ≤ T := le_max_left _ _
  have hL : 0 < L := by dsimp [L]; positivity
  have hS : 0 < S := Real.rpow_pos_of_pos hL _
  have hN : 0 < N := (mul_pos hA (Real.rpow_pos_of_pos htwo _)).trans_le (le_max_right _ _)
  have hQ : 0 < Q := mul_pos hC₀ hN
  have hR : 0 < R := div_pos hD₀ (Real.rpow_pos_of_pos hS _)
  refine ⟨Q ^ ((3 : ℝ) / 4), (3 : ℝ) / 4 * R, Real.rpow_pos_of_pos hQ _,
    mul_pos (by norm_num) hR, ?_⟩
  intro Ω _ μ _ b hb E _ dur F hcard hdur hmeas hpoint
  have hb1 : 1 ≤ b := by linarith only [hb]
  have hbpos : 0 < b := zero_lt_one.trans_le hb1
  have hpos (n : ℕ) (e : E n) : 0 < dur n e :=
    (Real.rpow_pos_of_pos htwo _).trans_le (hdur n e).1
  -- Fold the first level into the count prefactor while keeping the net family E.
  let B := N * b ^ (16 : ℕ)
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hb1)
  have hcount (n : ℕ) :
      (Fintype.card (E n) : ℝ) ≤ B * (2 : ℝ) ^ (12 * (n : ℝ)) := by
    have hexponent : 12 * ((n : ℝ) + 1) = 12 + 12 * (n : ℝ) := by ring
    calc
      _ ≤ A * b ^ (16 : ℕ) * (2 : ℝ) ^ (12 * ((n : ℝ) + 1)) := hcard n
      _ = (A * (2 : ℝ) ^ (12 : ℝ)) * (b ^ (16 : ℕ) * (2 : ℝ) ^ (12 * (n : ℝ))) := by
        rw [hexponent, Real.rpow_add htwo]
        ring
      _ ≤ N * (b ^ (16 : ℕ) * (2 : ℝ) ^ (12 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by rw [mul_assoc]
  -- Normalize the one-point tails by the positive duration factor.
  have hnormalized (n : ℕ) (e : E n) (u : ℝ) (hu : 0 < u) :
      μ.real {ω | u < |F n e ω| / (dur n e) ^ ((1 : ℝ) / 3)} ≤
        c * Real.exp (-d * u ^ ((3 : ℝ) / 2)) := by
    have hpow := Real.rpow_pos_of_pos (hpos n e) ((1 : ℝ) / 3)
    simpa only [lt_div_iff₀ hpow] using hpoint n e u hu
  -- Use the geometric union bound for temporal edges across the whole net.
  obtain ⟨K, hK, hK0, hbound, htail⟩ :=
    hedge μ E (fun _ _ => false) dur (fun n e ω => |F n e ω|) B hB hcount hpos
      (fun n e => continuous_abs.measurable.comp (hmeas n e))
      (fun _ _ _ => abs_nonneg _) hnormalized
  have hrecip : 1 / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
  have hKbound : ∀ᵐ ω ∂μ, ∀ n e, |F n e ω| / (dur n e) ^ ((1 : ℝ) / 3) ≤
      K ω * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    simpa only [Bool.false_eq_true, ite_false, hrecip] using hbound
  -- The duration bounds turn the level weight into the logarithmic weight.
  have hlevel (n : ℕ) (e : E n) :
      ((n : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤
        S * (Real.log (4 * b / dur n e)) ^ ((2 : ℝ) / 3) := by
    let t := dur n e
    let ℓ := Real.log (4 * b / t)
    have ht : 0 < t := hpos n e
    have hratio : 2 ≤ 4 * b / t := (le_div_iff₀ ht).2 (by linarith only [(hdur n e).2.2])
    have hℓ : Real.log 2 ≤ ℓ := Real.log_le_log htwo hratio
    have hlogdur : Real.log t ≤ Real.log (M * b * (2 : ℝ) ^ (-((n : ℝ) + 1))) :=
      Real.log_le_log ht (hdur n e).2.1
    rw [Real.log_mul (mul_pos hM hbpos).ne' (Real.rpow_pos_of_pos htwo _).ne',
      Real.log_rpow htwo, Real.log_mul hM.ne' hbpos.ne'] at hlogdur
    have hlogratio : ℓ = Real.log 4 + Real.log b - Real.log t := by
      dsimp [ℓ]
      rw [Real.log_div (mul_pos (by norm_num) hbpos).ne' ht.ne',
        Real.log_mul (by norm_num) hbpos.ne']
    have hlogM : Real.log (M / 4) = Real.log M - Real.log 4 :=
      Real.log_div hM.ne' (by norm_num)
    have hklog : ((n : ℝ) + 1) * Real.log 2 ≤ ℓ + Real.log (M / 4) := by
      linarith only [hlogdur, hlogratio, hlogM]
    have hscaled : (n : ℝ) + 1 ≤ L * ℓ := by
      rw [show L * ℓ = ((1 + T / Real.log 2) * ℓ) / Real.log 2 by dsimp [L]; ring]
      apply (le_div_iff₀ hlog2).2
      calc
        _ ≤ ℓ + Real.log (M / 4) := hklog
        _ ≤ ℓ + T := add_le_add_right (le_max_right _ _) ℓ
        _ = ℓ + (T / Real.log 2) * Real.log 2 := by rw [div_mul_cancel₀ _ hlog2.ne']
        _ ≤ ℓ + (T / Real.log 2) * ℓ :=
          add_le_add_right (mul_le_mul_of_nonneg_left hℓ (div_nonneg hT hlog2.le)) ℓ
        _ = _ := by ring
    change _ ≤ L ^ ((2 : ℝ) / 3) * ℓ ^ ((2 : ℝ) / 3)
    rw [← Real.mul_rpow hL.le (hlog2.trans_le hℓ).le]
    exact Real.rpow_le_rpow (by positivity) hscaled (by norm_num)
  refine ⟨fun ω => S * K ω, measurable_const.mul hK, fun ω => mul_nonneg hS.le (hK0 ω), ?_, ?_⟩
  · -- Rescale the common witness and restore the duration factor.
    filter_upwards [hKbound] with ω hω
    intro n e
    have hpow := Real.rpow_pos_of_pos (hpos n e) ((1 : ℝ) / 3)
    calc
      _ ≤ (K ω * ((n : ℝ) + 1) ^ ((2 : ℝ) / 3)) * (dur n e) ^ ((1 : ℝ) / 3) :=
        (div_le_iff₀ hpow).1 (hω n e)
      _ ≤ (K ω * (S * (Real.log (4 * b / dur n e)) ^ ((2 : ℝ) / 3))) *
          (dur n e) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlevel n e) (hK0 ω)) hpow.le
      _ = _ := by ac_rfl
  · intro m hm
    -- The same exceedance event at threshold m / S gives the rescaled rate R.
    have hevent : {ω | m < S * K ω} = {ω | m / S < K ω} := by
      ext ω
      change m < S * K ω ↔ m / S < K ω
      rw [div_lt_iff₀ hS, mul_comm (K ω) S]
    have hrescale : -D₀ * (m / S) ^ ((3 : ℝ) / 2) = -R * m ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hm.le hS.le]
      dsimp [R]
      ring
    let v := Q * b ^ (16 : ℕ) * Real.exp (-R * m ^ ((3 : ℝ) / 2))
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have htail_scaled : μ.real {ω | m < S * K ω} ≤ v := by
      rw [hevent]
      simpa only [B, v, Q, hrescale, mul_assoc] using htail (m / S) (div_pos hm hS)
    -- Cap the probability by one before reducing the width power from 16 to 12.
    have hbpow : (b ^ (16 : ℕ)) ^ ((3 : ℝ) / 4) = b ^ (12 : ℕ) := by
      rw [← Real.rpow_natCast b 16, ← Real.rpow_mul hbpos.le,
        show ((16 : ℕ) : ℝ) * (3 / 4) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp : (-R * m ^ ((3 : ℝ) / 2)) * ((3 : ℝ) / 4) =
        -((3 : ℝ) / 4 * R) * m ^ ((3 : ℝ) / 2) := by ring
    calc
      _ ≤ min 1 v := le_min measureReal_le_one htail_scaled
      _ ≤ v ^ ((3 : ℝ) / 4) := min_one_le_three_quarters_rpow v hv
      _ = _ := by
        dsimp [v]
        rw [Real.mul_rpow (by positivity : 0 ≤ Q * b ^ (16 : ℕ)) (Real.exp_pos _).le,
          Real.mul_rpow hQ.le (pow_nonneg hbpos.le _), hbpow, ← Real.exp_mul, hexp]

end PathLaws
end
