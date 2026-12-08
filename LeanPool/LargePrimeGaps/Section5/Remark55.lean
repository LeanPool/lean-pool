/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section5.Hypotheses23

/-!
# Remark 5.5 (the weakest point, and why `4/3` is the limit) and the limit `0.357` of §5.3

* `theoremA_upper`: Theorem A cannot give more than `h ℓ^{3/2}/(2 log₂ m)^{1/2}`, because
  `J* ≥ K (2 log₂ m/ℓ)^{1/2}`; `theoremA_upper_switch`: for `log₂ m ≥ L₂*` this is `≤ g/√2`.
* `rangeIIIBound ℓ L₂`: the displayed range-III bound with `log₂ m = L₂`, i.e. `K = e^{L₂}/ℓ`,
  `β = L₂/ℓ`, `Λ = L₂ + log (20e²)`; `rangeIVBound ℓ L₂ = (18.01)^{-1} ℓ L₂/log L₂` (the Langevin
  expression); both in units of `g = h ℓ^{4/3}/(log ℓ)^{1/3}`. `rangeIVBound_le_switch`: for
  `e ≤ L₂ ≤ L₂*` the Langevin expression is `≤ 3/18.01` (`rangeIVBound_mono`).
* `rangeIIIBound_tendsto`, `rangeIVBound_tendsto`: at `L₂ = α L₂*` they tend to `A/√α` and
  `3α/18.01`, `A = 0.7/(√2 log 4)` (`rangeIIILimit_bounds`: `0.357046 < A < 0.357050`);
  `optimalSwitchRatio` with `A/√α* = 3α*/18.01` (`optimalSwitchRatio_eq`), `1.6624 ≤ α* ≤ 1.6625`
  and `0.2769 ≤ 3α*/18.01 ≤ 0.27693` (`optimalSwitchRatio_bounds`);
  `crossing_near_optimalSwitchRatio`: for every `0 < η < α*` and all large `ℓ`, the two bounds cross
  between `(α* - η) L₂*` and `(α* + η) L₂*`.
* `tableBound_tendsto`: the worst-case range-III bound of §5.3 tends to `A = 0.357…`.
-/

@[expose] public section

namespace LargePrimeGaps

open Real Filter Asymptotics Topology Set

/-! ### What Theorem A can give at most -/

/-- **Remark 5.5, first paragraph**: `l log m/J* ≤ l ℓ^{3/2}/(2 log₂ m)^{1/2}` (`ℓ = log l`). -/
theorem theoremA_upper {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ} (hm : 16 ≤ m)
    (hl2 : 2 ≤ l) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l) (hN : 2 ≤ nodeCount m l) :
    (l : ℝ) * log m / exponentCutoff m l ε ≤
      l * log l ^ ((3 : ℝ) / 2) / √(2 * log (log m)) := by
  obtain ⟨hL2, -, -, -, hℓ2, -, hK, hNK, -, -, -⟩ := theoremA_preliminary_bounds hε0 hε hm hl2 hl hN
  set L := log (m : ℝ) with hL
  set ℓ := log (l : ℝ) with hℓ
  set K := logRatio m l with hKdef
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 0 < L := lt_of_le_of_ne (Real.log_natCast_nonneg m) (fun h => by
    rw [← h, log_zero] at hL2; linarith)
  have hlogL : 0 < log L := by linarith
  have hKL : L = K * ℓ := by
    rw [hKdef, logRatio, ← hL, ← hℓ, div_mul_cancel₀ _ hℓ0.ne']
  -- `log L ≤ Λ`
  have hΛ : log L ≤ lambdaParam m ε := by
    unfold lambdaParam
    rw [← hL, show 2 * exp 2 * L / ε = (2 * exp 2 / ε) * L by ring,
      log_mul (by positivity) hL0.ne']
    have : 1 ≤ 2 * exp 2 / ε := by
      rw [le_div_iff₀ hε0]
      have := add_one_le_exp (2 : ℝ)
      linarith
    linarith [log_nonneg this]
  -- `K √(2 log L/ℓ) ≤ J*`
  have hJ : K * √(2 * log L / ℓ) ≤ exponentCutoff m l ε := by
    have hK0 : 0 < K := by linarith
    have h1 : K * √(2 * log L / ℓ) = √(2 * K ^ 2 * log L / ℓ) := by
      rw [show 2 * K ^ 2 * log L / ℓ = K ^ 2 * (2 * log L / ℓ) by ring,
        sqrt_mul (by positivity), sqrt_sq hK0.le]
    have h2 : √(2 * K ^ 2 * log L / ℓ) ≤
        √((2 * K ^ 2 * lambdaParam m ε + 4) / ℓ) := by
      apply sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ hℓ0.le
      nlinarith [sq_nonneg K]
    have h3 : 0 ≤ log (2 * K) := log_nonneg (by linarith)
    have h4 : 0 ≤ 2 * K * log (2 * K) / ℓ := by positivity
    unfold exponentCutoff
    refine (h1.le.trans h2).trans (le_trans ?_ (Nat.le_ceil _))
    rw [← hKdef]
    have : (nodeCount m l : ℝ) ≤ K := hNK
    linarith
  have hD0 : 0 < K * √(2 * log L / ℓ) := by
    have : 0 < 2 * log L / ℓ := by positivity
    have hK0 : 0 < K := by linarith
    positivity
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  calc (l : ℝ) * L / exponentCutoff m l ε ≤ l * L / (K * √(2 * log L / ℓ)) :=
        div_le_div_of_nonneg_left (by positivity) hD0 hJ
    _ = l * log l ^ ((3 : ℝ) / 2) / √(2 * log (log m)) := by
        rw [← hℓ, ← hL, hKL, sqrt_div' _ hℓ0.le,
          show ℓ ^ ((3 : ℝ) / 2) = ℓ * √ℓ by
            rw [sqrt_eq_rpow, ← rpow_one_add' hℓ0.le (by norm_num)]; norm_num]
        have : 0 < √ℓ := sqrt_pos.2 hℓ0
        have : 0 < √(2 * log L) := sqrt_pos.2 (by positivity)
        have hK0 : 0 < K := by linarith
        field_simp

/-- **Remark 5.5**: for `log₂ m ≥ L₂*`, Theorem A gives at most `g/√2`,
`g = l ℓ^{4/3}/(log ℓ)^{1/3}`. -/
theorem theoremA_upper_switch {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ} (hm : 16 ≤ m)
    (hl2 : 2 ≤ l) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l) (hN : 2 ≤ nodeCount m l)
    (hsw : logLogSwitch (log l) ≤ log (log m)) :
    (l : ℝ) * log m / exponentCutoff m l ε ≤
      l * log l ^ ((4 : ℝ) / 3) / log (log l) ^ ((1 : ℝ) / 3) / √2 := by
  obtain ⟨-, -, -, -, hℓ2, -, -, -, -, -, -⟩ := theoremA_preliminary_bounds hε0 hε hm hl2 hl hN
  refine (theoremA_upper hε0 hε hm hl2 hl hN).trans ?_
  set ℓ := log (l : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hlogℓ : 0 < log ℓ := log_pos (by linarith)
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hL2s0 : 0 < logLogSwitch ℓ := by unfold logLogSwitch; positivity
  -- `√(2 L₂*) = √2 ℓ^{1/6} (log ℓ)^{1/3}` and `ℓ^{3/2} = ℓ^{4/3} ℓ^{1/6}`
  have hsq : √(logLogSwitch ℓ) = ℓ ^ ((1 : ℝ) / 6) * log ℓ ^ ((1 : ℝ) / 3) := by
    unfold logLogSwitch
    rw [sqrt_eq_rpow, mul_rpow (by positivity) (by positivity), ← rpow_mul hℓ0.le,
      ← rpow_mul hlogℓ.le]
    norm_num
  have h32 : ℓ ^ ((3 : ℝ) / 2) = ℓ ^ ((4 : ℝ) / 3) * ℓ ^ ((1 : ℝ) / 6) := by
    rw [← rpow_add hℓ0]; norm_num
  have hle : √(2 * logLogSwitch ℓ) ≤ √(2 * log (log m)) := sqrt_le_sqrt (by linarith)
  have hpos : 0 < √(2 * logLogSwitch ℓ) := sqrt_pos.2 (by positivity)
  calc (l : ℝ) * ℓ ^ ((3 : ℝ) / 2) / √(2 * log (log m)) ≤
        l * ℓ ^ ((3 : ℝ) / 2) / √(2 * logLogSwitch ℓ) :=
        div_le_div_of_nonneg_left (by positivity) hpos hle
    _ = l * ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3) / √2 := by
        rw [sqrt_mul' _ hL2s0.le, hsq, h32]
        have : 0 < ℓ ^ ((1 : ℝ) / 6) := rpow_pos_of_pos hℓ0 _
        have : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hlogℓ _
        have : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
        field_simp

/-! ### The two competing bounds at the switch -/

/-- The displayed range-III bound `(0.7 − 1/K − 4/ℓ) h ℓ/((6/K + Ξ) log 4)` (paper, lines
841–842), `Ξ = 4β + 1/ℓ + (2Λ/ℓ)^{1/2}`, at `log₂ m = L₂`: `K = e^{L₂}/ℓ`, `β = L₂/ℓ`,
`Λ = L₂ + log(20e²)`; in units of `g = h ℓ^{4/3}/(log ℓ)^{1/3}`. -/
noncomputable def rangeIIIBound (ℓ L₂ : ℝ) : ℝ :=
  (7 / 10 - ℓ / exp L₂ - 4 / ℓ) * ℓ /
    ((6 * (ℓ / exp L₂) + (4 * (L₂ / ℓ) + 1 / ℓ + √(2 * (L₂ + log (20 * exp 2)) / ℓ))) *
      log 4) / (ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3))

/-- The range-IV bound `(18.01)^{-1} h ℓ L₂/log L₂` (Langevin, paper) at
`log₂ n = L₂`, in units of `g`. `langevinAtSwitch ℓ = rangeIVBound ℓ (logLogSwitch ℓ)`. -/
noncomputable def rangeIVBound (ℓ L₂ : ℝ) : ℝ :=
  1 / 18.01 * ℓ * L₂ / log L₂ / (ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3))

/-- `rangeIVBound ℓ` increases on `[e, ∞)` (as `t/log t` does). -/
theorem rangeIVBound_mono {ℓ a b : ℝ} (hℓ : 1 < ℓ) (ha : exp 1 ≤ a) (hab : a ≤ b) :
    rangeIVBound ℓ a ≤ rangeIVBound ℓ b := by
  have hℓ0 : 0 < ℓ := by linarith
  have hg : 0 < ℓ ^ ((4 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3) :=
    div_pos (rpow_pos_of_pos hℓ0 _) (rpow_pos_of_pos (log_pos hℓ) _)
  have ha0 : 0 < a := (exp_pos 1).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < log a := log_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have hlb : 0 < log b := log_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have hanti := log_div_self_antitoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  simp only at hanti
  have key : a / log a ≤ b / log b := by
    rw [div_le_div_iff₀ hla hlb]
    rw [div_le_div_iff₀ hb0 ha0] at hanti
    linarith
  unfold rangeIVBound
  rw [show 1 / 18.01 * ℓ * a / log a = 1 / 18.01 * ℓ * (a / log a) by ring,
    show 1 / 18.01 * ℓ * b / log b = 1 / 18.01 * ℓ * (b / log b) by ring]
  gcongr

/-- **Remark 5.5**: below the switch, the range-IV bound is at most `3/18.01` (in units of `g`):
for `e ≤ L₂ ≤ L₂*`, `rangeIVBound ℓ L₂ ≤ rangeIVBound ℓ L₂* = langevinAtSwitch ℓ ≤ 3/18.01`. -/
theorem rangeIVBound_le_switch {ℓ L₂ : ℝ} (hℓ : exp 1 < ℓ) (h1 : exp 1 ≤ L₂)
    (h2 : L₂ ≤ logLogSwitch ℓ) :
    rangeIVBound ℓ L₂ ≤ 3 / 18.01 := by
  have he1 : 1 < exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  refine (rangeIVBound_mono (he1.trans hℓ) h1 h2).trans ?_
  change langevinAtSwitch ℓ ≤ 3 / 18.01
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  have : 0 < log (log ℓ) / log ℓ := div_pos (log_pos hu1) (by linarith)
  rw [langevinAtSwitch_eq hℓ]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)

/-- `rangeIIIBound ℓ (α L₂*)` in the variables `t = ℓ^{1/3}`, `s = (log ℓ)^{1/3}`, `iK = 1/K`,
`c = log(20e²)`. -/
noncomputable def rangeIIIBoundTS (t s iK α c : ℝ) : ℝ :=
  (7 / 10 - iK - 4 / t ^ 3) /
    ((6 * t * iK / s + 4 * α * s / t + 1 / (s * t ^ 2) + √(2 * α + 2 * c / (t * s ^ 2))) *
      log 4)

/-- `log (20 e²) > 0`. -/
theorem log_twenty_exp_two_pos : 0 < log (20 * exp 2) := by
  apply log_pos; have := add_one_le_exp (2 : ℝ); nlinarith

/-- `rangeIIIBound ℓ (α L₂*)` in terms of `t = ℓ^{1/3}`, `s = (log ℓ)^{1/3}` and
`1/K = ℓ e^{-α L₂*}`. -/
theorem rangeIIIBound_eq {ℓ α : ℝ} (hℓ : 1 < ℓ) (hα : 0 < α) :
    rangeIIIBound ℓ (α * logLogSwitch ℓ) =
      rangeIIIBoundTS (ℓ ^ ((1 : ℝ) / 3)) (log ℓ ^ ((1 : ℝ) / 3))
        (ℓ / exp (α * logLogSwitch ℓ)) α (log (20 * exp 2)) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hl0 : 0 < log ℓ := log_pos hℓ
  have hc := log_twenty_exp_two_pos
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hiK : 0 ≤ ℓ / exp (α * logLogSwitch ℓ) := by positivity
  unfold rangeIIIBound rangeIIIBoundTS
  generalize ℓ / exp (α * logLogSwitch ℓ) = iK at hiK
  unfold logLogSwitch
  have h3 : ℓ = (ℓ ^ ((1 : ℝ) / 3)) ^ 3 := by rw [rpow_third_pow hℓ0]; norm_num
  have h4 : ℓ ^ ((4 : ℝ) / 3) = (ℓ ^ ((1 : ℝ) / 3)) ^ 4 := by
    rw [rpow_third_pow hℓ0]; norm_num
  have hs2 : log ℓ ^ ((2 : ℝ) / 3) = (log ℓ ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [rpow_third_pow hl0.le]; norm_num
  have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (by linarith) _
  have hs0 : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hl0 _
  rw [h4, hs2]
  generalize ℓ ^ ((1 : ℝ) / 3) = t at h3 ht0
  generalize log ℓ ^ ((1 : ℝ) / 3) = s at hs0
  generalize log (20 * exp 2) = c at hc
  subst h3
  have e : 2 * (α * (t * s ^ 2) + c) / t ^ 3 = (s / t) ^ 2 * (2 * α + 2 * c / (t * s ^ 2)) := by
    field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hq : 0 ≤ √(2 * α + 2 * c / (t * s ^ 2)) := sqrt_nonneg _
  generalize √(2 * α + 2 * c / (t * s ^ 2)) = q at hq
  have hD1 : 0 < 6 * iK + (4 * (α * (t * s ^ 2) / t ^ 3) + 1 / t ^ 3 + s / t * q) := by
    positivity
  have hD2 : 0 < 6 * t * iK / s + 4 * α * s / t + 1 / (s * t ^ 2) + q := by positivity
  field_simp
  ring

/-- `rangeIVBound ℓ (α L₂*) = (α/18.01) log ℓ / (log α + log ℓ/3 + (2/3) log₂ ℓ)`. -/
theorem rangeIVBound_eq {ℓ α : ℝ} (hℓ : exp 1 < ℓ) (hα : 0 < α) :
    rangeIVBound ℓ (α * logLogSwitch ℓ) = α / 18.01 * log ℓ /
        (log α + log ℓ / 3 + 2 / 3 * log (log ℓ)) := by
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  have hu0 : 0 < log ℓ := by linarith
  unfold rangeIVBound logLogSwitch
  have hlogL : log (α * (ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3))) =
      log α + log ℓ / 3 + 2 / 3 * log (log ℓ) := by
    rw [log_mul hα.ne' (by positivity), log_mul (rpow_pos_of_pos hℓ0 _).ne'
      (rpow_pos_of_pos hu0 _).ne', log_rpow hℓ0, log_rpow hu0]
    ring
  rw [hlogL]
  have h4 : ℓ ^ ((4 : ℝ) / 3) = ℓ * ℓ ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, rpow_add hℓ0, rpow_one]
  have h3 : log ℓ ^ ((2 : ℝ) / 3) * log ℓ ^ ((1 : ℝ) / 3) = log ℓ := by
    rw [← rpow_add hu0]; norm_num
  have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hℓ0 _
  have hs0 : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hu0 _
  rw [h4]
  have key : 1 / 18.01 * ℓ * (α * (ℓ ^ ((1 : ℝ) / 3) * log ℓ ^ ((2 : ℝ) / 3))) /
      (log α + log ℓ / 3 + 2 / 3 * log (log ℓ)) /
        (ℓ * ℓ ^ ((1 : ℝ) / 3) / log ℓ ^ ((1 : ℝ) / 3)) =
      α / 18.01 * (log ℓ ^ ((2 : ℝ) / 3) * log ℓ ^ ((1 : ℝ) / 3)) /
        (log α + log ℓ / 3 + 2 / 3 * log (log ℓ)) := by
    field_simp
  rw [key, h3]

/-- `ℓ^{1/3} → ∞`. -/
theorem tendsto_rpow_third : Tendsto (fun ℓ : ℝ => ℓ ^ ((1 : ℝ) / 3)) atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

/-- `(log ℓ)^{1/3} → ∞`. -/
theorem tendsto_log_rpow_third : Tendsto (fun ℓ : ℝ => log ℓ ^ ((1 : ℝ) / 3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop

/-- `s/t → 0`, `s = (log ℓ)^{1/3}`, `t = ℓ^{1/3}`. -/
theorem tendsto_log_rpow_third_div_rpow_third :
    Tendsto (fun ℓ : ℝ => log ℓ ^ ((1 : ℝ) / 3) / ℓ ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  have hlt := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_rpow_third
  have h3 : Tendsto (fun ℓ : ℝ => 3 * (log (ℓ ^ ((1 : ℝ) / 3)) / ℓ ^ ((1 : ℝ) / 3))) atTop
      (𝓝 0) := by simpa using hlt.const_mul 3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_gt_atTop 1] with ℓ hℓ
    exact div_nonneg (rpow_nonneg (log_nonneg hℓ.le) _) (rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_gt_atTop (exp 1)] with ℓ hℓ
    have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
    have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
    have hs1 : 1 ≤ log ℓ ^ ((1 : ℝ) / 3) := one_le_rpow hu1.le (by norm_num)
    have hs3 : (log ℓ ^ ((1 : ℝ) / 3)) ^ 3 = log ℓ := by
      rw [rpow_third_pow (by linarith)]; norm_num
    have hlt : log (ℓ ^ ((1 : ℝ) / 3)) = log ℓ / 3 := by rw [log_rpow hℓ0]; ring
    rw [hlt]
    have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hℓ0 _
    have hss : log ℓ ^ ((1 : ℝ) / 3) ≤ (log ℓ ^ ((1 : ℝ) / 3)) ^ 3 :=
      le_self_pow₀ hs1 (by norm_num)
    rw [hs3] at hss
    rw [show 3 * (log ℓ / 3 / ℓ ^ ((1 : ℝ) / 3)) = log ℓ / ℓ ^ ((1 : ℝ) / 3) by ring]
    exact div_le_div_of_nonneg_right hss ht0.le

/-- `1/K = ℓ e^{-α L₂*} → 0`, with the factor `t/s` too: `0 ≤ t (1/K)/s ≤ 24/(α⁴ s⁹)`. -/
theorem switch_inv_logRatio_le {ℓ α : ℝ} (hℓ : exp 1 < ℓ) (hα : 0 < α) :
    ℓ / exp (α * logLogSwitch ℓ) ≤ 24 / (α ^ 4 * ℓ ^ ((1 : ℝ) / 3) * (log ℓ ^ ((1 : ℝ) / 3)) ^ 8) ∧
      ℓ ^ ((1 : ℝ) / 3) * (ℓ / exp (α * logLogSwitch ℓ)) / log ℓ ^ ((1 : ℝ) / 3) ≤
        24 / (α ^ 4 * (log ℓ ^ ((1 : ℝ) / 3)) ^ 9) := by
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  have ht0 : 0 < ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hℓ0 _
  have hs0 : 0 < log ℓ ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (by linarith) _
  have h3 : ℓ = (ℓ ^ ((1 : ℝ) / 3)) ^ 3 := by rw [rpow_third_pow hℓ0.le]; norm_num
  have hs2 : log ℓ ^ ((2 : ℝ) / 3) = (log ℓ ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [rpow_third_pow (by linarith)]; norm_num
  unfold logLogSwitch
  rw [hs2]
  set t := ℓ ^ ((1 : ℝ) / 3)
  set s := log ℓ ^ ((1 : ℝ) / 3)
  have hx : 0 ≤ α * (t * s ^ 2) := by positivity
  have hexp : (α * (t * s ^ 2)) ^ 4 / 24 ≤ exp (α * (t * s ^ 2)) := by
    have := Real.pow_div_factorial_le_exp _ hx 4
    norm_num [Nat.factorial] at this ⊢; linarith
  have hpos : 0 < (α * (t * s ^ 2)) ^ 4 / 24 := by positivity
  have h1 : ℓ / exp (α * (t * s ^ 2)) ≤ 24 / (α ^ 4 * t * s ^ 8) := by
    calc ℓ / exp (α * (t * s ^ 2)) ≤ ℓ / ((α * (t * s ^ 2)) ^ 4 / 24) :=
          div_le_div_of_nonneg_left hℓ0.le hpos hexp
      _ = 24 / (α ^ 4 * t * s ^ 8) := by rw [h3]; field_simp
  refine ⟨h1, ?_⟩
  calc t * (ℓ / exp (α * (t * s ^ 2))) / s ≤ t * (24 / (α ^ 4 * t * s ^ 8)) / s := by gcongr
    _ = 24 / (α ^ 4 * s ^ 9) := by field_simp

/-- **The range-III bound at the switch**: `rangeIIIBound ℓ (α L₂*) → A/√α`, `A = 0.7/(√2 log 4)`.
-/
theorem rangeIIIBound_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ℓ => rangeIIIBound ℓ (α * logLogSwitch ℓ)) atTop
        (𝓝 (7 / 10 / (√2 * log 4) / √α)) := by
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hc := log_twenty_exp_two_pos
  set c := log (20 * exp 2) with hcdef
  have hT : Tendsto (fun ℓ : ℝ => ℓ ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_rpow_third
  have hS : Tendsto (fun ℓ : ℝ => log ℓ ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_log_rpow_third
  have hev : ∀ᶠ ℓ : ℝ in atTop, exp 1 < ℓ := eventually_gt_atTop _
  have hpow : ∀ n : ℕ, n ≠ 0 → Tendsto (fun ℓ : ℝ => (log ℓ ^ ((1 : ℝ) / 3)) ^ n) atTop atTop :=
    fun n hn => (tendsto_pow_atTop hn).comp hS
  have hpowT : ∀ n : ℕ, n ≠ 0 → Tendsto (fun ℓ : ℝ => (ℓ ^ ((1 : ℝ) / 3)) ^ n) atTop atTop :=
    fun n hn => (tendsto_pow_atTop hn).comp hT
  have hIK : Tendsto (fun ℓ : ℝ => ℓ / exp (α * logLogSwitch ℓ)) atTop (𝓝 0) := by
    have hg : Tendsto (fun ℓ : ℝ =>
        24 / (α ^ 4 * ℓ ^ ((1 : ℝ) / 3) * (log ℓ ^ ((1 : ℝ) / 3)) ^ 8)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((hT.const_mul_atTop (by positivity)).atTop_mul_atTop₀ (hpow 8 (by norm_num)))
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [hev] with ℓ hℓ
      exact div_nonneg (by linarith [exp_pos 1]) (exp_pos _).le
    · filter_upwards [hev] with ℓ hℓ using (switch_inv_logRatio_le hℓ hα).1
  have h6 : Tendsto (fun ℓ : ℝ =>
      6 * ℓ ^ ((1 : ℝ) / 3) * (ℓ / exp (α * logLogSwitch ℓ)) /
        log ℓ ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have hg : Tendsto (fun ℓ : ℝ => 6 * (24 / (α ^ 4 * (log ℓ ^ ((1 : ℝ) / 3)) ^ 9))) atTop
        (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        ((hpow 9 (by norm_num)).const_mul_atTop (by positivity))).const_mul 6
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [hev] with ℓ hℓ
      have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
      have hu : 0 ≤ log ℓ := log_nonneg (by linarith [add_one_le_exp (1 : ℝ)])
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg hℓ0.le _))
        (div_nonneg hℓ0.le (exp_pos _).le)) (rpow_nonneg hu _)
    · filter_upwards [hev] with ℓ hℓ
      have := (switch_inv_logRatio_le hℓ hα).2
      rw [mul_assoc, mul_div_assoc]
      linarith
  have hT3 : Tendsto (fun ℓ : ℝ => 4 / (ℓ ^ ((1 : ℝ) / 3)) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hpowT 3 (by norm_num))
  have h4as : Tendsto (fun ℓ : ℝ => 4 * α * log ℓ ^ ((1 : ℝ) / 3) / ℓ ^ ((1 : ℝ) / 3)) atTop
      (𝓝 0) := by
    have := tendsto_log_rpow_third_div_rpow_third.const_mul (4 * α)
    rw [mul_zero] at this
    exact this.congr (fun ℓ => by ring)
  have h1st : Tendsto (fun ℓ : ℝ => 1 / (log ℓ ^ ((1 : ℝ) / 3) * (ℓ ^ ((1 : ℝ) / 3)) ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hS.atTop_mul_atTop₀ (hpowT 2 (by norm_num)))
  have h2c : Tendsto (fun ℓ : ℝ => 2 * c / (ℓ ^ ((1 : ℝ) / 3) * (log ℓ ^ ((1 : ℝ) / 3)) ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hT.atTop_mul_atTop₀ (hpow 2 (by norm_num)))
  have hnum : Tendsto (fun ℓ : ℝ =>
      7 / 10 - ℓ / exp (α * logLogSwitch ℓ) - 4 / (ℓ ^ ((1 : ℝ) / 3)) ^ 3) atTop (𝓝 (7 / 10)) := by
    simpa using (tendsto_const_nhds.sub hIK).sub hT3
  have hsq : Tendsto (fun ℓ : ℝ =>
      √(2 * α + 2 * c / (ℓ ^ ((1 : ℝ) / 3) * (log ℓ ^ ((1 : ℝ) / 3)) ^ 2))) atTop
      (𝓝 (√(2 * α))) := by
    have := (tendsto_const_nhds (x := 2 * α)).add h2c
    rw [add_zero] at this
    exact this.sqrt
  have hden : Tendsto (fun ℓ : ℝ =>
      (6 * ℓ ^ ((1 : ℝ) / 3) * (ℓ / exp (α * logLogSwitch ℓ)) / log ℓ ^ ((1 : ℝ) / 3) +
        4 * α * log ℓ ^ ((1 : ℝ) / 3) / ℓ ^ ((1 : ℝ) / 3) +
        1 / (log ℓ ^ ((1 : ℝ) / 3) * (ℓ ^ ((1 : ℝ) / 3)) ^ 2) +
        √(2 * α + 2 * c / (ℓ ^ ((1 : ℝ) / 3) * (log ℓ ^ ((1 : ℝ) / 3)) ^ 2))) * log 4) atTop
      (𝓝 (√(2 * α) * log 4)) := by
    simpa using ((((h6.add h4as).add h1st).add hsq).mul_const (log 4))
  have hFd : Tendsto (fun ℓ : ℝ => rangeIIIBoundTS (ℓ ^ ((1 : ℝ) / 3)) (log ℓ ^ ((1 : ℝ) / 3))
      (ℓ / exp (α * logLogSwitch ℓ)) α c) atTop (𝓝 (7 / 10 / (√(2 * α) * log 4))) :=
    hnum.div hden (by positivity)
  have heq : ∀ᶠ ℓ in atTop, rangeIIIBoundTS (ℓ ^ ((1 : ℝ) / 3)) (log ℓ ^ ((1 : ℝ) / 3))
      (ℓ / exp (α * logLogSwitch ℓ)) α c = rangeIIIBound ℓ (α * logLogSwitch ℓ) := by
    filter_upwards [eventually_gt_atTop 1] with ℓ hℓ using (rangeIIIBound_eq hℓ hα).symm
  have hlim : 7 / 10 / (√(2 * α) * log 4) = 7 / 10 / (√2 * log 4) / √α := by
    rw [sqrt_mul (by norm_num)]
    have : 0 < √α := sqrt_pos.2 hα
    have : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
    field_simp
  rw [← hlim]
  exact hFd.congr' heq

/-- **The range-IV bound at the switch**: `rangeIVBound ℓ (α L₂*) → 3α/18.01`. -/
theorem rangeIVBound_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ℓ => rangeIVBound ℓ (α * logLogSwitch ℓ)) atTop (𝓝 (3 * α / 18.01)) := by
  have h1 : Tendsto (fun ℓ : ℝ => log α / log ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h2 : Tendsto (fun ℓ : ℝ => log (log ℓ) / log ℓ) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_log_atTop
  have h3 : Tendsto (fun ℓ : ℝ =>
      α / 18.01 / (log α / log ℓ + 1 / 3 + 2 / 3 * (log (log ℓ) / log ℓ))) atTop
      (𝓝 (α / 18.01 / (0 + 1 / 3 + 2 / 3 * 0))) :=
    tendsto_const_nhds.div ((h1.add tendsto_const_nhds).add (h2.const_mul _)) (by norm_num)
  have hlim : α / 18.01 / (0 + 1 / 3 + 2 / 3 * 0) = 3 * α / 18.01 := by ring
  rw [hlim] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (exp 1),
    tendsto_log_atTop.eventually_ge_atTop (3 * |log α| + 3)] with ℓ hℓ hL
  rw [rangeIVBound_eq hℓ hα]
  have hℓ0 : 0 < ℓ := (exp_pos 1).trans hℓ
  have hu1 : 1 < log ℓ := by rw [lt_log_iff_exp_lt hℓ0]; exact hℓ
  have hll : 0 < log (log ℓ) := log_pos hu1
  have hab := neg_abs_le (log α)
  have hD : 0 < log α + log ℓ / 3 + 2 / 3 * log (log ℓ) := by linarith
  have hD' : 0 < log α / log ℓ + 1 / 3 + 2 / 3 * (log (log ℓ) / log ℓ) := by
    have : log α / log ℓ + 1 / 3 + 2 / 3 * (log (log ℓ) / log ℓ) =
        (log α + log ℓ / 3 + 2 / 3 * log (log ℓ)) / log ℓ := by field_simp
    rw [this]; positivity
  field_simp

/-- `α*` in the paper, `(18.01 A/3)^{2/3}`, `A = 0.7/(√2 log 4)`: the solution of
`A/√α = 3α/18.01`, the limit of the crossing point in units of `L₂*`. -/
noncomputable def optimalSwitchRatio : ℝ := (18.01 * (7 / 10 / (√2 * log 4)) / 3) ^ ((2 : ℝ) / 3)

/-- `α*` balances the two limits: `A/√α* = 3α*/18.01`, `A = 0.7/(√2 log 4)`. -/
theorem optimalSwitchRatio_eq :
    7 / 10 / (√2 * log 4) / √optimalSwitchRatio = 3 * optimalSwitchRatio / 18.01 := by
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  set B := 18.01 * (7 / 10 / (√2 * log 4)) / 3 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hsq : √optimalSwitchRatio = B ^ ((1 : ℝ) / 3) := by
    rw [optimalSwitchRatio, ← hB, sqrt_eq_rpow, ← rpow_mul hB0.le]; norm_num
  have hBB : B ^ ((2 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) = B := by
    rw [← rpow_add hB0]; norm_num
  have h13 : 0 < B ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hB0 _
  rw [hsq, optimalSwitchRatio, ← hB, div_eq_div_iff h13.ne' (by norm_num), mul_assoc, hBB, hB]
  ring

/-- `0.357046 < 0.7/(√2 log 4) < 0.357050`: the limit `0.357…` of §5.3 and Remark 5.5. -/
theorem rangeIIILimit_bounds : (0.357046 : ℝ) < 7 / 10 / (√2 * log 4) ∧
    7 / 10 / (√2 * log 4) < 0.357050 := by
  have h1 : √(2 : ℝ) < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : (1.41421 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have l2a := log_two_gt_d9
  have l2b := log_two_lt_d9
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have : √2 * log 4 ≤ 1.41422 * (2 * 0.6931471808) :=
      mul_le_mul h1.le (by rw [hl4]; linarith) hL4.le (by norm_num)
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    have : 1.41421 * (2 * 0.6931471803) ≤ √2 * log 4 :=
      mul_le_mul h2.le (by rw [hl4]; linarith) (by norm_num) (by positivity)
    nlinarith

/-- **The limits in Remark 5.5**: `1.6624 ≤ α* ≤ 1.6625` and `0.2769 ≤ 3α*/18.01 ≤ 0.27693`. -/
theorem optimalSwitchRatio_bounds : 1.6624 ≤ optimalSwitchRatio ∧ optimalSwitchRatio ≤ 1.6625 ∧
    0.2769 ≤ 3 * optimalSwitchRatio / 18.01 ∧ 3 * optimalSwitchRatio / 18.01 ≤ 0.27693 := by
  obtain ⟨hA1, hA2⟩ := rangeIIILimit_bounds
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  set A := 7 / 10 / (√2 * log 4) with hAdef
  set B := 18.01 * A / 3 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have h3 : optimalSwitchRatio ^ 3 = B ^ 2 := by
    rw [optimalSwitchRatio, ← hAdef, ← hB, ← rpow_natCast, ← rpow_mul hB0.le]; norm_num
  have ha0 : 0 ≤ optimalSwitchRatio := rpow_nonneg hB0.le _
  have hlo : (1.6624 : ℝ) ^ 3 ≤ optimalSwitchRatio ^ 3 := by rw [h3, hB]; nlinarith
  have hhi : optimalSwitchRatio ^ 3 ≤ (1.6625 : ℝ) ^ 3 := by rw [h3, hB]; nlinarith
  have e1 := (pow_le_pow_iff_left₀ (by norm_num) ha0 (by norm_num : (3 : ℕ) ≠ 0)).1 hlo
  have e2 := (pow_le_pow_iff_left₀ ha0 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 hhi
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- **Remark 5.5, the crossing tends to `α* L₂*`**: for every `η ∈ (0, α*)` and all large `ℓ`,
the range-IV bound is below the range-III bound at `(α* − η) L₂*` and above it at
`(α* + η) L₂*`. -/
theorem crossing_near_optimalSwitchRatio {η : ℝ} (hη : 0 < η) (hη' : η < optimalSwitchRatio) :
    ∀ᶠ ℓ in atTop, rangeIVBound ℓ ((optimalSwitchRatio - η) * logLogSwitch ℓ) <
        rangeIIIBound ℓ ((optimalSwitchRatio - η) * logLogSwitch ℓ) ∧
      rangeIIIBound ℓ ((optimalSwitchRatio + η) * logLogSwitch ℓ) <
          rangeIVBound ℓ ((optimalSwitchRatio + η) * logLogSwitch ℓ) := by
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hA : 0 < 7 / 10 / (√2 * log 4) := by positivity
  have ha := optimalSwitchRatio_eq
  have hm : 0 < optimalSwitchRatio - η := by linarith
  have hp : 0 < optimalSwitchRatio + η := by linarith
  have hs0 : 0 < √optimalSwitchRatio := sqrt_pos.2 (by linarith)
  refine (Tendsto.eventually_lt (rangeIVBound_tendsto hm) (rangeIIIBound_tendsto hm) ?_).and
    (Tendsto.eventually_lt (rangeIIIBound_tendsto hp) (rangeIVBound_tendsto hp) ?_)
  · have h1 : √(optimalSwitchRatio - η) < √optimalSwitchRatio := sqrt_lt_sqrt hm.le (by linarith)
    have h2 : 7 / 10 / (√2 * log 4) / √optimalSwitchRatio < 7 / 10 / (√2 * log 4) /
        √(optimalSwitchRatio - η) :=
      div_lt_div_of_pos_left hA (sqrt_pos.2 hm) h1
    rw [ha] at h2
    refine lt_trans ?_ h2
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · have h1 : √optimalSwitchRatio < √(optimalSwitchRatio + η) :=
      sqrt_lt_sqrt (by linarith) (by linarith)
    have h2 : 7 / 10 / (√2 * log 4) / √(optimalSwitchRatio + η) < 7 / 10 / (√2 * log 4) /
        √optimalSwitchRatio :=
      div_lt_div_of_pos_left hA hs0 h1
    rw [ha] at h2
    refine lt_trans h2 ?_
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)

/-! ### The limit of the table (paper, Section 5.3: "It tends to `0.357`") -/

/-- `tableBoundTS` with the powers of `t` collected, for the limit `tableBound_tendsto`. -/
theorem tableBoundTS_eq' {t s l2 c L4 : ℝ} (ht : 0 < t) (hs : 0 < s) (hl2 : 0 ≤ l2) (hc : 0 ≤ c)
    (hL4 : 0 < L4) :
    tableBoundTS t s l2 c L4 = (7 / 10 - 1 / t - 4 / t ^ 3) /
      ((6 / s + 4 * s / t + 4 * l2 / (s * t ^ 6) + 1 / (s * t ^ 2) +
        √(2 + 2 * l2 / (s ^ 2 * t ^ 5) + 2 * c / (s ^ 2 * t))) * L4) := by
  unfold tableBoundTS
  have e : 2 * s ^ 2 / t ^ 2 + 2 * l2 / t ^ 7 + 2 * c / t ^ 3 =
      (s / t) ^ 2 * (2 + 2 * l2 / (s ^ 2 * t ^ 5) + 2 * c / (s ^ 2 * t)) := by
    field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have hq : 0 ≤ √(2 + 2 * l2 / (s ^ 2 * t ^ 5) + 2 * c / (s ^ 2 * t)) := sqrt_nonneg _
  generalize √(2 + 2 * l2 / (s ^ 2 * t ^ 5) + 2 * c / (s ^ 2 * t)) = q at hq
  have hD1 : 0 < 6 / t + 4 * s ^ 2 / t ^ 2 + 4 * l2 / t ^ 7 + 1 / t ^ 3 + s / t * q := by
    positivity
  have hD2 : 0 < 6 / s + 4 * s / t + 4 * l2 / (s * t ^ 6) + 1 / (s * t ^ 2) + q := by
    positivity
  field_simp

/-- **Section 5.3**: the worst-case range-III bound of the table tends to
`A = 0.7/(√2 log 4) = 0.357…` (`rangeIIILimit_bounds`). -/
theorem tableBound_tendsto :
    Tendsto tableBound atTop (𝓝 (7 / 10 / (√2 * log 4))) := by
  have hL4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hc := log_twenty_exp_two_pos
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set c := log (20 * exp 2) with hcdef
  have hT : Tendsto (fun ℓ : ℝ => ℓ ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_rpow_third
  have hS : Tendsto (fun ℓ : ℝ => log ℓ ^ ((1 : ℝ) / 3)) atTop atTop := tendsto_log_rpow_third
  have hpow : ∀ n : ℕ, n ≠ 0 → Tendsto (fun ℓ : ℝ => (log ℓ ^ ((1 : ℝ) / 3)) ^ n) atTop atTop :=
    fun n hn => (tendsto_pow_atTop hn).comp hS
  have hpowT : ∀ n : ℕ, n ≠ 0 → Tendsto (fun ℓ : ℝ => (ℓ ^ ((1 : ℝ) / 3)) ^ n) atTop atTop :=
    fun n hn => (tendsto_pow_atTop hn).comp hT
  have hnum : Tendsto (fun ℓ : ℝ =>
      7 / 10 - 1 / ℓ ^ ((1 : ℝ) / 3) - 4 / (ℓ ^ ((1 : ℝ) / 3)) ^ 3) atTop (𝓝 (7 / 10)) := by
    have := (tendsto_const_nhds (x := (7 / 10 : ℝ)).sub
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hT)).sub
      (tendsto_const_nhds (x := (4 : ℝ)).div_atTop (hpowT 3 (by norm_num)))
    rw [sub_zero, sub_zero] at this
    exact this
  have h4as : Tendsto (fun ℓ : ℝ => 4 * log ℓ ^ ((1 : ℝ) / 3) / ℓ ^ ((1 : ℝ) / 3)) atTop
      (𝓝 0) := by
    have := tendsto_log_rpow_third_div_rpow_third.const_mul 4
    rw [mul_zero] at this
    exact this.congr (fun ℓ => by ring)
  have hsq : Tendsto (fun ℓ : ℝ =>
      √(2 + 2 * log 2 / ((log ℓ ^ ((1 : ℝ) / 3)) ^ 2 * (ℓ ^ ((1 : ℝ) / 3)) ^ 5) +
        2 * c / ((log ℓ ^ ((1 : ℝ) / 3)) ^ 2 * ℓ ^ ((1 : ℝ) / 3)))) atTop (𝓝 (√2)) := by
    have := ((tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_const_nhds (x := 2 * log 2).div_atTop
        ((hpow 2 (by norm_num)).atTop_mul_atTop₀ (hpowT 5 (by norm_num))))).add
      (tendsto_const_nhds (x := 2 * c).div_atTop ((hpow 2 (by norm_num)).atTop_mul_atTop₀ hT))
    rw [add_zero, add_zero] at this
    exact this.sqrt
  have hden : Tendsto (fun ℓ : ℝ =>
      (6 / log ℓ ^ ((1 : ℝ) / 3) + 4 * log ℓ ^ ((1 : ℝ) / 3) / ℓ ^ ((1 : ℝ) / 3) +
        4 * log 2 / (log ℓ ^ ((1 : ℝ) / 3) * (ℓ ^ ((1 : ℝ) / 3)) ^ 6) +
        1 / (log ℓ ^ ((1 : ℝ) / 3) * (ℓ ^ ((1 : ℝ) / 3)) ^ 2) +
        √(2 + 2 * log 2 / ((log ℓ ^ ((1 : ℝ) / 3)) ^ 2 * (ℓ ^ ((1 : ℝ) / 3)) ^ 5) +
          2 * c / ((log ℓ ^ ((1 : ℝ) / 3)) ^ 2 * ℓ ^ ((1 : ℝ) / 3)))) * log 4) atTop
      (𝓝 (√2 * log 4)) := by
    have := (((((tendsto_const_nhds (x := (6 : ℝ)).div_atTop hS).add h4as).add
      (tendsto_const_nhds (x := 4 * log 2).div_atTop
        (hS.atTop_mul_atTop₀ (hpowT 6 (by norm_num))))).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (hS.atTop_mul_atTop₀ (hpowT 2 (by norm_num))))).add hsq).mul_const (log 4)
    rw [add_zero, add_zero, add_zero, zero_add] at this
    exact this
  refine (hnum.div hden (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with ℓ hℓ
  rw [Pi.div_apply, tableBound_eq hℓ, tableBoundTS_eq' (rpow_pos_of_pos (by linarith) _)
    (rpow_pos_of_pos (log_pos hℓ) _) hl2.le hc.le hL4]

end LargePrimeGaps
