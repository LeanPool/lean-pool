/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.KPZDirectedLandscape.RandomWalk.Counting
import LeanPool.KPZDirectedLandscape.RandomWalk.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Simple random walk: the period-two local limit theorem

The period-two local limit theorem along macroscopic sequences. The limit is the Gaussian density
`(2πr)^{-1/2} e^{-x²/(2r)}`; the factor `2` in the normalization is the period of the walk.

Origin: Run 009 (binomial estimates), Run 063 (L1), Run 084 (pos_L1), Run 087 (restated for
`RandomWalk` and audited; split by the intake assembly from the two-export `pos_L1`, this item
being its second export, `tendsto_walkProbability_div_two_sqrt`, byte for byte).
-/

open Filter
open scoped Topology

public section

namespace RandomWalk

private lemma entropy_remainder (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) - u ^ 2| ≤
      6 * |u| ^ 3 := by
  have hu1 : |u| < 1 := by linarith
  have hm := Real.abs_log_sub_add_sum_range_le hu1 2
  have hp := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu1) 2
  norm_num [Finset.sum_range_succ] at hm hp
  have hm' : |Real.log (1 - u) + u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
    have hd : 0 < 1 - |u| := by linarith
    have hh : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
      apply (div_le_iff₀ hd).2
      nlinarith [pow_nonneg (abs_nonneg u) 3]
    calc
      _ = |u + u ^ 2 / 2 + Real.log (1 - u)| := by congr 1; ring
      _ ≤ |u| ^ 3 / (1 - |u|) := hm
      _ ≤ _ := hh
  have hp' : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
    have hd : 0 < 1 - |u| := by linarith
    have hh : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
      apply (div_le_iff₀ hd).2
      nlinarith [pow_nonneg (abs_nonneg u) 3]
    calc
      _ = |-u + u ^ 2 / 2 + Real.log (1 - -u)| := by rw [sub_neg_eq_add]; congr 1; ring
      _ ≤ |u| ^ 3 / (1 - |u|) := by simpa using hp
      _ ≤ _ := hh
  have hpm : |1 + u| ≤ 3 / 2 := by
    calc |1 + u| ≤ |(1 : ℝ)| + |u| := abs_add_le _ _
      _ ≤ 3 / 2 := by norm_num; linarith
  have hmm : |1 - u| ≤ 3 / 2 := by
    calc |1 - u| ≤ |(1 : ℝ)| + |u| := abs_sub _ _
      _ ≤ 3 / 2 := by norm_num; linarith
  calc
    _ = |(1 + u) * (Real.log (1 + u) - u + u ^ 2 / 2) +
        (1 - u) * (Real.log (1 - u) + u + u ^ 2 / 2)| := by congr 1; ring
    _ ≤ |(1 + u) * (Real.log (1 + u) - u + u ^ 2 / 2)| +
        |(1 - u) * (Real.log (1 - u) + u + u ^ 2 / 2)| := abs_add_le _ _
    _ = |1 + u| * |Real.log (1 + u) - u + u ^ 2 / 2| +
        |1 - u| * |Real.log (1 - u) + u + u ^ 2 / 2| := by rw [abs_mul, abs_mul]
    _ ≤ (3 / 2) * (2 * |u| ^ 3) + (3 / 2) * (2 * |u| ^ 3) := by
      gcongr
    _ = _ := by ring

private lemma log_factorial_stirling (n : ℕ) (hn : 0 < n) :
    Real.log (n.factorial : ℝ) = Real.log (Stirling.stirlingSeq n) +
      Real.log (2 * (n : ℝ)) / 2 + (n : ℝ) * (Real.log n - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' (Real.exp_ne_zero _), Real.log_exp] at h
  linarith

private lemma log_binomial_normalized (m a b : ℕ) (z : ℤ) (e : ℝ)
    (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hab : a + b = m)
    (haz : 2 * (a : ℤ) = (m : ℤ) + z) :
    Real.log (((m.choose a : ℝ) / (2 : ℝ) ^ m) / (2 * Real.sqrt e)) =
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq a) -
      Real.log (Stirling.stirlingSeq b) +
      (Real.log (2 * (m : ℝ) * e) - Real.log (2 * (a : ℝ) * e) -
        Real.log (2 * (b : ℝ) * e)) / 2 - Real.log 2 -
      (m : ℝ) / 2 * ((1 + (z : ℝ) / m) * Real.log (1 + (z : ℝ) / m) +
        (1 - (z : ℝ) / m) * Real.log (1 - (z : ℝ) / m)) := by
  have hm : 0 < m := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have habR : (a : ℝ) + b = m := by exact_mod_cast hab
  have hazR : 2 * (a : ℝ) = (m : ℝ) + z := by exact_mod_cast haz
  have hbm : m - a = b := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n := m) (k := a) (by omega)
  rw [hbm] at hchoose
  have hchooseR : (m.choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast hchoose
  have hapos : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hbpos : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hcpos : (0 : ℝ) < m.choose a := by exact_mod_cast Nat.choose_pos (show a ≤ m by omega)
  have hc : Real.log (m.choose a : ℝ) = Real.log (m.factorial : ℝ) -
      Real.log (a.factorial : ℝ) - Real.log (b.factorial : ℝ) := by
    have hlog := congrArg Real.log hchooseR
    rw [Real.log_mul (mul_pos hcpos hapos).ne' hbpos.ne',
      Real.log_mul hcpos.ne' hapos.ne'] at hlog
    linarith
  have hplus : 1 + (z : ℝ) / m = 2 * (a : ℝ) / m := by field_simp; linarith
  have hminus : 1 - (z : ℝ) / m = 2 * (b : ℝ) / m := by field_simp; linarith
  have hlp : Real.log (1 + (z : ℝ) / m) = Real.log 2 + Real.log a - Real.log m := by
    rw [hplus, Real.log_div (by positivity) hmR.ne', Real.log_mul (by norm_num) haR.ne']
  have hlm : Real.log (1 - (z : ℝ) / m) = Real.log 2 + Real.log b - Real.log m := by
    rw [hminus, Real.log_div (by positivity) hmR.ne', Real.log_mul (by norm_num) hbR.ne']
  rw [Real.log_div (div_pos hcpos (by positivity)).ne' (by positivity),
    Real.log_div hcpos.ne' (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_sqrt he.le, hc,
    log_factorial_stirling m hm, log_factorial_stirling a ha, log_factorial_stirling b hb,
    hlp, hlm]
  rw [Real.log_mul (by positivity) he.ne', Real.log_mul (by positivity) he.ne',
    Real.log_mul (by positivity) he.ne']
  simp only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) haR.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hbR.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmR.ne']
  have hzR : (z : ℝ) = 2 * (a : ℝ) - m := by linarith
  rw [hzR]
  field_simp
  rw [← habR]
  ring

/-- The period-two local limit theorem along macroscopic sequences: if `ε_j → 0`,
`m_j ε_j → r > 0`, `z_j √ε_j → x` and `z_j ≡ m_j (mod 2)`, then `|z_j| ≤ m_j` eventually and
`p_{m_j}(z_j) / (2√ε_j) → (2πr)^{-1/2} e^{-x²/(2r)}`. Eventual positivity of `ε_j` and of `m_j`
follows from the hypotheses. -/
theorem tendsto_walkProbability_div_two_sqrt (ε : ℕ → ℝ) (m : ℕ → ℕ) (z : ℕ → ℤ) (r x : ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hparity : ∀ j, Even ((m j : ℤ) + z j)) (hr : 0 < r)
    (hmε : Tendsto (fun j => (m j : ℝ) * ε j) atTop (𝓝 r))
    (hzε : Tendsto (fun j => (z j : ℝ) * Real.sqrt (ε j)) atTop (𝓝 x)) :
    (∀ᶠ j in atTop, |z j| ≤ (m j : ℤ)) ∧
      Tendsto (fun j => walkProbability (m j) (z j) / (2 * Real.sqrt (ε j))) atTop
        (𝓝 ((Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(x ^ 2) / (2 * r)))) := by
  have hme_pos : ∀ᶠ j in atTop, 0 < (m j : ℝ) * ε j := hmε.eventually_const_lt hr
  have he_pos : ∀ᶠ j in atTop, 0 < ε j := by
    filter_upwards [hme_pos] with j hj
    exact pos_of_mul_pos_right hj (Nat.cast_nonneg _)
  have hm_pos : ∀ᶠ j in atTop, 0 < (m j : ℝ) := by
    filter_upwards [hme_pos, he_pos] with j hj he
    exact pos_of_mul_pos_left hj he.le
  have he_inv : Tendsto (fun j => (ε j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hε0, he_pos⟩)
  have hm_real : Tendsto (fun j => (m j : ℝ)) atTop atTop := by
    apply (hmε.pos_mul_atTop hr he_inv).congr'
    filter_upwards [he_pos] with j hj
    field_simp
  have hm_top : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.1 hm_real
  have hze : Tendsto (fun j => (z j : ℝ) * ε j) atTop (𝓝 0) := by
    have h := hzε.mul hε0.sqrt
    simp only [Real.sqrt_zero, mul_zero] at h
    apply h.congr'
    filter_upwards [he_pos] with j hj
    rw [mul_assoc, Real.mul_self_sqrt hj.le]
  let u : ℕ → ℝ := fun j => (z j : ℝ) / m j
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hzε.mul hε0.sqrt).div hmε hr.ne'
    simp only [Real.sqrt_zero, mul_zero, zero_div] at h
    apply h.congr'
    filter_upwards [he_pos, hm_pos] with j he hm
    dsimp [u]
    rw [mul_assoc, Real.mul_self_sqrt he.le]
    field_simp
  have hu_half : ∀ᶠ j in atTop, |u j| ≤ 1 / 2 :=
    (hu.abs.eventually_lt_const (by norm_num)).mono fun _ hj => le_of_lt hj
  have hcone : ∀ᶠ j in atTop, |z j| < (m j : ℤ) := by
    filter_upwards [hu_half, hm_pos] with j hj hm
    have hj' : |(z j : ℝ)| / (m j : ℝ) ≤ 1 / 2 := by
      simpa only [u, abs_div, abs_of_pos hm] using hj
    have hzR : |(z j : ℝ)| < (m j : ℝ) := by
      have := (div_le_iff₀ hm).1 hj'
      linarith
    exact_mod_cast hzR
  refine ⟨hcone.mono (fun _ hj => hj.le), ?_⟩
  let a : ℕ → ℕ := fun j => (((m j : ℤ) + z j) / 2).toNat
  let b : ℕ → ℕ := fun j => m j - a j
  have hab : ∀ᶠ j in atTop, a j + b j = m j ∧
      2 * (a j : ℤ) = (m j : ℤ) + z j ∧ 0 < a j ∧ 0 < b j := by
    filter_upwards [hcone] with j hj
    obtain ⟨k, hk⟩ := hparity j
    have hkpos : 0 < k := by have := neg_abs_le (z j); omega
    have hklt : k < (m j : ℤ) := by have := le_abs_self (z j); omega
    have hdiv : ((m j : ℤ) + z j) / 2 = k := by omega
    dsimp [a, b]
    rw [hdiv]
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    have hknat : k.toNat < m j := by
      exact_mod_cast (show (k.toNat : ℤ) < (m j : ℤ) from by rw [hcast]; exact hklt)
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega
  have hae : Tendsto (fun j => (a j : ℝ) * ε j) atTop (𝓝 (r / 2)) := by
    have h := (hmε.add hze).div_const 2
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hab] with j hj
    have haR : 2 * (a j : ℝ) = (m j : ℝ) + z j := by exact_mod_cast hj.2.1
    calc
      ((m j : ℝ) * ε j + (z j : ℝ) * ε j) / 2 = ((m j : ℝ) + z j) * ε j / 2 := by ring
      _ = (a j : ℝ) * ε j := by rw [← haR]; ring
  have hbe : Tendsto (fun j => (b j : ℝ) * ε j) atTop (𝓝 (r / 2)) := by
    have h : Tendsto (fun j => (m j : ℝ) * ε j - (a j : ℝ) * ε j) atTop (𝓝 (r / 2)) := by
      convert hmε.sub hae using 1; ring_nf
    apply h.congr'
    filter_upwards [hab] with j hj
    have habR : (a j : ℝ) + b j = m j := by exact_mod_cast hj.1
    rw [← habR]
    ring
  have ha_top : Tendsto a atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).1
    apply (hae.pos_mul_atTop (by positivity) he_inv).congr'
    filter_upwards [he_pos] with j hj
    field_simp
  have hb_top : Tendsto b atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).1
    apply (hbe.pos_mul_atTop (by positivity) he_inv).congr'
    filter_upwards [he_pos] with j hj
    field_simp
  have hquad : Tendsto (fun j => (m j : ℝ) * u j ^ 2) atTop (𝓝 (x ^ 2 / r)) := by
    apply ((hzε.pow 2).div hmε hr.ne').congr'
    filter_upwards [he_pos, hm_pos] with j he hm
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt he.le]
    field_simp
  have herror : Tendsto (fun j => (m j : ℝ) / 2 *
      (((1 + u j) * Real.log (1 + u j) + (1 - u j) * Real.log (1 - u j)) - u j ^ 2))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (g := fun j => 3 * ((m j : ℝ) * u j ^ 2) * |u j|)
      (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [hu_half] with j hj
      have h := entropy_remainder (u j) hj
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m j : ℝ) / 2)]
      calc
        _ ≤ ((m j : ℝ) / 2) * (6 * |u j| ^ 3) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = 3 * ((m j : ℝ) * u j ^ 2) * |u j| := by rw [pow_succ, sq_abs]; ring
    · simpa using (hquad.const_mul 3).mul hu.abs
  have hentropy : Tendsto (fun j => (m j : ℝ) / 2 *
      ((1 + u j) * Real.log (1 + u j) + (1 - u j) * Real.log (1 - u j)))
      atTop (𝓝 (x ^ 2 / (2 * r))) := by
    convert herror.add (hquad.div_const 2) using 1
    · ext j; ring
    · congr 1; ring
  have hsm := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm_top).log (by positivity)
  have hsa := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ha_top).log (by positivity)
  have hsb := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hb_top).log (by positivity)
  have hlm := (hmε.const_mul 2).log (by positivity)
  have hla := (hae.const_mul 2).log (by positivity)
  have hlb := (hbe.const_mul 2).log (by positivity)
  have hlog := (((hsm.sub hsa).sub hsb).add (((hlm.sub hla).sub hlb).div_const 2)).sub
    (tendsto_const_nhds (x := Real.log 2))
  have hexp := (Real.continuous_exp.tendsto _).comp (hlog.sub hentropy)
  have htarget : Real.exp
      (Real.log (Real.sqrt Real.pi) - Real.log (Real.sqrt Real.pi) - Real.log (Real.sqrt Real.pi) +
        (Real.log (2 * r) - Real.log (2 * (r / 2)) - Real.log (2 * (r / 2))) / 2 -
        Real.log 2 - x ^ 2 / (2 * r)) =
      (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(x ^ 2) / (2 * r)) := by
    have hpi := Real.pi_pos
    have hsr : 0 < Real.sqrt (2 * Real.pi * r) := by positivity
    have heq : Real.log (Real.sqrt Real.pi) - Real.log (Real.sqrt Real.pi) -
        Real.log (Real.sqrt Real.pi) +
        (Real.log (2 * r) - Real.log (2 * (r / 2)) - Real.log (2 * (r / 2))) / 2 - Real.log 2 =
        -Real.log (Real.sqrt (2 * Real.pi * r)) := by
      rw [Real.log_sqrt hpi.le, Real.log_sqrt (by positivity)]
      have hr' : 2 * (r / 2) = r := by ring
      rw [hr', Real.log_mul (by norm_num) hr.ne',
        Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hr.ne',
        Real.log_mul (by norm_num) hpi.ne']
      ring
    rw [heq, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hsr]
    congr 1
    congr 1
    ring
  rw [htarget] at hexp
  apply hexp.congr'
  filter_upwards [hab, he_pos, hcone] with j hj he hz
  have hsupport : |z j| ≤ (m j : ℤ) ∧ Even ((m j : ℤ) + z j) := ⟨hz.le, hparity j⟩
  have hp : walkProbability (m j) (z j) = (m j).choose (a j) / (2 : ℝ) ^ m j := by
    rw [walkProbability_eq_choose]
    simp only [hsupport, and_self, ite_true]
    rfl
  have hc : (0 : ℝ) < (m j).choose (a j) := by
    exact_mod_cast Nat.choose_pos (show a j ≤ m j by omega)
  have hbin := log_binomial_normalized (m j) (a j) (b j) (z j) (ε j) he hj.2.2.1 hj.2.2.2
    hj.1 hj.2.1
  simp only [Function.comp_apply, u, ← mul_assoc]
  rw [← hbin]
  rw [Real.exp_log (by positivity)]
  rw [hp]

end RandomWalk

end
