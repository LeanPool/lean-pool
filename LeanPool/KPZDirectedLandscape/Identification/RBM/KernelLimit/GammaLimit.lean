/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.GKernel
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local limit and uniform bound for the `m`-step exponential walk

`klGamma m y = e^{−y} y^{m−1}/(m−1)! 1_{y>0}` is the density of `m` steps `Exp[1]`, and also
(conjugated) the Volterra kernel `e^{y' − x'} ∂^{−m}(x', y')`, `y = x' − y'`. If `δ² m → 2r > 0`
and `δ(y − m) = ρ`, then `δ^{−1} klGamma m y` converges to the heat kernel
`e^{−ρ²/4r}/√(4πr)` (`tendsto_klGamma`), and for every `λ` it is `≤ C e^{−λ|ρ|}`, eventually
uniformly in `ρ` (`eventually_klGamma_le`).
-/

public section

open Filter Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- The density of `m` independent `Exp[1]` steps (`m ≥ 1`). -/
@[expose] noncomputable def klGamma (m : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then y ^ (m - 1) / ((m - 1).factorial : ℝ) * Real.exp (-y) else 0

theorem klGamma_nonneg (m : ℕ) (y : ℝ) : 0 ≤ klGamma m y := by
  unfold klGamma
  split_ifs with h
  · positivity
  · exact le_rfl

theorem measurable_klGamma (m : ℕ) : Measurable (klGamma m) := by
  unfold klGamma
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `e^{y − x} ∂^{−m}(x, y)` is the density of `m` steps. -/
theorem exp_mul_rbmInvDeriv (m : ℕ) (x y : ℝ) :
    Real.exp (y - x) * rbmInvDeriv m x y = klGamma m (x - y) := by
  unfold klGamma rbmInvDeriv
  simp only [sub_pos, neg_sub]
  split_ifs
  · ring
  · simp

private theorem kl_tilt {k : ℕ} (hk : 0 < k) {θ y : ℝ} (hθ : |θ| ≤ 1 / 2) (hy : 0 < y) :
    y ^ k / (k.factorial : ℝ) * Real.exp (-y) ≤
      (Real.sqrt (2 * Real.pi * k))⁻¹ * Real.exp (2 * k * θ ^ 2) * Real.exp (-θ * (y - k)) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hθ1 : 0 < 1 - θ := by linarith [le_abs_self θ]
  have hst := Stirling.le_factorial_stirling k
  have hsq : 0 < Real.sqrt (2 * Real.pi * k) :=
    Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
  have hke : 0 < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hlog : -Real.log (1 - θ) ≤ θ + 2 * θ ^ 2 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := θ) (lt_of_le_of_lt hθ (by norm_num)) 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
      div_one] at h
    have h2 : |θ| ^ (1 + 1) / (1 - |θ|) ≤ 2 * θ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [show (1 + 1 : ℕ) = 2 from rfl, sq_abs]
      nlinarith [sq_nonneg θ]
    have := neg_le_of_abs_le (h.trans h2)
    linarith
  have hy1 : y ^ k ≤ ((k : ℝ) / Real.exp 1) ^ k * (Real.exp (y * (1 - θ)) * (1 - θ)⁻¹ ^ k) := by
    have h1 : y * (1 - θ) / k ≤ Real.exp (y * (1 - θ) / k - 1) := by
      have := Real.add_one_le_exp (y * (1 - θ) / k - 1)
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 k
    rw [← Real.exp_natCast_mul] at h2
    have e1 : (k : ℝ) * (y * (1 - θ) / k - 1) = y * (1 - θ) - k := by field_simp
    rw [e1, Real.exp_sub] at h2
    have e2 : y ^ k = ((k : ℝ) * (1 - θ)⁻¹) ^ k * (y * (1 - θ) / k) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e2]
    calc ((k : ℝ) * (1 - θ)⁻¹) ^ k * (y * (1 - θ) / k) ^ k
        ≤ ((k : ℝ) * (1 - θ)⁻¹) ^ k * (Real.exp (y * (1 - θ)) / Real.exp k) := by gcongr
      _ = _ := by
        have e3 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
        rw [e3, div_pow, mul_pow]
        field_simp
  have hinv : (1 - θ)⁻¹ ^ k ≤ Real.exp (k * (θ + 2 * θ ^ 2)) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [← Real.exp_log (inv_pos.mpr hθ1), Real.log_inv]
    exact Real.exp_le_exp.mpr hlog
  calc y ^ k / (k.factorial : ℝ) * Real.exp (-y)
      ≤ ((k : ℝ) / Real.exp 1) ^ k * (Real.exp (y * (1 - θ)) * Real.exp (k * (θ + 2 * θ ^ 2))) /
          (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) * Real.exp (-y) := by
        gcongr
        exact hy1.trans (by gcongr)
    _ = (Real.sqrt (2 * Real.pi * k))⁻¹ *
          (Real.exp (y * (1 - θ)) * Real.exp (k * (θ + 2 * θ ^ 2)) * Real.exp (-y)) := by
        field_simp
    _ = _ := by
        rw [mul_assoc _ (Real.exp (2 * k * θ ^ 2)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {m : α → ℕ} {r : ℝ}

private theorem kl_pred (hδ : Tendsto δ l (𝓝[>] 0))
    (hm : Tendsto (fun a => δ a ^ 2 * m a) l (𝓝 (2 * r))) (hr : 0 < r) :
    Tendsto (fun a => δ a ^ 2 * ((m a - 1 : ℕ) : ℝ)) l (𝓝 (2 * r)) ∧ ∀ᶠ a in l, 2 ≤ m a := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have h2 : ∀ᶠ a in l, 2 ≤ m a := by
    have hs : Tendsto (fun a => δ a ^ 2 * 1) l (𝓝 0) := by simpa using hδ0.pow 2
    filter_upwards [hpos, hm.eventually_const_lt (show r < 2 * r by linarith),
      hs.eventually_lt_const hr] with a ha h1 h2
    have ha' : 0 < δ a := ha
    by_contra hlt
    have h3 : (m a : ℝ) ≤ 1 := by exact_mod_cast (by omega : m a ≤ 1)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (δ a))
    linarith
  refine ⟨?_, h2⟩
  have h := hm.sub (hδ0.pow 2)
  rw [zero_pow two_ne_zero, sub_zero] at h
  refine h.congr' (h2.mono fun a ha => ?_)
  dsimp only
  rw [Nat.cast_sub (by omega : 1 ≤ m a)]
  push_cast
  ring

/-- **Uniform exponential bound** for the rescaled walk density. -/
theorem eventually_klGamma_le (hδ : Tendsto δ l (𝓝[>] 0))
    (hm : Tendsto (fun a => δ a ^ 2 * m a) l (𝓝 (2 * r))) (hr : 0 < r) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in l, ∀ y : ℝ,
      (δ a)⁻¹ * klGamma (m a) y ≤ C * Real.exp (-lam * |δ a * (y - m a)|) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  obtain ⟨hk, h2⟩ := kl_pred hδ hm hr
  have hπ := Real.pi_pos
  refine ⟨(Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (2 * (3 * r) * lam ^ 2) * Real.exp lam,
    by positivity, ?_⟩
  have hsmall : Tendsto (fun a => lam * δ a) l (𝓝 0) := by simpa using hδ0.const_mul lam
  filter_upwards [hpos, h2, hk.eventually_const_lt (show r < 2 * r by linarith),
    hk.eventually_lt_const (show 2 * r < 3 * r by linarith),
    hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hδ0.eventually_lt_const one_pos] with a ha hm2 hlow hupp hlamδ hδ1 y
  have ha' : 0 < δ a := ha
  have hRHS : 0 ≤ (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (2 * (3 * r) * lam ^ 2) *
      Real.exp lam * Real.exp (-lam * |δ a * (y - m a)|) := by positivity
  unfold klGamma
  split_ifs with hy
  swap
  · simpa using hRHS
  set k := m a - 1
  have hk0 : 0 < k := by omega
  have hmk : (m a : ℝ) = k + 1 := by exact_mod_cast (by omega : m a = k + 1)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hθ0 : 0 ≤ lam * δ a := by positivity
  obtain ⟨θ, hθabs, hθy⟩ : ∃ θ : ℝ, |θ| = lam * δ a ∧ -θ * (y - k) = -(lam * δ a) * |y - k| := by
    rcases le_total 0 (y - k) with h | h
    · exact ⟨lam * δ a, abs_of_nonneg hθ0, by rw [abs_of_nonneg h]⟩
    · exact ⟨-(lam * δ a), by rw [abs_neg, abs_of_nonneg hθ0], by rw [abs_of_nonpos h]; ring⟩
  have hmain := kl_tilt hk0 (θ := θ) (by rw [hθabs]; exact hlamδ.le) hy
  have hθsq : θ ^ 2 = (lam * δ a) ^ 2 := by rw [← sq_abs, hθabs]
  rw [hθy, hθsq] at hmain
  have hs : (δ a)⁻¹ * (Real.sqrt (2 * Real.pi * k))⁻¹ ≤ (Real.sqrt (2 * Real.pi * r))⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    calc Real.sqrt (2 * Real.pi * r) ≤ Real.sqrt (δ a ^ 2 * (2 * Real.pi * k)) := by
          apply Real.sqrt_le_sqrt
          have := mul_le_mul_of_nonneg_left hlow.le (show 0 ≤ 2 * Real.pi by positivity)
          linarith
      _ = δ a * Real.sqrt (2 * Real.pi * k) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha'.le]
  have he1 : 2 * (k : ℝ) * (lam * δ a) ^ 2 ≤ 2 * (3 * r) * lam ^ 2 := by
    have := mul_le_mul_of_nonneg_left hupp.le (show 0 ≤ 2 * lam ^ 2 by positivity)
    linarith
  have he2 : -(lam * δ a) * |y - k| ≤ lam + -lam * |δ a * (y - m a)| := by
    have h1 : |δ a * (y - m a)| = δ a * |y - m a| := by rw [abs_mul, abs_of_pos ha']
    have h2 : |y - m a| ≤ |y - k| + 1 := by
      rw [hmk]
      have := abs_sub (y - k) 1
      rw [abs_one] at this
      rwa [show y - (k + 1 : ℝ) = y - k - 1 by ring]
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 hθ0
    have h4 : lam * δ a ≤ lam := mul_le_of_le_one_right hlam hδ1.le
    linarith
  calc (δ a)⁻¹ * (y ^ k / (k.factorial : ℝ) * Real.exp (-y))
      ≤ (δ a)⁻¹ * ((Real.sqrt (2 * Real.pi * k))⁻¹ * Real.exp (2 * k * (lam * δ a) ^ 2) *
          Real.exp (-(lam * δ a) * |y - k|)) := by gcongr
    _ = ((δ a)⁻¹ * (Real.sqrt (2 * Real.pi * k))⁻¹) * Real.exp (2 * k * (lam * δ a) ^ 2) *
          Real.exp (-(lam * δ a) * |y - k|) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (2 * (3 * r) * lam ^ 2) *
          Real.exp (lam + -lam * |δ a * (y - m a)|) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

private theorem kl_log_phase {k h : α → ℝ} {σ : ℝ} (hk : ∀ᶠ a in l, 0 ≤ k a)
    (hh : Tendsto h l (𝓝 0)) (hkh : Tendsto (fun a => k a * h a ^ 2) l (𝓝 σ)) :
    Tendsto (fun a => k a * (Real.log (1 + h a) - h a)) l (𝓝 (-(σ / 2))) := by
  have herr : Tendsto (fun a => k a * (Real.log (1 + h a) - h a + h a ^ 2 / 2)) l (𝓝 0) := by
    have hb : Tendsto (fun a => 2 * (k a * h a ^ 2) * |h a|) l (𝓝 0) := by
      simpa using (hkh.const_mul 2).mul hh.abs
    refine squeeze_zero_norm' ?_ hb
    have hs := hh.abs
    rw [abs_zero] at hs
    filter_upwards [hk, hs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha hsm
    have h1 := Real.abs_log_sub_add_sum_range_le (x := -h a) (by rw [abs_neg]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.cast_zero,
      Nat.cast_one, div_one, sub_neg_eq_add, abs_neg] at h1
    rw [show -h a + (-h a) ^ (1 + 1) / (1 + 1) + Real.log (1 + h a) =
      Real.log (1 + h a) - h a + h a ^ 2 / 2 by ring] at h1
    have h2 : |h a| ^ (2 + 1) / (1 - |h a|) ≤ 2 * h a ^ 2 * |h a| := by
      rw [div_le_iff₀ (by linarith), ← sq_abs (h a), show (2 + 1 : ℕ) = 3 from rfl]
      have := mul_nonneg (pow_nonneg (abs_nonneg (h a)) 3)
        (show 0 ≤ 1 - 2 * |h a| by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    calc k a * _ ≤ k a * (2 * h a ^ 2 * |h a|) := mul_le_mul_of_nonneg_left (h1.trans h2) ha
      _ = _ := by ring
  have h := herr.sub (hkh.div_const 2)
  rw [zero_sub] at h
  refine h.congr fun a => ?_
  ring

/-- **Local limit** of the rescaled walk density: the heat kernel at time `r`. -/
theorem tendsto_klGamma (hδ : Tendsto δ l (𝓝[>] 0))
    (hm : Tendsto (fun a => δ a ^ 2 * m a) l (𝓝 (2 * r))) (hr : 0 < r) {y : α → ℝ} {ρ : ℝ}
    (hy : Tendsto (fun a => δ a * (y a - m a)) l (𝓝 ρ)) :
    Tendsto (fun a => (δ a)⁻¹ * klGamma (m a) (y a)) l
      (𝓝 (Real.exp (-ρ ^ 2 / (4 * r)) / Real.sqrt (4 * Real.pi * r))) := by
  have hπ := Real.pi_pos
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  obtain ⟨hk, h2⟩ := kl_pred hδ hm hr
  set k : α → ℕ := fun a => m a - 1 with hkdef
  change Tendsto (fun a => δ a ^ 2 * (k a : ℝ)) l (𝓝 (2 * r)) at hk
  have hkR : Tendsto (fun a => (k a : ℝ)) l atTop := by
    have h1 : Tendsto (fun a => ((δ a)⁻¹) ^ 2) l atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_inv_nhdsGT_zero.comp hδ)
    have h3 := hk.pos_mul_atTop (by positivity) h1
    refine h3.congr' (hpos.mono fun a ha => ?_)
    have : δ a ≠ 0 := (show 0 < δ a from ha).ne'
    simp only [hkdef]
    field_simp
  have hkN : Tendsto k l atTop := tendsto_natCast_atTop_iff.mp hkR
  have he : Tendsto (fun a => δ a * (y a - k a)) l (𝓝 ρ) := by
    have h := hy.add hδ0
    rw [add_zero] at h
    refine h.congr' (h2.mono fun a ha => ?_)
    have : (m a : ℝ) = k a + 1 := by exact_mod_cast (by simp only [hkdef]; omega : m a = k a + 1)
    rw [this]
    ring
  set h : α → ℝ := fun a => (y a - k a) / k a with hh
  have hh0 : Tendsto h l (𝓝 0) := by
    have h1 := (he.mul hδ0).div hk (by positivity)
    rw [mul_zero, zero_div] at h1
    refine h1.congr' (hpos.mono fun a ha => ?_)
    have : δ a ≠ 0 := (show 0 < δ a from ha).ne'
    simp only [hh, Pi.div_apply]
    field_simp
  have hkh : Tendsto (fun a => (k a : ℝ) * h a ^ 2) l (𝓝 (ρ ^ 2 / (2 * r))) := by
    refine ((he.pow 2).div hk (by positivity)).congr' ?_
    filter_upwards [hpos, hkR.eventually_gt_atTop 0] with a ha hk0
    have : δ a ≠ 0 := (show 0 < δ a from ha).ne'
    simp only [hh, Pi.div_apply]
    field_simp
  have hexp := (Real.continuous_exp.tendsto _).comp
    (kl_log_phase (Eventually.of_forall fun a => Nat.cast_nonneg (k a)) hh0 hkh)
  have hst := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkN).inv₀
    (Real.sqrt_pos.mpr hπ).ne'
  have hsq : Tendsto (fun a => (Real.sqrt (2 * (δ a ^ 2 * k a)))⁻¹) l
      (𝓝 (Real.sqrt (2 * (2 * r)))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp (hk.const_mul 2)).inv₀
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hall := (hsq.mul hst).mul hexp
  have elim : (Real.sqrt (2 * (2 * r)))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
      Real.exp (-(ρ ^ 2 / (2 * r) / 2)) =
      Real.exp (-ρ ^ 2 / (4 * r)) / Real.sqrt (4 * Real.pi * r) := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity),
      show 2 * (2 * r) * Real.pi = 4 * Real.pi * r by ring,
      show -(ρ ^ 2 / (2 * r) / 2) = -ρ ^ 2 / (4 * r) by ring, div_eq_inv_mul (Real.exp _)]
  rw [elim] at hall
  refine hall.congr' ?_
  have hs := hh0.abs
  rw [abs_zero] at hs
  filter_upwards [hpos, hkR.eventually_gt_atTop 0,
    hs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha hk0 hsm
  have ha' : 0 < δ a := ha
  have h1 : 0 < 1 + h a := by linarith [neg_abs_le (h a)]
  have hyk : y a = k a * (1 + h a) := by
    simp only [hh]
    field_simp
    ring
  have hy0 : 0 < y a := by rw [hyk]; positivity
  rw [klGamma, ite_eq_left hy0]
  change _ = (δ a)⁻¹ * (y a ^ k a / ((k a).factorial : ℝ) * Real.exp (-y a))
  have e1 : y a ^ k a * Real.exp (-y a) = ((k a : ℝ) / Real.exp 1) ^ k a *
      Real.exp (k a * (Real.log (1 + h a) - h a)) := by
    rw [mul_sub, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log h1, div_pow,
      ← Real.exp_natCast_mul,
      hyk, mul_pow, show -(k a * (1 + h a)) = -((k a : ℝ) * 1) + -(k a * h a) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp
  have e2 : Real.sqrt (2 * (δ a ^ 2 * k a)) = δ a * Real.sqrt (2 * k a) := by
    rw [show 2 * (δ a ^ 2 * (k a : ℝ)) = δ a ^ 2 * (2 * k a) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq ha'.le]
  have hs2 : 0 < Real.sqrt (2 * (k a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hke : 0 < ((k a : ℝ) / Real.exp 1) ^ k a := by positivity
  rw [div_mul_eq_mul_div, e1, e2]
  simp only [Function.comp_apply, Stirling.stirlingSeq]
  field_simp

end KPZIdentification.RBM.KernelLimit

end
