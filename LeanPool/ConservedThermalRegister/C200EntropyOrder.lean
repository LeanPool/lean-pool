/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ThermalMoments
public import LeanPool.ConservedThermalRegister.C200EntropySlopes

/-! # Derivative comparison at a common unit mass -/

@[expose] public section

namespace C200.Coding
open Real Filter Set Finset EntropySlopes
open scoped Topology ENNReal
noncomputable section

/-- If two normalized smooth moment curves meet at zero and one is below the
other to its right, their derivatives are ordered. -/
theorem right_deriv_le {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (eq : f 0 = g 0) (le : ∀ᶠ s in nhdsWithin 0 (Ioi 0), f s ≤ g s) : a ≤ b :=
  by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [le, self_mem_nhdsWithin] with s hs hsp
  have hpos : 0 < s := hsp
  simpa only [zero_add, eq, smul_eq_mul] using
    mul_le_mul_of_nonneg_left (sub_le_sub_right hs (g 0)) (inv_nonneg.mpr hpos.le)

/-- The two probability-normalized tilts agree at parameter zero. -/
theorem tilt_zero {X : Type*} (m c : X → ℝ) (p : HasSum (fun x => m x * c x) 1) :
    tilt m c 0 = 1 := by simpa [tilt] using p.tsum_eq

/-- A countable native input log moment is positive and finite near zero, since it
is continuous there and equals one there. -/
theorem tilt_pos_eventually {X : Type*} (m c : X → ℝ) (hm : ∀ x, 0 ≤ m x) (hc : ∀ x, 0 ≤ c x)
    (hc1 : ∀ x, c x ≤ 1) (p : HasSum (fun x => m x * c x) 1)
    (hsq : Summable fun x => m x * Real.sqrt (c x)) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < tilt m c s :=
  by
  obtain ⟨x, hx⟩ : ∃ x, 0 < m x * c x :=
    by
    by_contra! bad
    have id : (fun x => m x * c x) = (fun _ => 0) :=
      funext fun x => (bad x).antisymm (mul_nonneg (hm x) (hc x))
    have hp := p.tsum_eq
    rw [id, tsum_zero] at hp
    norm_num at hp
  have interval : Ioo (-(1 / 4) : ℝ) (1 / 4) ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [interval] with s hb
  have H : Summable (fun x => m x * c x * Real.exp (s * (-Real.log (c x)))) :=
    by
    apply Summable.of_nonneg_of_le (fun x => by positivity [hm x, hc x]) _ hsq
    intro i
    rcases (hc i).eq_or_lt with e | e
    · simp [← e]
    have hlog := Real.log_nonpos (hc i) (hc1 i)
    have hhalf : c i * Real.exp (s * (-Real.log (c i))) ≤ Real.sqrt (c i) :=
      by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos e, ← Real.exp_log e, ← Real.exp_add,
        Real.exp_le_exp]
      rw [Real.log_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show s ≤ 1 / 2 by linarith [hb.2]))
          (neg_nonneg.mpr hlog)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hhalf (hm i)
  exact H.tsum_pos (fun i => by positivity [hm i, hc i]) x (mul_pos hx (Real.exp_pos _))

/-- Countable raw transfer of a subunit moment to a real-valued tilt, valid when
the half moment of the actual joint descriptor is finite. -/
theorem low_tilt_eq {X : Type*} (p : X → ℝ≥0∞) (pn : ∑' x, p x = 1) {s : ℝ} (hs : s < 1) :
    tilt (fun _ : X => 1) (fun x => (p x).toReal) s = (∑' x, p x ^ (1 - s)).toReal :=
  by
  rw [tilt_eq_power _ _ (fun _ => ENNReal.toReal_nonneg) hs,
    ENNReal.tsum_toReal_eq
      (fun x =>
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hs.le)
          (ne_top_of_tsum_ne_top (pn.trans_ne ENNReal.one_ne_top) x))]
  simp only [one_mul, ENNReal.toReal_rpow]

/-- Left and right inequalities for joint and conditional Shannon entropies follow
from a real positive-neighborhood exponential moment comparison. -/
theorem joint_entropy_upper {Y X : Type*} (p : Y → ℝ) (q : X → ℝ) (hp : ∀ y, 0 ≤ p y)
    (p1 : ∀ y, p y ≤ 1) (pn : HasSum p 1) (ps : Summable fun y => sqrt (p y))
    (hq : ∀ x, 0 ≤ q x) (q1 : ∀ x, q x ≤ 1) (qn : HasSum q 1)
    (qs : Summable fun x => sqrt (q x)) (k : ℕ)
    (mom :
      ∀ᶠ s in nhdsWithin 0 (Ioi 0), tilt (fun _ => 1) p s ≤ (tilt (fun _ => 1) q s) ^ k) :
    (∑' y, p y * (-Real.log (p y))) ≤ k * (∑' x, q x * (-Real.log (q x))) :=
  by
  let a := fun s => tilt (fun _ => 1) p s
  let b := fun s => tilt (fun _ => 1) q s
  have ad :=
    log_tilt_deriv (fun _ => 1) p (fun _ => zero_le_one) hp p1 (by simpa using pn)
      (by simpa using ps)
  have bd :=
    log_tilt_deriv (fun _ => 1) q (fun _ => zero_le_one) hq q1 (by simpa using qn)
      (by simpa using qs)
  have pa :=
    tilt_pos_eventually (fun _ => 1) p (fun _ => zero_le_one) hp p1 (by simpa using pn)
      (by simpa using ps)
  have a0 : a 0 = 1 := tilt_zero _ _ (by simpa using pn)
  have b0 : b 0 = 1 := tilt_zero _ _ (by simpa using qn)
  have fd : HasDerivAt (fun s => Real.log (a s)) (∑' y, p y * (-Real.log (p y))) 0 := by
    simpa [a] using ad
  have gd :
    HasDerivAt (fun s => (k : ℝ) * Real.log (b s)) ((k : ℝ) * (∑' x, q x * (-Real.log (q x))))
      0 :=
    by simpa [b] using bd.const_mul (k : ℝ)
  apply right_deriv_le fd gd (by simp [a0, b0])
  filter_upwards [mom, nhdsWithin_le_nhds pa] with s h ps'
  simpa only [Real.log_pow] using Real.log_le_log ps' h

/-- The true conditional superunit moment written in the same real tilt form. -/
theorem high_tilt_eq {X : Type*} (m c : X → ℝ≥0∞) (mf : ∀ x, m x ≠ ∞) (cf : ∀ x, c x ≠ ∞)
    {s : ℝ} (hs : 0 ≤ s) :
    tilt (fun x => (m x).toReal) (fun x => (c x).toReal) (-s) =
      (∑' x, m x * (c x) ^ (1 + s)).toReal :=
  by
  rw [tilt_eq_power _ _ (fun _ => ENNReal.toReal_nonneg) (by linarith : -s < 1),
    sub_neg_eq_add,
    ENNReal.tsum_toReal_eq
      (fun x =>
        ENNReal.mul_ne_top (mf x) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (cf x)))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_rpow]

/-- Passing to the reverse-sign tilt negates precisely the weighted conditional entropy. -/
theorem minus_slope {X : Type*} (m c : X → ℝ) (hm : ∀ x, 0 ≤ m x) (hc : ∀ x, 0 ≤ c x)
    (c1 : ∀ x, c x ≤ 1) (n : HasSum (fun x => m x * c x) 1)
    (h : Summable fun x => m x * sqrt (c x)) :
    HasDerivAt (fun s => Real.log (tilt m c (-s))) (-(∑' x, m x * c x * (-Real.log (c x))))
      0 :=
  by
  have t := log_tilt_deriv m c hm hc c1 n h
  have d' :
    HasDerivAt (fun s => Real.log (tilt m c s)) (∑' x, m x * c x * (-Real.log (c x)))
      (-(0 : ℝ)) :=
    by simpa using t
  simpa [Function.comp_def] using
    d'.comp (h := fun x : ℝ => -x) (0 : ℝ) (hasDerivAt_neg (0 : ℝ))

/-- The superunit moment of a conditional law supplies a *lower* entropy bound
on the joint output; the reversed sign is essential to the common-block squeeze. -/
theorem conditional_entropy_lower {Y X : Type*} (p : Y → ℝ) (m c : X → ℝ) (hp : ∀ y, 0 ≤ p y)
    (p1 : ∀ y, p y ≤ 1) (pn : HasSum p 1) (ps : Summable fun y => sqrt (p y))
    (hm : ∀ x, 0 ≤ m x) (hc : ∀ x, 0 ≤ c x) (c1 : ∀ x, c x ≤ 1)
    (n : HasSum (fun x => m x * c x) 1) (half : Summable fun x => m x * sqrt (c x)) (k : ℕ)
    (mom : ∀ᶠ s in nhdsWithin 0 (Ioi 0), tilt (fun _ => 1) p (-s) ≤ (tilt m c (-s)) ^ k) :
    (k : ℝ) * (∑' x, m x * c x * (-Real.log (c x))) ≤ ∑' y, p y * (-Real.log (p y)) :=
  by
  let a := fun s => tilt (fun _ => 1) p (-s)
  let b := fun s => tilt m c (-s)
  have ad :=
    minus_slope (fun _ => 1) p (fun _ => zero_le_one) hp p1 (by simpa using pn)
      (by simpa using ps)
  have bd := minus_slope m c hm hc c1 n half
  have pa :=
    tilt_pos_eventually (fun _ => 1) p (fun _ => zero_le_one) hp p1 (by simpa using pn)
      (by simpa using ps)
  have pa' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a s := by
    exact
      (by simpa using (continuous_neg.tendsto (0 : ℝ)) :
          Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0))
        pa
  have a0 : a 0 = 1 := by simpa [a] using tilt_zero (fun _ => 1) p (by simpa using pn)
  have b0 : b 0 = 1 := by simpa [b] using tilt_zero m c n
  have fd : HasDerivAt (fun s => Real.log (a s)) (-(∑' y, p y * (-Real.log (p y)))) 0 := by
    simpa [a] using ad
  have gd :
    HasDerivAt (fun s => (k : ℝ) * Real.log (b s))
      ((k : ℝ) * (-(∑' x, m x * c x * (-Real.log (c x))))) 0 :=
    bd.const_mul _
  have le :=
    right_deriv_le fd gd (by simp [a0, b0])
      (by
        filter_upwards [mom, nhdsWithin_le_nhds pa'] with s h ps'
        simpa only [Real.log_pow] using Real.log_le_log ps' h)
  linarith

end
end C200.Coding
