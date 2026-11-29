/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Case M2, reverse successor: the normalized incident-upper residual

The normalized residual of a smaller-nonshort window: in the coordinates `t = a/T`,
`x = (d - a)/T`, `k = K/T²`, `q = WZ/Q` (`T = a + c`), with `W = 1 + x`, `X = x + 2`, `p = t + x`,
`Y = x X`, `B = k + 2tx + x²`, the residual `R = R_d(U*; b*)/T` and its positive multiple
`N = tBqW R`. `N` is a polynomial in `t, x, k, q, v` and `L = log q` (`nsrN`; its identity with the
window residual is `nsr_link_N` in `WindowData`), affine in `k`, `v` and `L`.

## Main API

* `nsrN t x k q v L`; its `v`-, `L`- and `k`-coefficients `nsrNv`, `nsrNL`, `nsrA`, and the affine
  identities `nsrN_sub_v`, `nsrN_sub_L`, `nsrN_sub_k`.
* `nsrA_pos`, `nsrN_mono_k`: **shape monotonicity**: `N` is strictly increasing in `k` when
  `v ≤ U(t)` and `L < q - 1`.
* `nsrNv_nonpos`, `nsrNL_nonpos`: the signs of the `v`- and `log q`-coefficients.
* The rational relaxations: `nsrVbar` (`vBar`), `nsrLp` (`L₊`), `nsrFl` (`F_ℓ`), `nsrSecN` (the
  exact
  normalized secant); `nsr_log_one_add_gt`, `nsr_log_lt_Lp`, `nsr_secN_lt_vbar`, `nsr_m2F_gt_Fl`.
* `nsr_N_pos_of_relax`: the comparison `N ≥ NBar ≥ NBar - m (vBar - F_ℓ)` used by every sign.
* `nsr_strictMonoOn_Ici`: strict monotonicity from a positive derivative on `[a, ∞)`.
-/

@[expose] public section

namespace SmoothedOctagon

/-- **The normalized residual** `N = tBqW R`, as a polynomial in `t, x, k, q, v` and
`L = log q`. -/
noncomputable def nsrN (t x k q v L : ℝ) : ℝ :=
  -t * (t + x) ^ 2 * (1 + x) ^ 2
    - t * (2 * t ^ 3 * x + 5 * t ^ 2 * x ^ 2 - 2 * t ^ 2 * x - 2 * t ^ 2 + 2 * t * x ^ 3
      - 6 * t * x ^ 2 - 4 * t * x - 2 * x ^ 3 - x ^ 2) * q
    + t * (5 * t ^ 2 * x ^ 2 + 2 * t ^ 2 * x - t ^ 2 + 4 * t * x ^ 3 - 2 * t * x ^ 2 - 4 * t * x
      + x ^ 4) * q ^ 2
    - t * x * (t + x) * (2 * t + x) * (1 + x) * L * q
    + t * x * (1 + x) * (2 * t + x ^ 2 + 3 * x) * v * q
    - t * x ^ 2 * (x + 2) ^ 2 * v * q ^ 2
    + k * ((t ^ 3 * x + t ^ 2 * x ^ 2 - 2 * t ^ 2 * x - t ^ 2 - t * x ^ 2 - x ^ 2 - x) * q
      + (-t ^ 2 * x ^ 2 + 2 * t ^ 2 * x + t ^ 2 + 2 * t * x ^ 2 + x ^ 2 + 2 * x) * q ^ 2
      - t * (t + x) * (1 + x) * L * q
      + x * (1 - t) * (1 + x) * v * q
      - x * (x + 2) * v * q ^ 2)

/-- The coefficient of `v` in `N`: `N_v = -xqI`,
`I = k + tx + tW(k - 2t) + (q - 1)(kX + txX²)`. -/
noncomputable def nsrNv (t x k q : ℝ) : ℝ :=
  -(x * q * (k + t * x + t * (1 + x) * (k - 2 * t)
    + (q - 1) * (k * (x + 2) + t * x * (x + 2) ^ 2)))

/-- The coefficient of `L = log q` in `N`: `-tpqWB`. -/
noncomputable def nsrNL (t x k q : ℝ) : ℝ :=
  -(q * t * (t + x) * (1 + x) * (k + 2 * t * x + x ^ 2))

/-- The coefficient `A` of `k` in `N`. -/
noncomputable def nsrA (t x q v L : ℝ) : ℝ :=
  (t ^ 3 * x + t ^ 2 * x ^ 2 - 2 * t ^ 2 * x - t ^ 2 - t * x ^ 2 - x ^ 2 - x) * q
    + (-t ^ 2 * x ^ 2 + 2 * t ^ 2 * x + t ^ 2 + 2 * t * x ^ 2 + x ^ 2 + 2 * x) * q ^ 2
    - t * (t + x) * (1 + x) * L * q
    + x * (1 - t) * (1 + x) * v * q
    - x * (x + 2) * v * q ^ 2

theorem nsrN_sub_v (t x k q v v' L : ℝ) :
    nsrN t x k q v L = nsrN t x k q v' L + (v - v') * nsrNv t x k q := by
  unfold nsrN nsrNv; ring

theorem nsrN_sub_L (t x k q v L L' : ℝ) :
    nsrN t x k q v L = nsrN t x k q v L' + (L - L') * nsrNL t x k q := by
  unfold nsrN nsrNL; ring

theorem nsrN_sub_k (t x k k' q v L : ℝ) :
    nsrN t x k q v L = nsrN t x k' q v L + (k - k') * nsrA t x q v L := by
  unfold nsrN nsrA; ring

/-- The `v`-coefficient is negative when `k ≥ 2t`. -/
theorem nsrNv_nonpos {t x k q : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hq : 1 ≤ q) (hk : 2 * t ≤ k) :
    nsrNv t x k q ≤ 0 := by
  unfold nsrNv
  have hk0 : 0 ≤ k := by linarith
  have h1 : 0 ≤ t * (1 + x) * (k - 2 * t) := by
    apply mul_nonneg (by positivity); linarith
  have h2 : 0 ≤ (q - 1) * (k * (x + 2) + t * x * (x + 2) ^ 2) := by
    apply mul_nonneg (by linarith); positivity
  have : 0 ≤ x * q * (k + t * x + t * (1 + x) * (k - 2 * t)
      + (q - 1) * (k * (x + 2) + t * x * (x + 2) ^ 2)) := by
    apply mul_nonneg (by positivity)
    have : 0 ≤ t * x := by positivity
    linarith
  linarith

/-- The `log q`-coefficient is negative. -/
theorem nsrNL_nonpos {t x k q : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    nsrNL t x k q ≤ 0 := by
  unfold nsrNL
  have : 0 ≤ q * t * (t + x) * (1 + x) * (k + 2 * t * x + x ^ 2) := by positivity
  linarith

/-- **Shape monotonicity**: with `v ≤ U(t)` and `log q < q - 1`,
`A > qtx(1 - t)[(q - 1)(2x + 1) + tx] > 0`. -/
theorem nsrA_pos {t x q v L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : 0 < x) (hq : 1 ≤ q)
    (hv : v ≤ 1 - t + t ^ 2) (hL : L < q - 1) : 0 < nsrA t x q v L := by
  have e : nsrA t x q v L = q * t * x * (1 - t) * ((q - 1) * (2 * x + 1) + t * x)
      + (1 - t + t ^ 2 - v) * (q * x * ((q - 1) * (x + 2) + 1 + t * (1 + x)))
      + (q - 1 - L) * (q * t * (t + x) * (1 + x)) := by
    unfold nsrA; ring
  rw [e]
  have hq0 : 0 < q := by linarith
  have h1 : 0 ≤ q * t * x * (1 - t) * ((q - 1) * (2 * x + 1) + t * x) := by
    apply mul_nonneg
    · have : 0 < 1 - t := by linarith
      positivity
    · have : 0 ≤ (q - 1) * (2 * x + 1) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ t * x := by positivity
      linarith
  have h2 : 0 ≤ (1 - t + t ^ 2 - v) * (q * x * ((q - 1) * (x + 2) + 1 + t * (1 + x))) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ (q - 1) * (x + 2) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ t * (1 + x) := by positivity
    have : 0 ≤ (q - 1) * (x + 2) + 1 + t * (1 + x) := by linarith
    positivity
  have h3 : 0 < (q - 1 - L) * (q * t * (t + x) * (1 + x)) := by
    apply mul_pos (by linarith); positivity
  linarith

/-- `N` is nondecreasing in the shape `k` (strictly increasing; weak form). -/
theorem nsrN_mono_k {t x k k' q v L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : 0 < x) (hq : 1 ≤ q)
    (hv : v ≤ 1 - t + t ^ 2) (hL : L < q - 1) (hk : k ≤ k') :
    nsrN t x k q v L ≤ nsrN t x k' q v L := by
  rw [nsrN_sub_k t x k' k q v L]
  have := nsrA_pos ht ht1 hx hq hv hL
  nlinarith

/-- A function with a derivative on `[a, ∞)`, positive on `(a, ∞)`, is strictly increasing
on `[a, ∞)`. -/
theorem nsr_strictMonoOn_Ici {f f' : ℝ → ℝ} {a : ℝ} (hd : ∀ z, a ≤ z → HasDerivAt f (f' z) z)
    (hpos : ∀ z, a < z → 0 < f' z) : StrictMonoOn f (Set.Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici a)
  · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    rw [(hd z (le_of_lt hz)).deriv]
    exact hpos z hz

/-- The two-term atanh lower bound `log(1 + x) > 2x/X + 2x³/(3X³)`, `X = x + 2`. -/
theorem nsr_log_one_add_gt {x : ℝ} (hx : 0 < x) :
    2 * x / (x + 2) + 2 * x ^ 3 / (3 * (x + 2) ^ 3) < Real.log (1 + x) := by
  have hmono := nsr_strictMonoOn_Ici (a := 0)
    (f := fun z => Real.log (1 + z) - (2 * z / (z + 2) + 2 * z ^ 3 / (3 * (z + 2) ^ 3)))
    (f' := fun z => z ^ 4 / ((z + 1) * (z + 2) ^ 4)) (fun z hz => ?_) (fun z hz => by positivity)
  · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
    simp only [add_zero, Real.log_one] at this
    norm_num at this
    linarith
  · have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => z + 2) 1 z := by
      simpa using (hasDerivAt_id z).add_const 2
    have hz1 : (1 + z) ≠ 0 := by linarith
    have hz2 : z + 2 ≠ 0 := by linarith
    have h3 : HasDerivAt (fun z : ℝ => 2 * z) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have h4 : HasDerivAt (fun z : ℝ => 2 * z ^ 3) (2 * (3 * z ^ 2)) z := by
      simpa using (hasDerivAt_pow 3 z).const_mul (2 : ℝ)
    have h5 : HasDerivAt (fun z : ℝ => 3 * (z + 2) ^ 3) (3 * (3 * (z + 2) ^ 2 * 1)) z := by
      have := (h2.pow 3).const_mul (3 : ℝ)
      simpa using this
    have := (h1.log hz1).sub ((h3.div h2 hz2).add (h4.div h5 (by positivity)))
    refine this.congr_deriv ?_
    field_simp
    ring

/-- The rational upper bound `L₊(q) = (q - 1)(q² + 10q + 1)/(6q(q + 1))` for `log q`. -/
noncomputable def nsrLp (q : ℝ) : ℝ := (q - 1) * (q ^ 2 + 10 * q + 1) / (6 * q * (q + 1))

/-- The reciprocal-mean lower bound for the logarithm. The difference increases from zero:
its derivative is `x⁴ / ((1 + x)(x² + 6x + 6)²)`. -/
theorem nsr_log_one_add_jensen {x : ℝ} (hx : 0 < x) :
    3 * x * (x + 2) / (x ^ 2 + 6 * x + 6) < Real.log (1 + x) := by
  have hmono := nsr_strictMonoOn_Ici (a := 0)
    (f := fun z => Real.log (1 + z) - 3 * z * (z + 2) / (z ^ 2 + 6 * z + 6))
    (f' := fun z => z ^ 4 / ((1 + z) * (z ^ 2 + 6 * z + 6) ^ 2))
    (fun z hz => ?_) (fun z hz => by positivity)
  · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
    norm_num at this
    linarith
  · have hW : 1 + z ≠ 0 := by linarith
    have hD : z ^ 2 + 6 * z + 6 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => 3 * z * (z + 2)) (3 * (z + 2) + 3 * z * 1) z := by
      have ha : HasDerivAt (fun z : ℝ => 3 * z) 3 z := by
        simpa using (hasDerivAt_id z).const_mul (3 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => z + 2) 1 z := by
        simpa using (hasDerivAt_id z).add_const 2
      exact ha.mul hb
    have h3 : HasDerivAt (fun z : ℝ => z ^ 2 + 6 * z + 6) (2 * z + 6) z := by
      simpa using ((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul (6 : ℝ))).add_const 6
    refine ((h1.log hW).sub (h2.div h3 hD)).congr_deriv ?_
    field_simp
    ring

/-- `log q < L₊(q)` for `q > 1`. -/
theorem nsr_log_lt_Lp {q : ℝ} (hq : 1 < q) : Real.log q < nsrLp q := by
  have hmono := nsr_strictMonoOn_Ici (a := 1) (f := fun z => nsrLp z - Real.log z)
    (f' := fun z => (z - 1) ^ 4 / (6 * z ^ 2 * (z + 1) ^ 2)) (fun z hz => ?_) (fun z hz => by
      have : 0 < z - 1 := by linarith
      have : 0 < z := by linarith
      positivity)
  · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq.le) hq
    simp only [nsrLp, Real.log_one] at this
    norm_num at this
    unfold nsrLp
    linarith
  · have hz : 0 < z := by linarith
    have h1 : HasDerivAt (fun z : ℝ => (z - 1) * (z ^ 2 + 10 * z + 1))
        (1 * (z ^ 2 + 10 * z + 1) + (z - 1) * (2 * z + 10)) z := by
      have ha : HasDerivAt (fun z : ℝ => z - 1) 1 z := by simpa using (hasDerivAt_id z).sub_const 1
      have hb : HasDerivAt (fun z : ℝ => z ^ 2 + 10 * z + 1) (2 * z + 10) z := by
        have := ((hasDerivAt_pow 2 z).add ((hasDerivAt_id z).const_mul (10 : ℝ))).add_const 1
        simpa [mul_comm] using this
      exact ha.mul hb
    have h2 : HasDerivAt (fun z : ℝ => 6 * z * (z + 1)) (6 * (z + 1) + 6 * z * 1) z := by
      have ha : HasDerivAt (fun z : ℝ => 6 * z) 6 z := by
        simpa using (hasDerivAt_id z).const_mul (6 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => z + 1) 1 z := by simpa using (hasDerivAt_id z).add_const 1
      exact ha.mul hb
    have := (h1.div h2 (by positivity)).sub (Real.hasDerivAt_log hz.ne')
    refine this.congr_deriv ?_
    field_simp
    ring

/-- The exact normalized incoming secant `v = Sec(t, 1 - t, t + x)`
`= 1 + (1 - t)²/W - (1 - t) log W/x`. -/
noncomputable def nsrSecN (t x : ℝ) : ℝ :=
  1 + (1 - t) ^ 2 / (1 + x) - (1 - t) * Real.log (1 + x) / x

/-- The rational secant upper bound `vBar = 1 + (1 - t)²/W - (2(1 - t)/X)(1 + x²/(3X²))`. -/
noncomputable def nsrVbar (t x : ℝ) : ℝ :=
  1 + (1 - t) ^ 2 / (1 + x) - 2 * (1 - t) / (x + 2) * (1 + x ^ 2 / (3 * (x + 2) ^ 2))

/-- The secant ceiling from the reciprocal-mean logarithm bound. -/
noncomputable def nsrVJensen (t x : ℝ) : ℝ :=
  1 + (1 - t) ^ 2 / (1 + x) - 3 * (1 - t) * (x + 2) / (x ^ 2 + 6 * x + 6)

theorem nsr_secN_lt_jensen {t x : ℝ} (hx : 0 < x) (ht : t < 1) :
    nsrSecN t x < nsrVJensen t x := by
  have hc : 0 < 1 - t := by linarith
  have hlog := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (nsr_log_one_add_jensen hx) hc) hx
  have e : (1 - t) * (3 * x * (x + 2) / (x ^ 2 + 6 * x + 6)) / x =
      3 * (1 - t) * (x + 2) / (x ^ 2 + 6 * x + 6) := by
    field_simp
  unfold nsrSecN nsrVJensen
  rw [e] at hlog
  linarith

/-- `v < vBar` (from `nsr_log_one_add_gt`). -/
theorem nsr_secN_lt_vbar {t x : ℝ} (hx : 0 < x) (ht : t < 1) : nsrSecN t x < nsrVbar t x := by
  have h := nsr_log_one_add_gt hx
  unfold nsrSecN nsrVbar
  have h1 : 0 < 1 - t := by linarith
  have e : 2 * (1 - t) / (x + 2) * (1 + x ^ 2 / (3 * (x + 2) ^ 2)) =
      (1 - t) * (2 * x / (x + 2) + 2 * x ^ 3 / (3 * (x + 2) ^ 3)) / x := by
    field_simp
  rw [e]
  have : (1 - t) * (2 * x / (x + 2) + 2 * x ^ 3 / (3 * (x + 2) ^ 3)) / x <
      (1 - t) * Real.log (1 + x) / x := by
    apply div_lt_div_of_pos_right _ hx
    exact mul_lt_mul_of_pos_left h h1
  linarith

/-- The rational floor `F_ℓ = 1 + p²q/W² - (p/W)(q² + 10q + 1)/(6(q + 1))`. -/
noncomputable def nsrFl (t x q : ℝ) : ℝ :=
  1 + (t + x) ^ 2 * q / (1 + x) ^ 2 - (t + x) / (1 + x) * ((q ^ 2 + 10 * q + 1) / (6 * (q + 1)))

/-- `F_{p/W}(q) > F_ℓ` for `q > 1`. -/
theorem nsr_m2F_gt_Fl {t x q : ℝ} (hq : 1 < q) (hp : 0 < t + x) (hx : 0 < 1 + x) :
    nsrFl t x q < m2F ((t + x) / (1 + x)) q := by
  rw [m2F_of_ne hq.ne']
  have hL := nsr_log_lt_Lp hq
  unfold nsrFl
  unfold nsrLp at hL
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have he : 0 < (t + x) / (1 + x) := by positivity
  have e1 : (t + x) / (1 + x) * ((q ^ 2 + 10 * q + 1) / (6 * (q + 1))) =
      (t + x) / (1 + x) * q * ((q - 1) * (q ^ 2 + 10 * q + 1) / (6 * q * (q + 1))) / (q - 1) := by
    field_simp
  have e2 : ((t + x) / (1 + x)) ^ 2 * q = (t + x) ^ 2 * q / (1 + x) ^ 2 := by
    rw [div_pow]; ring
  rw [e1, ← e2]
  have : (t + x) / (1 + x) * q * Real.log q / (q - 1) <
      (t + x) / (1 + x) * q * ((q - 1) * (q ^ 2 + 10 * q + 1) / (6 * q * (q + 1))) / (q - 1) := by
    apply div_lt_div_of_pos_right _ hq1
    exact mul_lt_mul_of_pos_left hL (by positivity)
  linarith

/-- **The relaxation comparison**: if
`v ≤ vBar`, `L ≤ LBar`, the `v`- and `L`-coefficients are nonpositive, `F_ℓ ≤ v`, `m ≥ 0` and
`N(vBar, LBar) - m(vBar - F_ℓ) > 0`, then `N(v, L) > 0`. -/
theorem nsr_N_pos_of_relax {t x k q v L vb Lb Fl m : ℝ} (hv : v ≤ vb) (hL : L ≤ Lb)
    (hNv : nsrNv t x k q ≤ 0) (hNL : nsrNL t x k q ≤ 0) (hF : Fl ≤ v) (hm : 0 ≤ m)
    (hP : 0 < nsrN t x k q vb Lb - m * (vb - Fl)) : 0 < nsrN t x k q v L := by
  rw [nsrN_sub_v t x k q v vb L, nsrN_sub_L t x k q vb L Lb]
  have h1 : 0 ≤ (v - vb) * nsrNv t x k q := mul_nonneg_of_nonpos_of_nonpos (by linarith) hNv
  have h2 : 0 ≤ (L - Lb) * nsrNL t x k q := mul_nonneg_of_nonpos_of_nonpos (by linarith) hNL
  have h3 : 0 ≤ m * (vb - Fl) := mul_nonneg hm (by linarith)
  linarith

end SmoothedOctagon
