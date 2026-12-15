/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.TurnSecant
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Comparison

/-!
# Case M2, reverse successor: the centre gap `d² + 2cd > 4`

Lemma 1: raising the incoming norm `u` to the ceiling `U(a/S)` and then the central margin `b`
to `b* = K/T - a` strictly raises the transported norm; the monotonicity in `b` is proved from
`log y ≤ y - 1`. Lemma 2: `d² + 2cd > 4`. The incoming secant is below the chord average `V_ch`
(chord identity), and the envelope is increasing in `v`. The cleared difference between
`g_d(r₀)` and that envelope is affine in the central scale. Its slope and its value at the
boundary `r₀ = d` are positive, so it contradicts `g_d(r₀) ≤ g_d(r) ≤ w`.

## Main API

* `nsr_w_mono_u`: the transported norm is affine increasing in `u`.
* `nsr_wU_lt_star`: Lemma 1, `w_U(b) < w_U(b*)`.
* `nsr_sec_lt_chord`: `Sec(a, c, d) < (g_c(a) + g_c(d))/2` when `ad < c²`.
* `nsrGapD`, `nsrGapChord`: the normalized norm difference and chord ceiling.
* `nsr_gap_chord_pos`, `nsr_gap_normalize`: positivity by the affine scale comparison.
* `nsr_centre_gap'`: Lemma 2, `d² + 2cd > 4`.
-/

@[expose] public section

namespace SmoothedOctagon

/-- The transported norm with central stationarity imposed, as a function of `u`. -/
noncomputable def nsrWU (a b c d u v : ℝ) : ℝ := m2wOf a c d u v (m2h a b c u v)

/-- The transported norm is affine in `u` with slope `K(aK + SY)/(aQ²)`. -/
theorem nsr_w_mono_u {a b c d u U v : ℝ} (ha : 0 < a) (hd : 0 < d) :
    nsrWU a b c d U v - nsrWU a b c d u v =
      (U - u) * ((a ^ 2 + 4) * (a * (a ^ 2 + 4) + (a + b) * m2Y a c d) / (a * (d ^ 2
        + 4) ^ 2)) := by
  unfold nsrWU m2wOf m2h m2Y
  have hK : a ^ 2 + 4 ≠ 0 := by positivity
  have hQ : d ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- **Lemma 1** (monotonicity in `b`): with the upper incident norm, the transported norm at `b`
is strictly below the one at `b* = K/T - a`, for `2a < a + b < K/T`. -/
theorem nsr_wU_lt_star {a b c d v : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (had : a < d)
    (hbs : (a + b) * (a + c) < a ^ 2 + 4) :
    nsrWU a b c d (m2U (a / (a + b))) v <
      nsrWU a (m2bStar a c) c d (m2U (a / (a + m2bStar a c))) v := by
  have hd : 0 < d := by linarith
  have hT : 0 < a + c := by linarith
  have hK : 0 < a ^ 2 + 4 := by positivity
  have hS : 0 < a + b := by linarith
  set Ss := (a ^ 2 + 4) / (a + c) with hSs
  have hSS : a + b < Ss := by rw [hSs, lt_div_iff₀ hT]; linarith
  have hb' : a + m2bStar a c = Ss := by unfold m2bStar; ring
  have hY : 0 < m2Y a c d := by unfold m2Y; nlinarith
  -- the diagonal increases: `h* - h = (K/16)(2a(1/S* - 1/S) - log(ST/K))`
  have hlog : Real.log ((m2bStar a c + a) * (a + c) / (a ^ 2 + 4)) = 0 := by
    rw [show (m2bStar a c + a) * (a + c) / (a ^ 2 + 4) = 1 by
      rw [add_comm, hb', hSs]; field_simp]
    exact Real.log_one
  have hL : Real.log ((b + a) * (a + c) / (a ^ 2 + 4)) ≤ (b + a) * (a + c) / (a ^ 2 + 4) - 1 :=
    Real.log_le_sub_one_of_pos (by have : 0 < b := by linarith
                                   positivity)
  have hdiff : m2h a (m2bStar a c) c (m2U (a / (a + m2bStar a c))) v -
      m2h a b c (m2U (a / (a + b))) v =
      (a ^ 2 + 4) / 16 * (2 * a * (1 / Ss - 1 / (a + b)) -
        Real.log ((b + a) * (a + c) / (a ^ 2 + 4))) := by
    unfold m2h m2Stat
    rw [hlog, hb']
    have hbs' : m2bStar a c + a = Ss := by rw [add_comm]; exact hb'
    rw [hbs']
    generalize Real.log ((b + a) * (a + c) / (a ^ 2 + 4)) = L
    unfold m2U
    have hSs0 : Ss ≠ 0 := by positivity
    have hab0 : a + b ≠ 0 := by linarith
    have hba0 : b + a ≠ 0 := by linarith
    field_simp
    ring
  have hh : 0 < m2h a (m2bStar a c) c (m2U (a / (a + m2bStar a c))) v -
      m2h a b c (m2U (a / (a + b))) v := by
    rw [hdiff]
    apply mul_pos (by positivity)
    have hSs0 : 0 < Ss := by linarith
    have e : (b + a) * (a + c) / (a ^ 2 + 4) = (a + b) / Ss := by rw [hSs]; field_simp; ring
    rw [e] at hL ⊢
    have key : 0 < (1 - (a + b) / Ss) * (1 - 2 * a / (a + b)) := by
      apply mul_pos
      · rw [sub_pos, div_lt_one hSs0]; exact hSS
      · rw [sub_pos, div_lt_one hS]; linarith
    have e2 : (1 - (a + b) / Ss) * (1 - 2 * a / (a + b)) =
        2 * a * (1 / Ss - 1 / (a + b)) + (1 - (a + b) / Ss) := by field_simp; ring
    linarith
  -- the ceiling increases
  have hU : m2U (a / (a + b)) < m2U (a / (a + m2bStar a c)) := by
    rw [hb']
    unfold m2U
    have h1 : a / Ss < a / (a + b) := div_lt_div_of_pos_left ha hS hSS
    have h2 : a / (a + b) < 1 / 2 := by rw [div_lt_iff₀ hS]; linarith
    have h3 : 0 < a / Ss := by positivity
    nlinarith
  -- combine: `w = (K²u + 16hY + vY²)/Q²` is increasing in `u` and `h`
  unfold nsrWU m2wOf
  have hQ : 0 < (d ^ 2 + 4) ^ 2 := by positivity
  apply div_lt_div_of_pos_right _ hQ
  have := mul_lt_mul_of_pos_left hU (by positivity : (0 : ℝ) < (a ^ 2 + 4) ^ 2)
  nlinarith

/-- **The chord bound**: for `0 < a < d` with `ad < c²`, the secant lies strictly below the chord
average, `Sec(a, c, d) < (g_c(a) + g_c(d))/2`. -/
theorem nsr_sec_lt_chord {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (had : a < d) (hlc : a * d < c ^ 2) :
    m2Sec a c d < (m2g c a + m2g c d) / 2 := by
  have hd : 0 < d := by linarith
  have hda : 0 < d - a := by linarith
  set ga := m2g c a
  set gd := m2g c d
  have hanti : StrictAntiOn (fun s => nsrG c s - (ga * (s - a) + (gd - ga) * (s - a) ^ 2 / (2
    * (d - a))))
      (Set.Icc a d) := by
    have hderiv : ∀ s, a ≤ s → HasDerivAt (fun s => nsrG c s - (ga * (s - a) + (gd - ga) * (s
      - a) ^ 2 / (2 * (d - a))))
        (m2g c s - (ga + (gd - ga) * (s - a) / (d - a))) s := by
      intro s hs
      have h0 : 0 < c + s := by linarith
      have h1 : HasDerivAt (fun s : ℝ => s - a) 1 s := by simpa using (hasDerivAt_id s).sub_const a
      have := (nsr_hasDerivAt_G h0).sub ((h1.const_mul ga).add (((h1.pow 2).const_mul (gd
        - ga)).div_const
        (2 * (d - a))))
      refine this.congr_deriv ?_
      field_simp
      ring
    apply strictAntiOn_of_deriv_neg (convex_Icc a d)
    · exact fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs.1.le).deriv]
      have hcs : 0 < c + s := by linarith [hs.1]
      have e : (ga + (gd - ga) * (s - a) / (d - a)) - m2g c s =
          c * (s - a) * (d - s) * (c ^ 2 * (a + d + 2 * c) + (c ^ 2 - a * d) * s) /
            ((a + c) ^ 2 * (c + d) ^ 2 * (c + s) ^ 2) := by
        simp only [ga, gd]; unfold m2g; field_simp; ring
      have : 0 < c * (s - a) * (d - s) * (c ^ 2 * (a + d + 2 * c) + (c ^ 2 - a * d) * s) /
          ((a + c) ^ 2 * (c + d) ^ 2 * (c + s) ^ 2) := by
        apply div_pos _ (by positivity)
        apply mul_pos (mul_pos (mul_pos hc (by linarith [hs.1])) (by linarith [hs.2]))
        have : 0 < (c ^ 2 - a * d) * s := mul_pos (by linarith) (by linarith [hs.1])
        positivity
      linarith
  have := hanti (Set.left_mem_Icc.2 had.le) (Set.right_mem_Icc.2 had.le) had
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_zero] at this
  rw [nsr_sec_eq_G ha.le hc hd.le had.ne, div_lt_iff₀ hda]
  have e : (gd - ga) * (d - a) ^ 2 / (2 * (d - a)) = (gd - ga) * (d - a) / 2 := by field_simp
  rw [e] at this
  linarith

/-- The cleared difference between the switching floor and the transported ceiling. -/
noncomputable def nsrGapD (t x k v : ℝ) : ℝ :=
  (k + 2 * t * x + x ^ 2) ^ 2 - (t + x) * (1 + x) * (k + 2 * t * x + x ^ 2) +
    (t + x) ^ 2 * (1 + x) ^ 2 -
    (k ^ 2 - k * t + t ^ 2 + (k / t * (v - 1 + t ^ 2) + t * (2 - t)) * (x * (x + 2)) +
      v * (x * (x + 2)) ^ 2)

/-- The mean of the two endpoint switching ceilings. -/
noncomputable def nsrGapChord (t x : ℝ) : ℝ :=
  1 - (t * (1 - t) + (1 - t) * (t + x) / (1 + x) ^ 2) / 2

/-- The chord ceiling leaves a positive switching-floor gap. Its cleared difference is
increasing in the central scale and is already positive where the two margins agree. -/
theorem nsr_gap_chord_pos {t x k : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : 0 < x)
    (htX : t * (x + 2) < 1) (hk : 2 * t + x * (x + 2) ≤ k) :
    0 < nsrGapD t x k (nsrGapChord t x) := by
  have hc : 0 < 1 - t := by linarith
  have hW : 0 < 1 + x := by positivity
  have hX : 0 < x + 2 := by positivity
  have hdeficit : 0 < m2U t - nsrGapChord t x := by
    have e : m2U t - nsrGapChord t x =
        (1 - t) * x * (1 - t * (x + 2)) / (2 * (1 + x) ^ 2) := by
      unfold m2U nsrGapChord
      field_simp
      ring
    rw [e]
    have : 0 < 1 - t * (x + 2) := by linarith
    positivity
  have hslope : 0 < (1 - t) * x * (1 + 2 * x) +
      x * (x + 2) / t * (m2U t - nsrGapChord t x) := by positivity
  have hboundary : 0 < nsrGapD t x (2 * t + x * (x + 2)) (nsrGapChord t x) := by
    have e : nsrGapD t x (2 * t + x * (x + 2)) (nsrGapChord t x) =
        (1 - t) * x ^ 2 / (2 * t * (1 + x) ^ 2) *
          (x * (x + 2) ^ 2 * (1 + t ^ 2 * (x + 2)) + t * x ^ 3 * (3 * x + 7) +
            2 * t * (x ^ 2 - x + 1)) := by
      unfold nsrGapD nsrGapChord
      field_simp
      ring
    rw [e]
    have : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    positivity
  have e : nsrGapD t x k (nsrGapChord t x) =
      nsrGapD t x (2 * t + x * (x + 2)) (nsrGapChord t x) +
        (k - (2 * t + x * (x + 2))) * ((1 - t) * x * (1 + 2 * x) +
          x * (x + 2) / t * (m2U t - nsrGapChord t x)) := by
    unfold nsrGapD m2U
    field_simp
    ring
  rw [e]
  have := mul_nonneg (sub_nonneg.mpr hk) hslope.le
  linarith

/-- The physical switching-floor gap agrees with the normalized affine comparison. -/
theorem nsr_gap_normalize {a c d v : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (d ^ 2 + 4) ^ 2 * (m2g d ((d ^ 2 + 4) / (c + d) - d) -
      nsrWU a (m2bStar a c) c d (m2U (a / (a + m2bStar a c))) v) =
      (a + c) ^ 4 * nsrGapD (a / (a + c)) ((d - a) / (a + c))
        ((a ^ 2 + 4) / (a + c) ^ 2) v := by
  have hT : 0 < a + c := by linarith
  have hW : 0 < c + d := by linarith
  have hK : 0 < a ^ 2 + 4 := by positivity
  have hb' : a + m2bStar a c = (a ^ 2 + 4) / (a + c) := by unfold m2bStar; ring
  have hlog : Real.log ((m2bStar a c + a) * (a + c) / (a ^ 2 + 4)) = 0 := by
    rw [show (m2bStar a c + a) * (a + c) / (a ^ 2 + 4) = 1 by
      rw [add_comm, hb']; field_simp]
    exact Real.log_one
  unfold nsrWU m2wOf m2h m2Stat m2Y nsrGapD
  rw [hlog]
  rw [show m2bStar a c + a = (a ^ 2 + 4) / (a + c) by rw [add_comm]; exact hb', hb']
  unfold m2g m2U
  rw [show d + ((d ^ 2 + 4) / (c + d) - d) = (d ^ 2 + 4) / (c + d) by ring]
  have hdr : 0 < (d ^ 2 + 4) / (c + d) := by positivity
  field_simp
  ring

/-- **Lemma 2** (the centre gap): `d² + 2cd > 4`. -/
theorem nsr_centre_gap' (W : M2Window) : 4 < W.d ^ 2 + 2 * W.c * W.d := by
  have ha := W.a_pos
  have hc : 0 < W.c := by linarith [W.a_lt_c]
  have hd : 0 < W.d := by linarith [W.a_lt_d]
  have hr : 0 < W.r := by linarith [W.a_le_r]
  have hb : 0 < W.b := by linarith [W.a_lt_b]
  have hT : 0 < W.a + W.c := by positivity
  have hWp : 0 < W.c + W.d := by positivity
  have hK : 0 < W.a ^ 2 + 4 := by positivity
  have hQ : 0 < W.d ^ 2 + 4 := by positivity
  by_contra hcon
  push Not at hcon
  -- `w ≤ w_U(b) < w_U(b*)`
  have hw1 : W.w ≤ nsrWU W.a W.b W.c W.d (m2U (W.a / (W.a + W.b))) W.v := by
    have e := nsr_w_mono_u (a := W.a) (b := W.b) (c := W.c) (d := W.d)
      (u := W.u) (U := m2U (W.a / (W.a + W.b))) (v := W.v) ha hd
    have hwu : W.w = nsrWU W.a W.b W.c W.d W.u W.v := by rw [W.w_eq, W.h_eq]; rfl
    have hu := W.u_le
    rw [m2g_eq_m2U (by positivity)] at hu
    have hY : 0 < m2Y W.a W.c W.d := by unfold m2Y; nlinarith [W.a_lt_d]
    have : 0 ≤ (m2U (W.a / (W.a + W.b)) - W.u) * ((W.a ^ 2 + 4) * (W.a * (W.a ^ 2 + 4)
        + (W.a + W.b) * m2Y W.a W.c W.d) / (W.a * (W.d ^ 2 + 4) ^ 2)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hw2 := nsr_wU_lt_star (v := W.v) ha W.a_lt_b hc W.a_lt_d W.central
  -- `v < V_ch` and the envelope increases with `v`
  have hch := nsr_sec_lt_chord ha hc W.a_lt_d W.logconc
  rw [← W.v_eq] at hch
  set Vch := 1 - (W.a * W.c / (W.a + W.c) ^ 2 + W.c * W.d / (W.c + W.d) ^ 2) / 2 with hVch
  have hgch : (m2g W.c W.a + m2g W.c W.d) / 2 = Vch := by
    rw [hVch]; unfold m2g; field_simp; ring
  rw [hgch] at hch
  have hw3 : nsrWU W.a (m2bStar W.a W.c) W.c W.d (m2U (W.a / (W.a + m2bStar W.a W.c))) W.v <
      nsrWU W.a (m2bStar W.a W.c) W.c W.d (m2U (W.a / (W.a + m2bStar W.a W.c))) Vch := by
    have hb' : W.a + m2bStar W.a W.c = (W.a ^ 2 + 4) / (W.a + W.c) := by unfold m2bStar; ring
    have e : nsrWU W.a (m2bStar W.a W.c) W.c W.d (m2U (W.a / (W.a + m2bStar W.a W.c))) Vch -
        nsrWU W.a (m2bStar W.a W.c) W.c W.d (m2U (W.a / (W.a + m2bStar W.a W.c))) W.v =
        (Vch - W.v) * (m2Y W.a W.c W.d * ((W.a ^ 2 + 4) * (W.a + W.c) / W.a + m2Y W.a W.c W.d) /
          (W.d ^ 2 + 4) ^ 2) := by
      unfold nsrWU m2wOf m2h
      rw [hb']
      field_simp
      ring
    have hY : 0 < m2Y W.a W.c W.d := by unfold m2Y; nlinarith [W.a_lt_d]
    have : 0 < (Vch - W.v) * (m2Y W.a W.c W.d * ((W.a ^ 2 + 4) * (W.a + W.c) / W.a
      + m2Y W.a W.c W.d) /
        (W.d ^ 2 + 4) ^ 2) := mul_pos (by linarith) (by positivity)
    linarith
  -- `g_d(r₀) ≤ g_d(r) ≤ w`, `r₀ = Q/W - d ∈ [d, r)`
  set r0 := (W.d ^ 2 + 4) / (W.c + W.d) - W.d with hr0
  have hr0d : W.d ≤ r0 := by
    rw [hr0, le_sub_iff_add_le, le_div_iff₀ hWp]; nlinarith
  have hr0r : r0 < W.r := by
    have := W.factor_d
    rw [hr0, sub_lt_iff_lt_add, div_lt_iff₀ hWp]; nlinarith
  have hg : m2g W.d r0 ≤ m2g W.d W.r := by
    have := nsr_m2g_sub (B := W.d) (s1 := r0) (s2 := W.r) (by linarith) (by linarith)
    have hr0p : 0 < W.d + r0 := by linarith
    have : W.d * (W.r - r0) * (W.d ^ 2 - r0 * W.r) / ((W.d + r0) ^ 2 * (W.d + W.r) ^ 2) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le (by linarith))
      nlinarith
    linarith
  have hwge := W.w_ge
  -- The norm difference is affine in the central scale and positive at the boundary.
  let t := W.a / (W.a + W.c)
  let x := (W.d - W.a) / (W.a + W.c)
  let k := (W.a ^ 2 + 4) / (W.a + W.c) ^ 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hT]
    linarith
  have hx : 0 < x := div_pos (sub_pos.mpr W.a_lt_d) hT
  have htX : t * (x + 2) < 1 := by
    have e : 1 - t * (x + 2) = (W.c ^ 2 - W.a * W.d) / (W.a + W.c) ^ 2 := by
      dsimp [t, x]
      field_simp
      ring
    have : 0 < (W.c ^ 2 - W.a * W.d) / (W.a + W.c) ^ 2 :=
      div_pos (sub_pos.mpr W.logconc) (by positivity)
    linarith
  have hk : 2 * t + x * (x + 2) ≤ k := by
    have e : k - (2 * t + x * (x + 2)) =
        (4 - W.d ^ 2 - 2 * W.c * W.d) / (W.a + W.c) ^ 2 := by
      dsimp [t, x, k]
      field_simp
      ring
    have : 0 ≤ (4 - W.d ^ 2 - 2 * W.c * W.d) / (W.a + W.c) ^ 2 :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hchord : Vch = nsrGapChord t x := by
    have hWnorm : 1 + x = (W.c + W.d) / (W.a + W.c) := by
      dsimp [x]
      field_simp
      ring
    unfold nsrGapChord
    rw [hWnorm]
    dsimp [Vch, t, x]
    field_simp
    ring
  have hD : 0 < nsrGapD t x k Vch := by
    rw [hchord]
    exact nsr_gap_chord_pos ht ht1 hx htX hk
  have hid := nsr_gap_normalize (v := Vch) ha hc hd
  change (W.d ^ 2 + 4) ^ 2 * (m2g W.d r0 - nsrWU W.a (m2bStar W.a W.c) W.c W.d
      (m2U (W.a / (W.a + m2bStar W.a W.c))) Vch) =
      (W.a + W.c) ^ 4 * nsrGapD t x k Vch at hid
  have hpos : 0 < (W.d ^ 2 + 4) ^ 2 * (m2g W.d r0 - nsrWU W.a (m2bStar W.a W.c) W.c W.d
      (m2U (W.a / (W.a + m2bStar W.a W.c))) Vch) := by
    rw [hid]
    exact mul_pos (pow_pos hT 4) hD
  have hlt : nsrWU W.a (m2bStar W.a W.c) W.c W.d
      (m2U (W.a / (W.a + m2bStar W.a W.c))) Vch < m2g W.d r0 :=
    sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))
  linarith

end SmoothedOctagon
