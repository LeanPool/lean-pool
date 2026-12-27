/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceAveragedSelection.Basic

/-! # Evolution: mixing, width ramp, replicator dynamics

The width law is derived here from specified
dynamics: mixing relaxation between bulk and
interface densities conserves total population,
the density difference decays geometrically with
exact closed form, densities converge to the
uniform density over total measure, and the
average fitness along the mixing orbit has exact
geometric deviation from the uniform-density
effective fitness proved in Basic. A width ramp
crosses the critical width in finite steps and
stays past it, flipping selection. The discrete
replicator dynamics at the derived effective
fitness keep the share in the unit interval, the
share ratio multiplies by the fitness ratio each
step with exact geometric closed form, the share
moves in the direction of the selection regime and
is pinned at neutrality, accumulated share change
telescopes, and the losing share decays
geometrically. Mixing and replicator dynamics are
declared model dynamics, separate from physical
interpretation. Candidate only, no added numbers,
declared inputs only.
-/

namespace LeanPool.InterfaceAveragedSelection

public section

/-! ## Power helpers -/

theorem nat_cast_succ (n : Nat) :
    (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by simp

theorem pow_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    0 ≤ q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hpow : q ^ (k + 1) = q ^ k * q := by grind
    rw [hpow]; exact Rat.mul_nonneg ih hq

theorem pow_succ_rat (q : Rat) (k : Nat) :
    q ^ (k + 1) = q ^ k * q := by grind

theorem pow_mul_le_one {q : Rat} (hq : 0 ≤ q)
    (_hq1 : q ≤ 1) (n : Nat) :
    (1 + n * (1 - q)) * q ^ n ≤ 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have hcast := nat_cast_succ k
    have hpow := pow_succ_rat q k
    have hqpow := pow_nonneg hq k
    have hfactor : (1 + ((k : Rat) + 1) * (1 - q)) * q
        ≤ 1 + k * (1 - q) := by
      have h1 : (0 : Rat) ≤ k * (1 - q) ^ 2 :=
        Rat.mul_nonneg (nat_cast_nonneg k) (sq_nonneg_rat (1 - q))
      have h2 := sq_nonneg_rat (1 - q)
      grind
    have h3 : (1 + ((k : Rat) + 1) * (1 - q)) * (q ^ k * q)
        = q ^ k * ((1 + ((k : Rat) + 1) * (1 - q)) * q) := by
      grind
    rw [hcast, hpow, h3]
    have h4 : q ^ k * ((1 + ((k : Rat) + 1) * (1 - q)) * q)
        ≤ q ^ k * (1 + k * (1 - q)) :=
      Rat.mul_le_mul_of_nonneg_left hfactor hqpow
    grind

theorem pow_lt_eps {q eps : Rat} (hq : 0 ≤ q)
    (hq1 : q < 1) (he : 0 < eps) :
    ∃ n : Nat, q ^ n < eps := by
  by_cases hq0 : q = 0
  · exact ⟨1, by rw [hq0]; grind⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (eps * (1 - q)))
    refine ⟨n, ?_⟩
    by_cases h : q ^ n < eps
    · exact h
    · exfalso
      have hprod : (0 : Rat) < eps * (1 - q) :=
        Rat.mul_pos he (by grind)
      have hn2 : (1 : Rat) < n * (eps * (1 - q)) :=
        (Rat.div_lt_iff hprod).mp hn
      have hclaim := pow_mul_le_one hq (by grind) n
      have hpos : (0 : Rat) ≤ 1 + n * (1 - q) := by
        have hh := Rat.mul_nonneg (nat_cast_nonneg n)
          (show (0 : Rat) ≤ 1 - q by grind)
        grind
      have hmul : (1 + n * (1 - q)) * eps
          ≤ (1 + n * (1 - q)) * q ^ n :=
        Rat.mul_le_mul_of_nonneg_left (by grind) hpos
      grind

/-! ## Width ramp -/

/-- Width ramp: start plus step count times step. -/
@[expose] def ramp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d

theorem ramp_succ (s0 d : Rat) (n : Nat) :
    ramp s0 d (n + 1) = ramp s0 d n + d := by
  unfold ramp; rw [nat_cast_succ]; grind

theorem ramp_mono {s0 d : Rat} (hd : 0 < d)
    {m n : Nat} (h : m ≤ n) : ramp s0 d m ≤ ramp s0 d n := by
  unfold ramp
  have hcast : (m : Rat) ≤ n := by
    induction n with
    | zero =>
      have : m = 0 := by omega
      rw [this]; grind
    | succ k ih =>
      by_cases hm : m ≤ k
      · have := ih hm; rw [nat_cast_succ]; grind
      · have : m = k + 1 := by omega
        rw [this, nat_cast_succ]; grind
  have hh := Rat.mul_le_mul_of_nonneg_right hcast
    (by grind : (0:Rat) ≤ d)
  grind

theorem ramp_crosses {s0 d bound : Rat} (hd : 0 < d) :
    ∃ n : Nat, bound < ramp s0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((bound - s0) / d)
  refine ⟨n, ?_⟩
  have hn2 : bound - s0 < n * d :=
    (Rat.div_lt_iff hd).mp hn
  unfold ramp; grind

theorem pow_pos_of_pos {q : Rat} (hq : 0 < q) (n : Nat) :
    0 < q ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_rat]; exact Rat.mul_pos ih hq

theorem pow_div_rat (x y : Rat) (n : Nat) :
    (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    rw [pow_succ_rat, ih, pow_succ_rat x k, pow_succ_rat y k]
    grind

/-! ## Mixing dynamics

Declared model dynamics, separate from physical
interpretation. Bulk density u over measure H,
interface density v over measure sigma, mixing
rate lam: each step moves both densities toward
each other in proportion to the other sector's
share of total measure, conserving total
population H times u plus sigma times v. -/

/-- One mixing relaxation step on densities
(bulk, interface). -/
@[expose] def mixStep (H sigma lam : Rat)
    (st : Rat × Rat) : Rat × Rat :=
  (st.1 - lam * sigma / (H + sigma) * (st.1 - st.2),
   st.2 + lam * H / (H + sigma) * (st.1 - st.2))

/-- Densities after n mixing steps. -/
@[expose] def seqMix (H sigma lam : Rat) (st : Rat × Rat) :
    Nat → Rat × Rat
  | 0 => st
  | n + 1 => mixStep H sigma lam (seqMix H sigma lam st n)

/-- Bulk density after n mixing steps. -/
@[expose] def uAt (H sigma lam u0 v0 : Rat) (n : Nat) :
    Rat :=
  (seqMix H sigma lam (u0, v0) n).1
/-- Interface density after n mixing steps. -/
@[expose] def vAt (H sigma lam u0 v0 : Rat) (n : Nat) :
    Rat :=
  (seqMix H sigma lam (u0, v0) n).2

theorem uAt_succ (H sigma lam u0 v0 : Rat) (n : Nat) :
    uAt H sigma lam u0 v0 (n + 1)
      = uAt H sigma lam u0 v0 n
        - lam * sigma / (H + sigma)
          * (uAt H sigma lam u0 v0 n
            - vAt H sigma lam u0 v0 n) := rfl

theorem vAt_succ (H sigma lam u0 v0 : Rat) (n : Nat) :
    vAt H sigma lam u0 v0 (n + 1)
      = vAt H sigma lam u0 v0 n
        + lam * H / (H + sigma)
          * (uAt H sigma lam u0 v0 n
            - vAt H sigma lam u0 v0 n) := rfl

theorem mix_total_conserved {H sigma lam u0 v0 : Rat}
    (_htot : H + sigma ≠ 0) (n : Nat) :
    H * uAt H sigma lam u0 v0 n
        + sigma * vAt H sigma lam u0 v0 n
      = H * u0 + sigma * v0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [uAt_succ, vAt_succ]
    have hstep : H * (uAt H sigma lam u0 v0 k
          - lam * sigma / (H + sigma)
            * (uAt H sigma lam u0 v0 k
              - vAt H sigma lam u0 v0 k))
        + sigma * (vAt H sigma lam u0 v0 k
          + lam * H / (H + sigma)
            * (uAt H sigma lam u0 v0 k
              - vAt H sigma lam u0 v0 k))
        = H * uAt H sigma lam u0 v0 k
          + sigma * vAt H sigma lam u0 v0 k := by grind
    rw [hstep, ih]

theorem mix_diff_succ {H sigma lam u0 v0 : Rat}
    (htot : H + sigma ≠ 0) (n : Nat) :
    uAt H sigma lam u0 v0 (n + 1)
        - vAt H sigma lam u0 v0 (n + 1)
      = (1 - lam) * (uAt H sigma lam u0 v0 n
        - vAt H sigma lam u0 v0 n) := by
  rw [uAt_succ, vAt_succ]; grind

theorem mix_diff_closed {H sigma lam u0 v0 : Rat}
    (htot : H + sigma ≠ 0) (n : Nat) :
    uAt H sigma lam u0 v0 n - vAt H sigma lam u0 v0 n
      = (1 - lam) ^ n * (u0 - v0) := by
  induction n with
  | zero => show u0 - v0 = (1 - lam) ^ 0 * (u0 - v0); grind
  | succ k ih =>
    rw [mix_diff_succ htot k, ih, pow_succ_rat]; grind

theorem mix_u_closed {H sigma lam u0 v0 : Rat}
    (htot : H + sigma ≠ 0) (n : Nat) :
    uAt H sigma lam u0 v0 n
      = (H * u0 + sigma * v0) / (H + sigma)
        + sigma / (H + sigma) * ((1 - lam) ^ n * (u0 - v0)) := by
  have hcons := mix_total_conserved (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hdiff := mix_diff_closed (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  grind

theorem mix_v_closed {H sigma lam u0 v0 : Rat}
    (htot : H + sigma ≠ 0) (n : Nat) :
    vAt H sigma lam u0 v0 n
      = (H * u0 + sigma * v0) / (H + sigma)
        - H / (H + sigma) * ((1 - lam) ^ n * (u0 - v0)) := by
  have hcons := mix_total_conserved (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hdiff := mix_diff_closed (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  grind

theorem mix_nonneg {H sigma lam u0 v0 : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0)
    (n : Nat) :
    0 ≤ uAt H sigma lam u0 v0 n ∧
    0 ≤ vAt H sigma lam u0 v0 n := by
  induction n with
  | zero => exact ⟨hu0, hv0⟩
  | succ k ih =>
    have htot : (0:Rat) < H + sigma := by grind
    have hcu : (0:Rat) ≤ lam * sigma / (H + sigma) :=
      div_nonneg_of_nonneg (Rat.mul_nonneg hlam0 hs)
        (by grind)
    have hcu1 : lam * sigma / (H + sigma) ≤ 1 := by
      rw [div_le_iff_of_pos htot]
      have h1 : lam * sigma ≤ 1 * sigma :=
        Rat.mul_le_mul_of_nonneg_right hlam1 hs
      grind
    have hcv : (0:Rat) ≤ lam * H / (H + sigma) :=
      div_nonneg_of_nonneg
        (Rat.mul_nonneg hlam0 (by grind)) (by grind)
    have hcv1 : lam * H / (H + sigma) ≤ 1 := by
      rw [div_le_iff_of_pos htot]
      have h1 : lam * H ≤ 1 * H :=
        Rat.mul_le_mul_of_nonneg_right hlam1 (by grind)
      grind
    constructor
    · rw [uAt_succ]
      have e : uAt H sigma lam u0 v0 k
          - lam * sigma / (H + sigma)
            * (uAt H sigma lam u0 v0 k
              - vAt H sigma lam u0 v0 k)
          = (1 - lam * sigma / (H + sigma))
              * uAt H sigma lam u0 v0 k
            + lam * sigma / (H + sigma)
              * vAt H sigma lam u0 v0 k := by grind
      rw [e]
      have h1 := Rat.mul_nonneg (show (0:Rat)
        ≤ 1 - lam * sigma / (H + sigma) by grind) ih.1
      have h2 := Rat.mul_nonneg hcu ih.2
      grind
    · rw [vAt_succ]
      have e : vAt H sigma lam u0 v0 k
          + lam * H / (H + sigma)
            * (uAt H sigma lam u0 v0 k
              - vAt H sigma lam u0 v0 k)
          = lam * H / (H + sigma)
              * uAt H sigma lam u0 v0 k
            + (1 - lam * H / (H + sigma))
              * vAt H sigma lam u0 v0 k := by grind
      rw [e]
      have h1 := Rat.mul_nonneg hcv ih.1
      have h2 := Rat.mul_nonneg (show (0:Rat)
        ≤ 1 - lam * H / (H + sigma) by grind) ih.2
      grind

theorem mix_avg_closed {H sigma lam a c u0 v0 : Rat}
    (htot : H + sigma ≠ 0)
    (hP : H * u0 + sigma * v0 ≠ 0) (n : Nat) :
    avgFitnessState H sigma a c
        (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
      = effFit a c H sigma
        + H * sigma * (a - c)
          / ((H + sigma) * (H * u0 + sigma * v0))
          * ((1 - lam) ^ n * (u0 - v0)) := by
  have hcons := mix_total_conserved (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hdiff := mix_diff_closed (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hu := mix_u_closed (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hv := mix_v_closed (H := H) (sigma := sigma)
      (lam := lam) (u0 := u0) (v0 := v0) htot n
  have hnum : H * uAt H sigma lam u0 v0 n * a
        + sigma * vAt H sigma lam u0 v0 n * c
      = (H * u0 + sigma * v0) * effFit a c H sigma
        + H * sigma * (a - c) / (H + sigma)
          * ((1 - lam) ^ n * (u0 - v0)) := by
    rw [hu, hv, effFit_eq htot]; grind
  unfold avgFitnessState
  rw [hcons, hnum]
  have key : ∀ P tot K diff eff : Rat, P ≠ 0 → tot ≠ 0 →
      (P * eff + K / tot * diff) / P
        = eff + K / (tot * P) * diff := by
    intro P tot K diff eff hP' htot'; grind
  exact key _ _ _ _ _ hP htot

/-! ## Discrete replicator dynamics

Declared model dynamics, separate from physical
interpretation. -/

/-- One discrete replicator selection step on the
share of type one at fitness e against rival b. -/
@[expose] def shareStep (e b x : Rat) : Rat :=
  x * e / (x * e + (1 - x) * b)

/-- Share after n selection steps. -/
@[expose] def shareAt (e b x0 : Rat) : Nat → Rat
  | 0 => x0
  | n + 1 => shareStep e b (shareAt e b x0 n)

/-- Share ratio of type one against the rival. -/
@[expose] def shareRatio (x : Rat) : Rat := x / (1 - x)

/-- Finite sum over steps below n. -/
@[expose] def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem share_denom_pos {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < x * e + (1 - x) * b := by
  by_cases hx : x = 1
  · rw [hx]; grind
  · have h1 : (0:Rat) ≤ x * e :=
      Rat.mul_nonneg hx0 (by grind)
    have h2 : (0:Rat) < (1 - x) * b :=
      Rat.mul_pos (by grind) hb
    grind

theorem shareStep_mem {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ shareStep e b x ∧ shareStep e b x ≤ 1 := by
  have hden := share_denom_pos he hb hx0 hx1
  unfold shareStep
  constructor
  · exact div_nonneg_of_nonneg (Rat.mul_nonneg hx0 (by grind))
      (by grind)
  · rw [div_le_iff_of_pos hden]
    have h1 : (0:Rat) ≤ (1 - x) * b :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

theorem shareStep_pos {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < shareStep e b x := by
  have hden := share_denom_pos he hb (by grind) hx1
  unfold shareStep
  exact div_pos_of_pos (Rat.mul_pos hx0 he) hden

theorem shareStep_lt_one {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    shareStep e b x < 1 := by
  have hden := share_denom_pos he hb hx0 (by grind)
  unfold shareStep
  rw [div_lt_iff_of_pos hden]
  have h1 : (0:Rat) < (1 - x) * b :=
    Rat.mul_pos (by grind) hb
  grind

theorem one_sub_shareStep {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - shareStep e b x
      = (1 - x) * b / (x * e + (1 - x) * b) := by
  have hden : x * e + (1 - x) * b ≠ 0 := by
    have := share_denom_pos he hb hx0 hx1; grind
  unfold shareStep; grind

theorem shareRatio_step {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    shareRatio (shareStep e b x)
      = shareRatio x * (e / b) := by
  have hden : x * e + (1 - x) * b ≠ 0 := by
    have := share_denom_pos he hb hx0 (by grind); grind
  have h1 : 1 - shareStep e b x
      = (1 - x) * b / (x * e + (1 - x) * b) :=
    one_sub_shareStep he hb hx0 (by grind)
  unfold shareRatio
  rw [h1]
  unfold shareStep
  have hx1' : (1:Rat) - x ≠ 0 := by grind
  grind

theorem shareStep_sub {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    shareStep e b x - x
      = x * (1 - x) * (e - b) / (x * e + (1 - x) * b) := by
  have hden : x * e + (1 - x) * b ≠ 0 := by
    have := share_denom_pos he hb hx0 hx1; grind
  unfold shareStep; grind

theorem shareStep_gt {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1)
    (h : b < e) : x < shareStep e b x := by
  have hden := share_denom_pos he hb (show (0:Rat) ≤ x by grind)
    (show x ≤ 1 by grind)
  have hsub := shareStep_sub he hb (show (0:Rat) ≤ x by grind)
    (show x ≤ 1 by grind)
  have hpos : (0:Rat) < shareStep e b x - x := by
    rw [hsub]
    exact div_pos_of_pos
      (Rat.mul_pos (Rat.mul_pos hx0 (by grind : (0:Rat) < 1 - x))
        (by grind : (0:Rat) < e - b))
      hden
  grind

theorem shareStep_lt {e b x : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1)
    (h : e < b) : shareStep e b x < x := by
  have hden := share_denom_pos he hb (show (0:Rat) ≤ x by grind)
    (show x ≤ 1 by grind)
  have hsub := shareStep_sub he hb (show (0:Rat) ≤ x by grind)
    (show x ≤ 1 by grind)
  have hneg : shareStep e b x - x < 0 := by
    rw [hsub, div_lt_iff_of_pos hden]
    have hpos : (0:Rat) < x * (1 - x) * (b - e) :=
      Rat.mul_pos (Rat.mul_pos hx0 (by grind : (0:Rat) < 1 - x))
        (by grind : (0:Rat) < b - e)
    grind
  grind

theorem shareStep_neutral {b x : Rat} (hb : b ≠ 0) :
    shareStep b b x = x := by
  have hden : x * b + (1 - x) * b = b := by grind
  unfold shareStep
  rw [hden]; grind

theorem shareAt_mem {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 ≤ 1) (n : Nat) :
    0 ≤ shareAt e b x0 n ∧ shareAt e b x0 n ≤ 1 := by
  induction n with
  | zero => exact ⟨hx0, hx1⟩
  | succ k ih =>
    show 0 ≤ shareStep e b (shareAt e b x0 k) ∧
      shareStep e b (shareAt e b x0 k) ≤ 1
    exact shareStep_mem he hb ih.1 ih.2

theorem shareAt_pos {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 < x0) (hx1 : x0 ≤ 1) (n : Nat) :
    0 < shareAt e b x0 n := by
  induction n with
  | zero => exact hx0
  | succ k ih =>
    show 0 < shareStep e b (shareAt e b x0 k)
    exact shareStep_pos he hb ih
      (shareAt_mem he hb (by grind) hx1 k).2

theorem shareAt_lt_one {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 < 1) (n : Nat) :
    shareAt e b x0 n < 1 := by
  induction n with
  | zero => exact hx1
  | succ k ih =>
    show shareStep e b (shareAt e b x0 k) < 1
    exact shareStep_lt_one he hb
      (shareAt_mem he hb hx0 (by grind) k).1 ih

theorem shareRatio_at {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 < 1) (n : Nat) :
    shareRatio (shareAt e b x0 n)
      = shareRatio x0 * (e / b) ^ n := by
  induction n with
  | zero =>
    show shareRatio x0 = shareRatio x0 * (e / b) ^ 0
    grind
  | succ k ih =>
    show shareRatio (shareStep e b (shareAt e b x0 k)) = _
    rw [shareRatio_step he hb
      (shareAt_mem he hb hx0 (by grind) k).1
      (shareAt_lt_one he hb hx0 hx1 k), ih, pow_succ_rat]
    grind

theorem shareAt_closed {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 ≤ 1) (n : Nat) :
    shareAt e b x0 n
      = x0 * e ^ n / (x0 * e ^ n + (1 - x0) * b ^ n) := by
  induction n with
  | zero =>
    show x0 = x0 * e ^ 0 / (x0 * e ^ 0 + (1 - x0) * b ^ 0)
    have hden : x0 * 1 + (1 - x0) * 1 ≠ 0 := by grind
    grind
  | succ k ih =>
    show shareStep e b (shareAt e b x0 k) = _
    have hden2 : x0 * e ^ k + (1 - x0) * b ^ k ≠ 0 := by
      by_cases hx : x0 = 1
      · rw [hx]
        have hpos := pow_pos_of_pos he k
        grind
      · have h1 : (0:Rat) ≤ x0 * e ^ k :=
          Rat.mul_nonneg hx0 (pow_nonneg (by grind) k)
        have h2 : (0:Rat) < (1 - x0) * b ^ k :=
          Rat.mul_pos (by grind) (pow_pos_of_pos hb k)
        grind
    have hden3 : x0 * e ^ (k + 1)
        + (1 - x0) * b ^ (k + 1) ≠ 0 := by
      by_cases hx : x0 = 1
      · rw [hx]
        have hpos := pow_pos_of_pos he (k + 1)
        grind
      · have h1 : (0:Rat) ≤ x0 * e ^ (k + 1) :=
          Rat.mul_nonneg hx0 (pow_nonneg (by grind) (k + 1))
        have h2 : (0:Rat) < (1 - x0) * b ^ (k + 1) :=
          Rat.mul_pos (by grind) (pow_pos_of_pos hb (k + 1))
        grind
    have hmem := shareAt_mem he hb hx0 hx1 k
    have hden4 : shareAt e b x0 k * e
        + (1 - shareAt e b x0 k) * b ≠ 0 := by
      have := share_denom_pos he hb hmem.1 hmem.2; grind
    rw [ih] at hden4
    rw [ih]
    unfold shareStep
    rw [pow_succ_rat e k, pow_succ_rat b k]
    grind

theorem shareAt_neutral {b x0 : Rat} (hb : 0 < b)
    (n : Nat) : shareAt b b x0 n = x0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show shareStep b b (shareAt b b x0 k) = x0
    rw [ih]
    exact shareStep_neutral (by grind)

theorem share_le_ratio {x : Rat} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : x ≤ shareRatio x := by
  unfold shareRatio
  rw [le_div_iff_of_pos (by grind : (0:Rat) < 1 - x)]
  have h2 : (0:Rat) ≤ x * x := Rat.mul_nonneg hx0 hx0
  grind

theorem losing_share_decay {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 < 1) (n : Nat) :
    shareAt e b x0 n ≤ shareRatio x0 * (e / b) ^ n := by
  have hmem := shareAt_mem he hb hx0 (by grind) n
  have hlt := shareAt_lt_one he hb hx0 hx1 n
  have h1 := share_le_ratio hmem.1 hlt
  rw [shareRatio_at he hb hx0 hx1 n] at h1
  exact h1

theorem rival_share_decay {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 < x0) (hx1 : x0 ≤ 1) (n : Nat) :
    1 - shareAt e b x0 n
      ≤ (1 - x0) / x0 * (b / e) ^ n := by
  have hclosed := shareAt_closed he hb (by grind) hx1 n
  have hden : (0:Rat)
      < x0 * e ^ n + (1 - x0) * b ^ n := by
    have h1 : (0:Rat) < x0 * e ^ n :=
      Rat.mul_pos hx0 (pow_pos_of_pos he n)
    have h2 : (0:Rat) ≤ (1 - x0) * b ^ n :=
      Rat.mul_nonneg (by grind) (pow_nonneg (by grind) n)
    grind
  have h1 : 1 - shareAt e b x0 n
      = (1 - x0) * b ^ n
        / (x0 * e ^ n + (1 - x0) * b ^ n) := by
    rw [hclosed]; grind
  rw [h1, pow_div_rat]
  rw [div_le_iff_of_pos hden]
  have h2 : (1 - x0) / x0 * (b ^ n / e ^ n)
        * (x0 * e ^ n + (1 - x0) * b ^ n)
      = (1 - x0) * b ^ n
        + (1 - x0) / x0 * (b ^ n / e ^ n)
          * ((1 - x0) * b ^ n) := by
    have hne1 : x0 ≠ 0 := by grind
    have hne2 : e ^ n ≠ 0 := by
      have := pow_pos_of_pos he n; grind
    grind
  rw [h2]
  have h3 : (0:Rat) ≤ (1 - x0) / x0 * (b ^ n / e ^ n)
      * ((1 - x0) * b ^ n) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg
        (div_nonneg_of_nonneg (by grind) (by grind))
        (div_nonneg_of_nonneg (pow_nonneg (by grind) n)
          (pow_nonneg (by grind) n)))
      (Rat.mul_nonneg (by grind) (pow_nonneg (by grind) n))
  grind

/-! ## Accumulation -/

theorem share_telescope {e b x0 : Rat} (n : Nat) :
    sumTo (fun k => shareAt e b x0 (k + 1)
      - shareAt e b x0 k) n
      = shareAt e b x0 n - x0 := by
  induction n with
  | zero => show (0:Rat) = x0 - x0; grind
  | succ k ih =>
    have hsum : sumTo (fun k => shareAt e b x0 (k + 1)
          - shareAt e b x0 k) (k + 1)
        = sumTo (fun k => shareAt e b x0 (k + 1)
            - shareAt e b x0 k) k
          + (shareAt e b x0 (k + 1) - shareAt e b x0 k) := rfl
    rw [hsum, ih]; grind

theorem geom_sum {q : Rat} (hq : q ≠ 1) (n : Nat) :
    sumTo (fun k => q ^ k) n = (q ^ n - 1) / (q - 1) := by
  induction n with
  | zero => show (0:Rat) = (q ^ 0 - 1) / (q - 1); grind
  | succ k ih =>
    have hsum : sumTo (fun k => q ^ k) (k + 1)
        = sumTo (fun k => q ^ k) k + q ^ k := rfl
    rw [hsum, ih, pow_succ_rat]
    have hne : q - 1 ≠ 0 := by grind
    grind

theorem ratio_accumulation {e b x0 : Rat} (he : 0 < e)
    (hb : 0 < b) (hx0 : 0 ≤ x0) (hx1 : x0 < 1)
    (hq : e / b ≠ 1) (n : Nat) :
    sumTo (fun k => shareRatio (shareAt e b x0 k)) n
      = shareRatio x0 * ((e / b) ^ n - 1) / (e / b - 1) := by
  induction n with
  | zero =>
    show (0:Rat) = shareRatio x0 * ((e / b) ^ 0 - 1)
      / (e / b - 1)
    grind
  | succ k ih =>
    have hsum : sumTo (fun k => shareRatio (shareAt e b x0 k))
          (k + 1)
        = sumTo (fun k => shareRatio (shareAt e b x0 k)) k
          + shareRatio (shareAt e b x0 k) := rfl
    rw [hsum, ih, shareRatio_at he hb hx0 hx1 k,
      pow_succ_rat]
    have hne : e / b - 1 ≠ 0 := by grind
    grind

theorem mix_deviation_accumulation
    {H sigma lam a c u0 v0 : Rat}
    (htot : H + sigma ≠ 0)
    (hP : H * u0 + sigma * v0 ≠ 0) (hlam : lam ≠ 0)
    (n : Nat) :
    sumTo (fun k => avgFitnessState H sigma a c
        (uAt H sigma lam u0 v0 k) (vAt H sigma lam u0 v0 k)
      - effFit a c H sigma) n
      = H * sigma * (a - c)
          / ((H + sigma) * (H * u0 + sigma * v0))
        * (u0 - v0)
        * (((1 - lam) ^ n - 1) / ((1 - lam) - 1)) := by
  induction n with
  | zero =>
    show (0:Rat) = H * sigma * (a - c)
          / ((H + sigma) * (H * u0 + sigma * v0))
        * (u0 - v0)
        * (((1 - lam) ^ 0 - 1) / ((1 - lam) - 1))
    grind
  | succ k ih =>
    have hsum : sumTo (fun k => avgFitnessState H sigma a c
            (uAt H sigma lam u0 v0 k)
            (vAt H sigma lam u0 v0 k)
          - effFit a c H sigma) (k + 1)
        = sumTo (fun k => avgFitnessState H sigma a c
              (uAt H sigma lam u0 v0 k)
              (vAt H sigma lam u0 v0 k)
            - effFit a c H sigma) k
          + (avgFitnessState H sigma a c
              (uAt H sigma lam u0 v0 k)
              (vAt H sigma lam u0 v0 k)
            - effFit a c H sigma) := rfl
    rw [hsum, ih, mix_avg_closed htot hP k, pow_succ_rat]
    have hne : (1 - lam) - 1 ≠ 0 := by grind
    grind

theorem ramp_sum (s0 d : Rat) (n : Nat) :
    sumTo (ramp s0 d) n
      = n * s0 + d * (n * ((n : Rat) - 1) / 2) := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ k ih =>
    have hsum : sumTo (ramp s0 d) (k + 1)
        = sumTo (ramp s0 d) k + ramp s0 d k := rfl
    rw [hsum, ih]
    unfold ramp
    rw [nat_cast_succ]
    grind

/-! ## Main declarations -/

theorem width_ramp_evolution :
    ∀ {a b c H s0 d : Rat}
    (_hc : 0 ≤ c) (_hcb : c < b) (_hab : b < a)
    (_hb : 0 < b) (_hH : 0 < H) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d),
    (∃ n : Nat, critSigma a b c H < ramp s0 d n ∧
      ∀ m : Nat, n ≤ m →
        critSigma a b c H < ramp s0 d m ∧
        effFit a c H (ramp s0 d m) < b ∧
        fitRatio a b c H (ramp s0 d m) < 1 ∧
        balanceShare a b c H (ramp s0 d m) < 1 / 2 ∧
        selMargin a b c H (ramp s0 d m) < 0) ∧
    (∀ n : Nat,
      effFit a c H (ramp s0 d (n + 1))
        < effFit a c H (ramp s0 d n)) ∧
    (∀ n : Nat,
      balanceShare a b c H (ramp s0 d (n + 1))
        < balanceShare a b c H (ramp s0 d n)) ∧
    (∀ n : Nat, widthMargin a b c H (ramp s0 d (n + 1))
      = widthMargin a b c H (ramp s0 d n) - d) := by
  intro a b c H s0 d hc hcb hab hb hH hs0 hd
  have ha : (0:Rat) < a := by grind
  obtain ⟨n, hn⟩ := ramp_crosses (s0 := s0) (d := d)
    (bound := critSigma a b c H) hd
  refine ⟨⟨n, hn, fun m hm => ?_⟩, fun k => ?_, fun k => ?_,
    fun k => ?_⟩
  · have hmono : ramp s0 d n ≤ ramp s0 d m := ramp_mono hd hm
    have hcrit : critSigma a b c H < ramp s0 d m := by grind
    have hm0 : (0:Rat) ≤ ramp s0 d m := by
      unfold ramp
      have h1 := Rat.mul_nonneg (nat_cast_nonneg m)
        (by grind : (0:Rat) ≤ d)
      grind
    exact ⟨hcrit,
      (eff_lt_rival_iff hcb hH hm0).mpr hcrit,
      (ratio_lt_one_iff hb hcb hH hm0).mpr hcrit,
      (balance_lt_half_iff ha hb hc hcb hH hm0).mpr hcrit,
      (selMargin_neg_iff hcb hH hm0).mpr hcrit⟩
  · have hk0 : (0:Rat) ≤ ramp s0 d k := by
      unfold ramp
      have h1 := Rat.mul_nonneg (nat_cast_nonneg k)
        (by grind : (0:Rat) ≤ d)
      grind
    exact effFit_antitone (by grind) hH hk0 (by
      rw [ramp_succ]; grind)
  · have hk0 : (0:Rat) ≤ ramp s0 d k := by
      unfold ramp
      have h1 := Rat.mul_nonneg (nat_cast_nonneg k)
        (by grind : (0:Rat) ≤ d)
      grind
    exact balance_antitone ha hb hc (by grind) hH hk0 (by
      rw [ramp_succ]; grind)
  · unfold widthMargin; rw [ramp_succ]; grind

theorem mixing_and_replicator_evolution :
    ∀ {a b c H sigma lam u0 v0 x0 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1)
    (_hu0 : 0 ≤ u0) (_hv0 : 0 ≤ v0)
    (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat,
      H * uAt H sigma lam u0 v0 n
          + sigma * vAt H sigma lam u0 v0 n
        = H * u0 + sigma * v0 ∧
      uAt H sigma lam u0 v0 n - vAt H sigma lam u0 v0 n
        = (1 - lam) ^ n * (u0 - v0) ∧
      uAt H sigma lam u0 v0 n
        = (H * u0 + sigma * v0) / (H + sigma)
          + sigma / (H + sigma)
            * ((1 - lam) ^ n * (u0 - v0)) ∧
      vAt H sigma lam u0 v0 n
        = (H * u0 + sigma * v0) / (H + sigma)
          - H / (H + sigma)
            * ((1 - lam) ^ n * (u0 - v0)) ∧
      0 ≤ uAt H sigma lam u0 v0 n ∧
      0 ≤ vAt H sigma lam u0 v0 n ∧
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n)
          (vAt H sigma lam u0 v0 n)
        = effFit a c H sigma
          + H * sigma * (a - c)
            / ((H + sigma) * (H * u0 + sigma * v0))
            * ((1 - lam) ^ n * (u0 - v0))) ∧
    (∀ n : Nat,
      0 ≤ shareAt (effFit a c H sigma) b x0 n ∧
      shareAt (effFit a c H sigma) b x0 n ≤ 1 ∧
      0 < shareAt (effFit a c H sigma) b x0 n ∧
      shareAt (effFit a c H sigma) b x0 n < 1) ∧
    (∀ n : Nat,
      shareRatio (shareAt (effFit a c H sigma) b x0 n)
        = shareRatio x0 * (effFit a c H sigma / b) ^ n) ∧
    (∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n
        = x0 * (effFit a c H sigma) ^ n
          / (x0 * (effFit a c H sigma) ^ n
            + (1 - x0) * b ^ n)) ∧
    (sigma < critSigma a b c H → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n
        < shareAt (effFit a c H sigma) b x0 (n + 1)) ∧
    (critSigma a b c H < sigma → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 (n + 1)
        < shareAt (effFit a c H sigma) b x0 n) ∧
    (sigma = critSigma a b c H → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n = x0) := by
  intro a b c H sigma lam u0 v0 x0 ha hb hc hcb hH hs
    hlam0 hlam1 hu0 hv0 hP hx0 hx1
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  have htot : H + sigma ≠ 0 := by grind
  refine ⟨fun n => ⟨mix_total_conserved htot n,
      mix_diff_closed htot n, mix_u_closed htot n,
      mix_v_closed htot n,
      (mix_nonneg hH hs hlam0 hlam1 hu0 hv0 n).1,
      (mix_nonneg hH hs hlam0 hlam1 hu0 hv0 n).2,
      mix_avg_closed htot (by grind) n⟩,
    fun n => ⟨(shareAt_mem he hb (by grind) (by grind) n).1,
      (shareAt_mem he hb (by grind) (by grind) n).2,
      shareAt_pos he hb hx0 (by grind) n,
      shareAt_lt_one he hb (by grind) hx1 n⟩,
    fun n => shareRatio_at he hb (by grind) hx1 n,
    fun n => shareAt_closed he hb (by grind) (by grind) n,
    fun hlt n => ?_, fun hgt n => ?_, fun heq n => ?_⟩
  · show shareAt (effFit a c H sigma) b x0 n
      < shareStep (effFit a c H sigma) b
        (shareAt (effFit a c H sigma) b x0 n)
    exact shareStep_gt he hb
      (shareAt_pos he hb hx0 (by grind) n)
      (shareAt_lt_one he hb (by grind) hx1 n)
      ((rival_lt_eff_iff hcb hH hs).mpr hlt)
  · show shareStep (effFit a c H sigma) b
        (shareAt (effFit a c H sigma) b x0 n)
      < shareAt (effFit a c H sigma) b x0 n
    exact shareStep_lt he hb
      (shareAt_pos he hb hx0 (by grind) n)
      (shareAt_lt_one he hb (by grind) hx1 n)
      ((eff_lt_rival_iff hcb hH hs).mpr hgt)
  · have hcrit : effFit a c H sigma = b :=
      (eff_eq_rival_iff hcb hH hs).mpr heq
    rw [hcrit]
    exact shareAt_neutral hb n

theorem accumulation_exact :
    ∀ {a b c H sigma lam u0 v0 x0 sr d : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hP : 0 < H * u0 + sigma * v0) (_hlam : lam ≠ 0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat,
      sumTo (fun k => shareAt (effFit a c H sigma) b x0 (k + 1)
        - shareAt (effFit a c H sigma) b x0 k) n
        = shareAt (effFit a c H sigma) b x0 n - x0) ∧
    (effFit a c H sigma / b ≠ 1 → ∀ n : Nat,
      sumTo (fun k =>
        shareRatio (shareAt (effFit a c H sigma) b x0 k)) n
        = shareRatio x0
          * ((effFit a c H sigma / b) ^ n - 1)
          / (effFit a c H sigma / b - 1)) ∧
    (∀ n : Nat,
      sumTo (fun k => avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 k) (vAt H sigma lam u0 v0 k)
        - effFit a c H sigma) n
        = H * sigma * (a - c)
            / ((H + sigma) * (H * u0 + sigma * v0))
          * (u0 - v0)
          * (((1 - lam) ^ n - 1) / ((1 - lam) - 1))) ∧
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n
      ≤ shareRatio x0 * (effFit a c H sigma / b) ^ n) ∧
    (∀ n : Nat, 1 - shareAt (effFit a c H sigma) b x0 n
      ≤ (1 - x0) / x0 * (b / effFit a c H sigma) ^ n) ∧
    (∀ n : Nat, sumTo (ramp sr d) n
      = n * sr + d * (n * ((n : Rat) - 1) / 2)) := by
  intro a b c H sigma lam u0 v0 x0 sr d ha hb hc hH hs hP
    hlam hx0 hx1
  have he : (0:Rat) < effFit a c H sigma :=
    effFit_pos ha hc hH hs
  exact ⟨fun n => share_telescope n,
    fun hq n => ratio_accumulation he hb (by grind) hx1 hq n,
    fun n => mix_deviation_accumulation (by grind) (by grind)
      hlam n,
    fun n => losing_share_decay he hb (by grind) hx1 n,
    fun n => rival_share_decay he hb hx0 (by grind) n,
    fun n => ramp_sum sr d n⟩
