/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcOrder
public import LeanPool.MandelbrotLocalConnectivity.MilSA

/-!
# The rays at a parabolic point turn as the multiplier says

`Itf.mil_rotation`: the field `rotation` of `Orbit.Mil00bL` ([Mil00b, Lemma 2.7, Definition 2.12,
Remark 6.4]).

Proof. In the coordinate `log (w - z)` a ray that lands at `z` is an arc from `Re = -∞` to `Re =
+∞`; the arc `L` of the angle `θ ∈ ℝ` is the one with `Im L → 2πθ` at `+∞` (`Lift`). Arcs of
different angles have no common point, so their order at `-∞` is that of the angles
(`Below.le_end`). Near `z` a ray is in one of the `q` repelling sectors (`RootP.entry`), so `q Im
L + arg a` is near `2πk` for an integer `k = K(θ)`, the *index* of `θ`. `K` is monotone, `K(θ + 1)
= K(θ) + q` and `K(2^p θ) = K(θ) + a` modulo `q`. As the rays at `z` are one orbit under `2^p`
(`cases_of`), `K` is a bijection from the angles of the rays at `z` onto `ℤ` (`rot_of_index`).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot
  MLC.ArcOrder
open MLC.Crossing (rayG)
open MLC.Pseudo (Lands)

variable {Φ : ℂ → ℂ} {c v : ℂ} {θ θ' : ℝ} {L L' : ℝ → ℂ}

/-- the point `exp s` of the ray `θ` -/
noncomputable def pr (Φ : ℂ → ℂ) (θ s : ℝ) : ℂ := rayG Φ θ (Real.exp s)

lemma W_norm (θ s : ℝ) : ‖exp (Real.exp s + 2 * π * I * θ)‖ = Real.exp (Real.exp s) :=
  Crossing.norm_exp_ray _ _

lemma W_one (θ s : ℝ) : 1 < ‖exp (Real.exp s + 2 * π * I * θ)‖ := by
  rw [W_norm]; exact Real.one_lt_exp_iff.2 (Real.exp_pos _)

lemma pr_add (θ : ℝ) (n : ℤ) : pr Φ (θ + n) = pr Φ θ := funext fun s => by rw [pr, pr, Fib.rayG_add]

/-- the lift of the ray `θ` to the coordinate `log (w - v)`, normalized at infinity -/
structure Lift (Φ : ℂ → ℂ) (v : ℂ) (θ : ℝ) (L : ℝ → ℂ) : Prop where
  log : IsLog v (pr Φ θ) L
  top : Tendsto (fun s => L s - (Real.exp s + 2 * π * I * θ)) atTop (𝓝 0)

lemma exists_lift (hΦ : Boettcher c Φ) (h0 : ∀ s, pr Φ θ s ≠ v)
    (hl : Tendsto (rayG Φ θ) (𝓝[>] 0) (𝓝 v)) : ∃ L, Lift Φ v θ L :=
  by
  have hc : Continuous (pr Φ θ) :=
    continuousOn_univ.1
      (hΦ.diff.continuousOn.comp (f := fun s : ℝ => exp (Real.exp s + 2 * π * I * θ))
        (by fun_prop) fun s _ => W_one θ s)
  have hland : Tendsto (pr Φ θ) atBot (𝓝 v) :=
    hl.comp
      (tendsto_nhdsWithin_iff.2
        ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun s => Real.exp_pos s⟩)
  obtain ⟨M, hM⟩ := exists_isLog hc h0 hland
  have hinf :
    Tendsto (fun s : ℝ => exp (Real.exp s + 2 * π * I * θ)) atTop (Bornology.cobounded ℂ) :=
    by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [W_norm]; exact Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
  have h2 : Tendsto (fun s => exp (M s - (Real.exp s + 2 * π * I * θ))) atTop (𝓝 1) :=
    by
    have h3 := (hΦ.norm.comp hinf).sub ((tendsto_inv₀_cobounded.comp hinf).const_mul v)
    rw [mul_zero, sub_zero] at h3
    refine h3.congr fun s => ?_
    rw [exp_sub, hM.eq, sub_div]; rfl
  obtain ⟨l, hl, h4⟩ := log_tendsto (by have := hM.arc.cont; fun_prop) one_ne_zero h2
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hl
  refine ⟨_, hM.add (-n), ?_⟩
  have h5 := h4.sub_const (n * (2 * π * I))
  rw [sub_self] at h5
  refine h5.congr fun s => ?_
  push_cast; ring

lemma Lift.add (h : Lift Φ v θ L) (n : ℤ) :
    Lift Φ v (θ + n) fun s => L s + (2 * π * n : ℝ) * I :=
  by
  refine ⟨by rw [pr_add]; exact h.log.add n, h.top.congr fun s => ?_⟩
  push_cast; ring

lemma Lift.unique (h : Lift Φ v θ L) (h' : Lift Φ v θ L') : L' = L :=
  by
  obtain ⟨m, hm⟩ := h.log.unique h'.log
  have h3 := h'.top.sub h.top
  rw [sub_zero, hm] at h3
  have h4 : Tendsto (fun _ : ℝ => ((2 * π * m : ℝ) * I : ℂ)) atTop (𝓝 0) :=
    h3.congr fun s => by ring
  have h5 := tendsto_nhds_unique tendsto_const_nhds h4
  rw [hm]; funext s; rw [h5, add_zero]

lemma Lift.dis (hΦ : Boettcher c Φ) (h : Lift Φ v θ L) (h' : Lift Φ v θ' L')
    (hne : θ ≠ θ') : Dis L L' := fun s t e =>
  by
  have h2 := congrArg exp e
  rw [h.log.eq, h'.log.eq, sub_left_inj] at h2
  have h3 := hΦ.inj (W_one θ s) (W_one θ' t) h2
  have h4 := congrArg norm h3
  rw [W_norm, W_norm] at h4
  obtain rfl : s = t := Real.exp_injective (Real.exp_injective h4)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  have h5 : (2 * π * I : ℂ) * (θ - θ' - n) = 0 := by linear_combination hn
  have h6 := (mul_eq_zero.1 h5).resolve_left two_pi_I_ne_zero
  have h7 : θ = θ' + n :=
    by
    have : ((θ - θ' - n : ℝ) : ℂ) = 0 := by push_cast; exact h6
    have := ofReal_eq_zero.1 this; linarith
  subst h7
  rw [(h'.add n).unique h] at e
  have h9 : n = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im e
  exact hne (by rw [h9]; simp)

lemma Lift.re (h : Lift Φ v θ L) : Tendsto (fun s => (L s).re) atTop atTop := by
  have h2 := (continuous_re.tendsto _).comp h.top
  refine (h2.add_atTop Real.tendsto_exp_atTop).congr fun s => ?_
  have h3 : (Real.exp s + 2 * π * I * θ : ℂ).re = Real.exp s := by rw [add_re, ofReal_re]; simp
  rw [Function.comp_apply, sub_re, h3, sub_add_cancel]

lemma Lift.im (h : Lift Φ v θ L) : Tendsto (fun s => (L s).im) atTop (𝓝 (2 * π * θ)) := by
  have h2 := ((continuous_im.tendsto _).comp h.top).add_const (2 * π * θ)
  rw [zero_im, zero_add] at h2
  refine h2.congr fun s => ?_
  simp

/-- **The order of the lifts is that of the angles.** -/
theorem Lift.below (hΦ : Boettcher c Φ) (h : Lift Φ v θ L) (h' : Lift Φ v θ' L')
    (hlt : θ < θ') : Below L L' :=
  by
  have hd := h.dis hΦ h' hlt.ne
  rcases below_or h.log.arc h'.log.arc hd with h1 | h1
  · exact h1
  · have :=
      h1.le_end h'.log.arc h.log.arc hd.symm
        (fun s => by
          filter_upwards [h.re.eventually_gt_atTop (L s).re,
            h.re.eventually_gt_atTop (L' s).re, h'.re.eventually_gt_atTop (L s).re,
            h'.re.eventually_gt_atTop (L' s).re] with t a1 a2 a3 a4 using ⟨a4, a3, a2, a1⟩)
        h'.im h.im
    linarith [le_of_mul_le_mul_left this Real.two_pi_pos]

/-! ## The index -/

/-- the arc is in the repelling sector of index `k` near `v` -/
def Idx (a : ℂ) (q : ℕ) (L : ℝ → ℂ) (k : ℤ) : Prop :=
  ∀ᶠ s in atBot, |q * (L s).im + arg a - 2 * π * k| < π / 2

variable {a : ℂ} {q : ℕ} {k k' : ℤ}

lemma Idx.add (h : Idx a q L k) (n : ℤ) :
    Idx a q (fun s => L s + (2 * π * n : ℝ) * I) (k + q * n) :=
  by
  filter_upwards [h] with s hs
  have : (L s + (2 * π * n : ℝ) * I).im = (L s).im + 2 * π * n := by simp
  rw [this]; push_cast
  convert hs using 2; ring

lemma int_le {x y : ℤ} (h : 2 * π * x < 2 * π * y + π) : x ≤ y := by
  have h1 : (x : ℝ) < y + 1 := by nlinarith [Real.pi_pos]
  have : x < y + 1 := by exact_mod_cast h1
  omega

lemma Idx.mono (h : Idx a q L k) (h' : Idx a q L' k') (hL : Arc L) (hL' : Arc L')
    (hd : Dis L L') (hb : Below L L') : k ≤ k' :=
  by
  obtain ⟨S, hS⟩ := eventually_atBot.1 (h.and h')
  obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := exists_good2 hL hL' S
  have h4 := hb.good hL hL' hd h1 h2 h3
  have h5 := abs_lt.1 (hS s hs).1; have h6 := abs_lt.1 (hS t ht).2
  have h7 : (q : ℝ) * (L s).im ≤ q * (L' t).im :=
    mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg q)
  exact int_le (by linarith [h5.1, h6.2])

lemma Idx.unique (h : Idx a q L k) (h' : Idx a q L k') : k = k' := by
  obtain ⟨s, h1, h2⟩ := (h.and h').exists
  have h5 := abs_lt.1 h1; have h6 := abs_lt.1 h2
  exact le_antisymm (int_le (by linarith [h5.1, h6.2])) (int_le (by linarith [h5.2, h6.1]))

/-- an arc in the repelling sectors has an index -/
lemma exists_idx (ha : a ≠ 0) (hL : Continuous L)
    (h : ∀ᶠ s in atBot, 0 < (a * exp (L s) ^ q).re) : ∃ k, Idx a q L k :=
  by
  obtain ⟨S, hS⟩ := eventually_atBot.1 h
  have hsl : ∀ s ∈ Iic S, a * exp (L s) ^ q ∈ slitPlane := fun s hs => Or.inl (hS s hs)
  obtain ⟨k, hk⟩ :=
    log_unique (S := Iic S) isPreconnected_Iic ⟨S, self_mem_Iic⟩ (L := fun s =>
      q * L s + log a) (M := fun s => log (a * exp (L s) ^ q)) (by fun_prop)
      (ContinuousOn.clog (by fun_prop) hsl) fun s hs => by
      rw [exp_add, exp_log ha, exp_log (slitPlane_ne_zero (hsl s hs)), ← exp_natCast_mul,
        mul_comm]
  refine ⟨k, eventually_atBot.2 ⟨S, fun s hs => ?_⟩⟩
  have h1 := congrArg Complex.im (hk s hs)
  have h2 : (q * L s + log a).im = q * (L s).im + arg a := by simp [log_im]
  have h3 :
    (log (a * exp (L s) ^ q) + (2 * π * k : ℝ) * I).im =
      arg (a * exp (L s) ^ q) + 2 * π * k :=
    by simp [log_im]
  simp only [h2, h3] at h1
  rw [h1, add_sub_cancel_right]
  exact abs_arg_lt_pi_div_two_iff.2 (Or.inl (hS s hs))

/-- **The map turns the index by the numerator of the multiplier.** -/
lemma idx_map {F : ℂ → ℂ} (hq : 0 < q) {b : ℕ}
    (hF : HasDerivAt F (Chart.e ((b : ℝ) / q)) v) (hv : F v = v)
    (h : Idx a q L k) (h' : Idx a q L' k') (hL : Arc L) {d : ℝ}
    (he : ∀ s, exp (L' (s + d)) = F (v + exp (L s)) - v) :
    ∃ m : ℤ, k' = k + b + q * m :=
  by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set lam := Chart.e ((b : ℝ) / q) with hlam
  have hlam' : lam = exp (((2 * π * (b / q) : ℝ) : ℂ) * I) := by
    rw [hlam, Chart.e]; congr 1; push_cast;
    ring
      -- the quotient tends to the multiplier
  have h0 : Tendsto (fun s => exp (L s)) atBot (𝓝[≠] 0) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => exp_ne_zero _⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp]; exact Real.tendsto_exp_atBot.comp hL.bot
  have h1 :
    Tendsto (fun s => exp (L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I)) atBot
      (𝓝 1) :=
    by
    have h2 := ((hasDerivAt_iff_tendsto_slope_zero.1 hF).comp h0).div_const lam
    rw [div_self (by rw [hlam']; exact exp_ne_zero _)] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp_apply, smul_eq_mul]
    rw [exp_sub, exp_sub, he, hv, hlam']; field_simp
  have h2 :
    Tendsto (fun s => |arg (exp (L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I))|)
      atBot (𝓝 0) :=
    by
    have := ((continuousAt_arg one_mem_slitPlane).tendsto.comp h1).abs
    rw [arg_one, abs_zero] at this; exact this
  obtain ⟨s, h3, h4, h5⟩ :=
    ((h2.eventually_lt_const (show 0 < π / (2 * q) by positivity)).and
        (h.and ((tendsto_atBot_add_const_right _ d tendsto_id).eventually h'))).exists
  set x := L' (s + d) - L s - ((2 * π * (b / q) : ℝ) : ℂ) * I with hx
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x.im = arg (exp x) + 2 * π * n :=
    by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero x)).symm
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    rw [this, add_im, log_im]; congr 1; simp; ring
  have h6 : x.im = (L' (s + d)).im - (L s).im - 2 * π * (b / q) := by
    rw [hx, sub_im, sub_im, im_ofReal_mul, I_im, mul_one]
  have h7 : q * x.im = q * (L' (s + d)).im - q * (L s).im - 2 * π * b := by
    rw [h6]
    field_simp
  have h8 : |q * arg (exp x)| < π / 2 :=
    by
    rw [abs_mul, abs_of_pos hq0]
    calc
      q * |arg (exp x)| < q * (π / (2 * q)) := mul_lt_mul_of_pos_left h3 hq0
      _ = π / 2 := by field_simp
  rw [hn, mul_add] at h7
  have a1 := abs_lt.1 h4; have a2 := abs_lt.1 h5; have a3 := abs_lt.1 h8
  simp only [id] at a2
  have e1 :
    (2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ)) =
      2 * π * k' - 2 * π * k - 2 * π * b - q * (2 * π * n) :=
    by push_cast; ring
  have b1 : 2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ) < 2 * π * 1 := by
    rw [e1]
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, Real.pi_pos]
  have b2 : 2 * π * (-1) < 2 * π * ((k' - (k + b + q * n) : ℤ) : ℝ) := by
    rw [e1]
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, Real.pi_pos]
  have b3 := lt_of_mul_lt_mul_left b1 Real.two_pi_pos.le
  have b4 := lt_of_mul_lt_mul_left b2 Real.two_pi_pos.le
  have b5 : k' - (k + b + q * n) < 1 := by exact_mod_cast b3
  have b6 : -1 < k' - (k + b + q * n) := by exact_mod_cast b4
  exact ⟨n, by omega⟩

/-! ## The angles, numbered by the index -/

/-- **A set of angles with an index.** `Θ` is one orbit of `θ ↦ 2^p θ` modulo `1`, the index `K`
is monotone, `K(θ + 1) = K(θ) + q`, `K(2^p θ) ≡ K(θ) + a` modulo `q`, and `a` is prime to `q`.
Then `Θ ∩ [0, 1)` has `q` elements, and `2^p` moves them by `a` places. -/
theorem rot_of_index {Θ : Set ℝ} {K : ℝ → ℤ} {p q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    (hne : Θ.Nonempty) (hadd : ∀ θ ∈ Θ, ∀ m : ℤ, θ + m ∈ Θ) (hdbl : ∀ θ ∈ Θ, 2 ^ p * θ ∈ Θ)
    (hK : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ < θ' → K θ ≤ K θ') (hK1 : ∀ θ ∈ Θ, ∀ m : ℤ, K (θ + m) =
        K θ + q * m) (hK2 : ∀ θ ∈ Θ, ∃ m : ℤ, K (2 ^ p * θ) = K θ + a + q * m)
    (horb : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∃ (i : ℕ) (m : ℤ), θ' = 2 ^ (p * i) * θ + m)
        (hper : ∀ θ ∈ Θ, ∃ m : ℤ, 2 ^ (p * q) * θ = θ + m) :
    ∃ s : ℕ → ℝ, (∀ j < q, 0 ≤ s j ∧ s j < 1) ∧ (∀ i j, i < j → j < q → s i < s j) ∧ (∀ θ,
        0 ≤ θ → θ < 1 → (θ ∈ Θ ↔ ∃ j < q, θ = s j)) ∧ ∀ j < q, ∃ m : ℤ, 2 ^ p * s j =
        s ((j + a) % q) + m := by
  have hdi : ∀ θ ∈ Θ, ∀ i : ℕ, 2 ^ (p * i) * θ ∈ Θ ∧ ∃ m : ℤ, K (2 ^ (p * i) * θ) =
      K θ + i * a + q * m := fun θ hθ i => by
    induction i with
    | zero => exact ⟨by simpa using hθ, 0, by simp⟩
    | succ i ih =>
      obtain ⟨h1, m, h2⟩ := ih
      obtain ⟨m', h3⟩ := hK2 _ h1
      have e : (2 : ℝ) ^ (p * (i + 1)) * θ = 2 ^ p * (2 ^ (p * i) * θ) :=
          by rw [Nat.mul_succ, pow_add]; ring
      rw [e]
      exact ⟨hdbl _ h1, m + m', by rw [h3, h2]; push_cast; ring⟩
  have hpk : ∀ θ ∈ Θ, ∀ k : ℕ, ∃ m : ℤ, 2 ^ (p * (q * k)) * θ = θ + m := fun θ hθ k => by
    obtain ⟨m, hm⟩ := hper θ hθ
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨m', hm'⟩ := ih
      refine ⟨m + 2 ^ (p * q) * m', ?_⟩
      rw [show p * (q * (k + 1)) = p * q + p * (q * k) by ring, pow_add, mul_assoc, hm']
      push_cast; linear_combination hm
  -- the index is injective
  have hinj : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, K θ = K θ' → θ = θ' := fun θ hθ θ' hθ' e => by
    obtain ⟨i, m, rfl⟩ := horb θ hθ θ' hθ'
    obtain ⟨h1, m', h2⟩ := hdi θ hθ i
    rw [hK1 _ h1, h2] at e
    have h3 : (q : ℤ) ∣ (i * a : ℕ) := ⟨-(m' + m), by push_cast; linarith⟩
    obtain ⟨k, rfl⟩ := hcop.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 h3)
    obtain ⟨m'', h4⟩ := hpk θ hθ k
    rw [h4] at h2 ⊢
    rw [hK1 θ hθ] at h2
    have h5 : (q : ℤ) * (m'' + m) = 0 := by rw [mul_add]; linarith
    have h6 : m'' + m = 0 := (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hq.ne')
    have h7 : (m'' : ℝ) + m = 0 := by exact_mod_cast h6
    linarith
  -- and surjective
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hsur : ∀ k : ℤ, ∃ θ ∈ Θ, K θ = k := fun k => by
    have hg : (Int.gcd a q : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact_mod_cast hcop
    have hb := Int.gcd_eq_gcd_ab a q
    rw [hg] at hb
    set u := (Int.gcdA a q * (k - K θ₀)) with hu
    have h1 : 0 ≤ u % q := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨h2, m, h3⟩ := hdi θ₀ hθ₀ i
    have h4 : (i : ℤ) = u - q * (u / q) := by rw [← hi]; have := Int.mul_ediv_add_emod u q; linarith
    refine ⟨_, hadd _ h2 (Int.gcdB a q * (k - K θ₀) + a * (u / q) - m), ?_⟩
    rw [hK1 _ h2, h3, h4, hu]
    linear_combination (-(k - K θ₀)) * hb
  choose σ hσ hσK using hsur
  have hlt : ∀ {k k' : ℤ}, k < k' → σ k < σ k' := fun {k k'} h => by
    rcases lt_trichotomy (σ k) (σ k') with h1 | h1 | h1
    · exact h1
    · exact absurd (by rw [← hσK k, h1, hσK]) h.ne
    · have := hK _ (hσ k') _ (hσ k) h1
      rw [hσK, hσK] at this; exact absurd h (not_lt.2 this)
  have hσq : ∀ k m : ℤ, σ (k + q * m) = σ k + m := fun k m => hinj _ (hσ _)
      _ (hadd _ (hσ k) m) (by rw [hσK, hK1 _ (hσ k), hσK])
  -- the first angle that is not negative
  obtain ⟨k₀, h1, h2⟩ : ∃ k₀, 0 ≤ σ k₀ ∧ σ (k₀ - 1) < 0 := by
    have h3 : ∃ i : ℕ, 0 ≤ σ (q * (-⌊σ 0⌋ - 1) + i) := ⟨q, by
      rw [show (q : ℤ) * (-⌊σ 0⌋ - 1) + q = 0 + q * (-⌊σ 0⌋) by ring, hσq]; push_cast;
          linarith [Int.floor_le (σ 0)]⟩
    classical
    refine ⟨_, Nat.find_spec h3, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find h3) with h | h
    · have h4 := Nat.find_spec h3
      rw [h] at h4
      rw [show (q : ℤ) * (-⌊σ 0⌋ - 1) + ((0 : ℕ) : ℤ) = 0 + q * (-⌊σ 0⌋ - 1)
          by push_cast; ring, hσq] at h4
      push_cast at h4; linarith [Int.lt_floor_add_one (σ 0)]
    · have h4 := Nat.find_min h3 (m := Nat.find h3 - 1) (by omega)
      rw [not_le] at h4
      convert h4 using 2; omega
  have hlast : ∀ j : ℕ, j < q → σ (k₀ + j) < 1 := fun j hj => by
    have h3 := hσq (k₀ - 1) 1
    have h4 : σ (k₀ + j) ≤ σ (k₀ - 1 + q * 1) := by
      rcases (show k₀ + (j : ℤ) < k₀ - 1 + q * 1 ∨ k₀ + (j : ℤ) = k₀ - 1 + q * 1 by omega)
          with h | h
      · exact (hlt h).le
      · rw [h]
    push_cast at h3; linarith
  refine ⟨fun j => σ (k₀ + j), fun j hj => ⟨?_, hlast j hj⟩, fun i j hij _ => hlt (by
      omega), fun θ h3 h4 => ⟨fun h => ?_, ?_⟩, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h
    · simpa using h1
    · exact h1.trans (hlt (show k₀ < k₀ + (j : ℤ) by omega)).le
  · have e : θ = σ (K θ) := hinj _ h _ (hσ _) (by rw [hσK])
    have h5 : k₀ ≤ K θ := by
      by_contra! h6
      rcases (show K θ < k₀ - 1 ∨ K θ = k₀ - 1 by omega) with h7 | h7
      · have := hlt h7; rw [← e] at this; linarith
      · rw [h7] at e; linarith
    have h6 : K θ < k₀ + q := by
      by_contra! h6
      have h7 := hσq k₀ 1
      rcases (show k₀ + (q : ℤ) * 1 < K θ ∨ k₀ + (q : ℤ) * 1 = K θ by omega) with h8 | h8
      · have := hlt h8; rw [← e, h7] at this; push_cast at this; linarith
      · rw [h8, ← e] at h7; push_cast at h7; linarith
    refine ⟨(K θ - k₀).toNat, by omega, ?_⟩
    change θ = σ _
    rw [show k₀ + (((K θ - k₀).toNat : ℕ) : ℤ) = K θ by omega]; exact e
  · rintro ⟨j, -, rfl⟩; exact hσ _
  · obtain ⟨m, hm⟩ := hK2 _ (hσ (k₀ + j))
    rw [hσK] at hm
    have h5 : ((j + a : ℕ) : ℤ) = q * ((j + a) / q : ℕ) + ((j + a) % q : ℕ) :=
        by exact_mod_cast (Nat.div_add_mod (j + a) q).symm
    refine ⟨((j + a) / q : ℕ) + m, ?_⟩
    rw [← hσq]
    refine hinj _ (hdbl _ (hσ _)) _ (hσ _) ?_
    rw [hm, hσK]
    push_cast at h5 ⊢; linear_combination h5

/-! ## The rays at the parabolic point -/

variable {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {z : ℂ} {p b : ℕ}

/-- **The field `rotation` of `Orbit.Mil00bL`** ([Mil00b, Lemma 2.7, Definition 2.12, Remark 6.4])
-/
theorem Itf.mil_rotation (I : Itf Φ Y R) (S : SatPar c p q z b) : ∃ s : ℕ → ℝ, (∀ j < q,
    0 ≤ s j ∧ s j < 1) ∧ (∀ i j, i < j → j < q → s i < s j) ∧
    (∀ θ, 0 ≤ θ → θ < 1 → (Lands R c θ z ↔ ∃ j < q, θ = s j)) ∧ ∀ j < q, ∃ m : ℤ, 2 ^ p * s j =
        s ((j + b) % q) + m := by
  have hq2 := S.two_le
  have hq : 0 < q := by omega
  have D := S.cyc
  have hp := D.pos
  have hl := satPar_prim S
  have hc := mem_M I.flower D hl hq
  have hn : 0 < p * q := Nat.mul_pos hp hq
  have hG := Gr_eq_zero hc
  have X := I.dyn hc
  have hΦ := ArmTen.ext_boettcher (ext_of_boe I.boe) hG
  set Ψ : ℂ → ℂ := fun w => Y w c with hΨ
  have hR : ∀ {θ s : ℝ}, R c θ (Real.exp s) = pr Ψ θ s := I.eq c hc _ _ (Real.exp_pos _)
  obtain ⟨a, ha, hO⟩ := I.flower.leauFatou.nondeg hp hq D.per hl (D.hasDerivAt (hl.ne_zero hq.ne')
      (D.mem 0))
  obtain ⟨-, F⟩ := RootP.fam hp hq D.fix (by rw [D.mult, hl.pow_eq_one]) (fun j hj hjq => by
      rw [D.mult]; exact hl.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  have hzK : Gr c z = 0 := by
    have h2 := Gr_iter c z p
    rw [D.fix] at h2
    have h3 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ one_lt_two hp.ne'
    nlinarith [Gr_nonneg c z]
  have hne : ∀ θ s, pr Ψ θ s ≠ z := fun θ s h => by
    have h1 := dyr_gr I.boe (def_conn I.boe hG θ) le_rfl (Real.exp_pos s)
    rw [dyr_conn I.boe hG (Real.exp_pos s)] at h1
    rw [show rayG (fun w => Y w c) θ (Real.exp s) = z from h, hzK] at h1
    exact (Real.exp_pos s).ne h1
  -- the lifts and the indices
  have key : ∀ θ, Lands R c θ z → ∃ L k, Lift Ψ z θ L ∧ Idx a q L k := fun θ hθ => by
    have h1 : Tendsto (rayG Ψ θ) (𝓝[>] 0) (𝓝 z) := hθ.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht using I.eq c hc θ t ht)
    obtain ⟨L, hL⟩ := exists_lift hΦ (hne θ) h1
    obtain ⟨T, hT, h2⟩ := RootP.entry I.boe F hn (I.period D hl hq hθ).1 (def_conn I.boe hG θ)
        ((lands_M I.boe I.eq hc).2 hθ) 0
    obtain ⟨k, hk⟩ := exists_idx (q := q) ha hL.log.arc.cont (by
      filter_upwards [Real.tendsto_exp_atBot.eventually (gt_mem_nhds hT)] with s hs
      obtain ⟨-, h3, -⟩ := h2 (Real.exp s) ⟨Real.exp_pos s, hs.le⟩
      rw [dyr_conn I.boe hG (Real.exp_pos s), RootP.Wf, inv_re] at h3
      rw [hL.log.eq]
      exact pos_of_mul_pos_left (by rwa [div_eq_mul_inv] at h3) (inv_nonneg.2 (normSq_nonneg _)))
    exact ⟨L, k, hL, hk⟩
  choose! L K hL hK using key
  have hdbl : ∀ θ, Lands R c θ z → Lands R c (2 ^ p * θ) z :=
      fun θ h => by have := X.ld_iter h p; rwa [D.fix] at this
  obtain ⟨θ₀, -, hθ₀, -⟩ := I.two D hl hq (by nlinarith)
  refine rot_of_index (Θ := {θ | Lands R c θ z}) (K := K) hq S.cop ⟨θ₀, hθ₀⟩ (fun θ h m =>
      X.ld_add m h) hdbl (fun θ h θ' h' hlt => ?_) (fun θ h m => ?_) (fun θ h => ?_)
      (fun θ h θ' h' => ?_) (fun θ h => (I.period D hl hq h).1)
  · exact (hK θ h).mono (hK θ' h') (hL θ h).log.arc (hL θ' h').log.arc ((hL θ h).dis hΦ (hL θ' h')
      hlt.ne) ((hL θ h).below hΦ (hL θ' h') hlt)
  · have h1 := (hK θ h).add m
    rw [← ((hL θ h).add m).unique (hL _ (X.ld_add m h))] at h1
    exact (hK _ (X.ld_add m h)).unique h1
  · refine idx_map hq (F := (f c)^[p]) (v := z) (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0))
      D.fix (hK θ h) (hK _ (hdbl θ h)) (hL θ h).log.arc (d := p * Real.log 2) fun s => ?_
    rw [(hL _ (hdbl θ h)).log.eq, (hL θ h).log.eq, add_sub_cancel]
    congr 1
    rw [pr, pr, rayG, rayG, hΦ.iter p _ (W_one θ s), exp_shift, ← exp_natCast_mul]
    congr 2; push_cast; ring
  · rcases cases_of I.jan I.rays I.boe I.eq I.land c hc z p θ hp D.per ⟨p * q, hn,
      I.period D hl hq h⟩ h with ⟨h3, -⟩ | h3
    · obtain ⟨k, hk⟩ := h3 θ h
      exact absurd hk ((I.period D hl hq h).2 p hp (by nlinarith) k)
    · obtain ⟨j, m, rfl⟩ := h3 θ' h'
      have h4 : Lands R c (2 ^ j * θ) z := by have := X.ld_add (-m) h'; rwa [show 2 ^ j * θ + (m :
          ℝ) + ((-m : ℤ) : ℝ) = 2 ^ j * θ by push_cast; ring] at this
      have h5 : (f c)^[j] z = z := tendsto_nhds_unique (X.ld_iter h j) h4
      obtain ⟨i, rfl⟩ : p ∣ j := by rw [← D.per]; exact Function.IsPeriodicPt.minimalPeriod_dvd h5
      exact ⟨i, m, rfl⟩

end MLC.MilS
