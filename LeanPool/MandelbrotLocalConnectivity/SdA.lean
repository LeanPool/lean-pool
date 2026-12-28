/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwD

/-!
# The rectangle of two intervals, with its vertical sides

`notes-review/AL-blueprint-A.md`, section 4 (R1), package B2. `SRec h T I J W Φ Ψ`: the conformal
rectangle of the strip `S h` for the interval `I` of the lower line and the interval `J` of the
lower line of a second strip, read through `T`.
The field `near` says what the vertical sides are: an interval of ANY strip that meets neither `I`
nor `J` goes to one of them.

* `exists_srec`: it exists unless the side class has width `⊤`.
* `exists_hop`: it exists for `T = id` and two intervals of the line with disjoint closures; if
  they are close to each other, then `W > 2`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf

/-- some real point of `I` goes to a real point of `J` -/
def Ms (h : ℝ) (V : ℂ → ℂ) (I J : Set ℝ) : Prop :=
  ∃ x ∈ I, ∃ u ∈ J, Tendsto V (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ))

lemma Ms.congr {h : ℝ} {V V' : ℂ → ℂ} {I J : Set ℝ} (H : Ms h V I J)
    (e : ∀ z ∈ S h, V z = V' z) : Ms h V' I J :=
  by
  obtain ⟨x, hx, u, hu, h1⟩ := H
  exact
    ⟨x, hx, u, hu,
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using e z hz)⟩

lemma real_neBot {h : ℝ} (hh : 0 < h) (x : ℝ) : (𝓝[S h] (x : ℂ)).NeBot :=
  by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h1 : Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    simpa using
      ((by fun_prop : Continuous fun y : ℝ => (x + y * I : ℂ)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  exact
    mem_closure_of_tendsto h1
      (by filter_upwards [Ioo_mem_nhdsGT hh] with y hy using by simpa [S] using hy)

/-- the rectangle and its sides -/
structure SRec (h : ℝ) (T : ℂ → ℂ) (I J : Set ℝ) (W : ℝ) (Φ Ψ : ℂ → ℂ) : Prop where
  pos : 0 < W
  ln : Lines (S h) (sideA h I) (sideB h T J) W Φ
  ht : Height (S h) (sideA h I) (sideB h T J) W Ψ
  l : ∀ w ∈ Bx W, Ψ (Φ w) = w
  r : ∀ z ∈ S h, Φ (Ψ z) = z
  near :
    ∀ (P P₂ V V' : ℂ → ℂ) (h₂ u v : ℝ),
      0 < h₂ →
        Lift P P₂ h h₂ V V' →
          u < v →
            ¬Ms h V I (Ioo u v) →
              ¬Ms h₂ (fun z => T (V' z)) (Ioo u v) J →
                ∃ σ : Bool,
                  ∀ y ∈ Ioo u v,
                    Tendsto (fun z => if σ then (Ψ (V' z)).re else W - (Ψ (V' z)).re)
                      (𝓝[S h₂] (y : ℂ)) (𝓝 0)

namespace SRec
variable {h W : ℝ} {T Φ Ψ : ℂ → ℂ} {I J : Set ℝ} (R : SRec h T I J W Φ Ψ)
include R

lemma injΦ : InjOn Φ (Bx W) := fun x hx y hy e => by rw [← R.l x hx, e, R.l y hy]
lemma injΨ : InjOn Ψ (S h) := fun x hx y hy e => by rw [← R.r x hx, e, R.r y hy]
lemma width : pw (Fam (S h) (sideA h I) (sideB h T J)) = ENNReal.ofReal W :=
  le_antisymm (R.ht.pw_le (isOpen_S h) R.injΨ) (R.ln.le_pw R.injΦ)
lemma start {x : ℝ} (hx : x ∈ Ioo 0 W) :
    ∃ s ∈ I, Tendsto (fun y : ℝ => Φ (x + y * Complex.I)) (𝓝[>] 0) (𝓝[S h] (s : ℂ)) := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := R.ln.start x hx; exact ⟨s, hs, h1⟩
lemma fin {x : ℝ} (hx : x ∈ Ioo 0 W) :
    ∃ s ∈ J, Tendsto (fun y : ℝ => T (Φ (x + y * Complex.I))) (𝓝[<] 1) (𝓝 (s : ℂ)) := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := R.ln.fin x hx; exact ⟨s, hs, (tendsto_sideB.1 h1).1⟩
end SRec

/-! ## 1. Whole lines -/

section
variable {Θ Θ' V V' : ℂ → ℂ} {a b c d : ℝ}

/-- if no real point goes to a real point, then the Moebius map has these signs -/
lemma neg_of (L : Lift Θ id 1 1 Θ Θ') (H : ¬Ms 1 Θ univ univ) :
    ∃ a b c d, Mob 1 1 Θ a b c d ∧ a * c ≤ 0 ∧ b * d ≤ 0 ∧ a * d + b * c ≤ -1 :=
  by
  obtain ⟨a, b, c, d, M⟩ := exists_mob one_pos one_pos L
  have hdet := M.det
  have H' : ∀ r > 0, (a * r + b) * (c * r + d) ≤ 0 := fun r hr =>
    by
    by_contra! h1
    have e : exp (π * ((Real.log r / π : ℝ) : ℂ) / (1 : ℝ)) = r := by
      rw [exp_low, div_one, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log hr]
    exact H ⟨Real.log r / π, mem_univ _, _, mem_univ _, Mob.lim_real M one_pos L.m e h1⟩
  have e : ∀ r, (a * r + b) * (c * r + d) = a * c * r ^ 2 + (a * d + b * c) * r + b * d :=
    fun r => by ring
  have hac : a * c ≤ 0 :=
    quad_neg (B := a * d + b * c) (C := b * d) fun u hu => by rw [← e]; exact H' u hu
  have hbd : b * d ≤ 0 :=
    quad_neg (B := a * d + b * c) (C := a * c) fun u hu =>
      by
      have h1 := H' u⁻¹ (inv_pos.2 hu)
      rw [e] at h1
      have h2 :
        b * d * u ^ 2 + (a * d + b * c) * u + a * c =
          u ^ 2 * (a * c * u⁻¹ ^ 2 + (a * d + b * c) * u⁻¹ + b * d) :=
        by field_simp; ring
      rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  refine ⟨a, b, c, d, M, hac, hbd, ?_⟩
  have hsq : (a * d + b * c) ^ 2 = 1 + 4 * (a * c) * (b * d) := by
    linear_combination (a * d - b * c + 1) * hdet
  have h1 : 0 ≤ (a * c) * (b * d) := mul_nonneg_of_nonpos_of_nonpos hac hbd
  by_contra! h2
  have h3 : 1 ≤ a * d + b * c := by
    nlinarith
      -- then the map is positive somewhere
  have key : ∀ u > 0, a * c * u ^ 2 + (a * d + b * c) * u + b * d ≤ 0 := fun u hu => by
    rw [← e]; exact H' u hu
  have hac' : a * c < 0 := by
    refine hac.lt_of_ne fun h0 => ?_
    have := key (1 + |b * d|) (by positivity)
    rw [h0] at this; nlinarith [neg_abs_le (b * d), abs_nonneg (b * d)]
  have h4 := key ((a * d + b * c) / (2 * -(a * c))) (div_pos (by linarith) (by linarith))
  have h5 :
    a * c * ((a * d + b * c) / (2 * -(a * c))) ^ 2 +
          (a * d + b * c) * ((a * d + b * c) / (2 * -(a * c))) +
        b * d =
      1 / (4 * -(a * c)) :=
    by
    have :
      a * c * ((a * d + b * c) / (2 * -(a * c))) ^ 2 +
            (a * d + b * c) * ((a * d + b * c) / (2 * -(a * c))) +
          b * d =
        ((a * d + b * c) ^ 2 - 4 * (a * c) * (b * d)) / (4 * -(a * c)) :=
      by
      generalize a * d + b * c = β at *
      generalize a * c = α at *
      have h6 := hac'.ne
      field_simp; ring
    rw [this, hsq]; congr 1; ring
  rw [h5] at h4
  exact absurd h4 (not_le.2 (div_pos one_pos (by linarith)))

/-- where the lower line goes under the inverse -/
lemma exists_low (L : Lift V id 1 1 V V') (H : ¬Ms 1 V univ univ) :
    ∃ v : ℝ → ℝ,
      Continuous v ∧
        Injective v ∧ ∀ u : ℝ, Tendsto V' (𝓝[S 1] (u : ℂ)) (𝓝 ((v u : ℂ) + (1 : ℝ) * I)) :=
  by
  obtain ⟨a, b, c, d, M, h1, h2, h3⟩ := neg_of L H
  have hdet := M.det
  have M' := M.inv L
  have had : a * d ≤ 0 := by linarith
  have hbc : b * c ≤ 0 := by linarith
  have hab : 0 ≤ a * b :=
    by
    have h4 : 0 < c ^ 2 + d ^ 2 := by
      by_contra! h4
      have : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      have : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
      simp_all
    refine nonneg_of_mul_nonneg_left (b := c ^ 2 + d ^ 2) ?_ h4
    linarith [mul_nonneg_of_nonpos_of_nonpos h1 hbc, mul_nonneg_of_nonpos_of_nonpos h2 had,
      (by ring : a * b * (c ^ 2 + d ^ 2) = a * c * (b * c) + b * d * (a * d))]
  have hcd : 0 ≤ c * d :=
    by
    have h4 : 0 < a ^ 2 + b ^ 2 := by
      by_contra! h4
      have : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp_all
    refine nonneg_of_mul_nonneg_left (b := a ^ 2 + b ^ 2) ?_ h4
    linarith [mul_nonneg_of_nonpos_of_nonpos h1 had, mul_nonneg_of_nonpos_of_nonpos h2 hbc,
      (by ring : c * d * (a ^ 2 + b ^ 2) = a * c * (a * d) + b * d * (b * c))]
  have neg : ∀ E > 0, (d * E + -b) * (-c * E + a) < 0 := fun E hE =>
    by
    have : (d * E + -b) * (-c * E + a) = -(c * d) * E ^ 2 + (a * d + b * c) * E - a * b :=
      by ring
    rw [this]; nlinarith [mul_nonneg hcd (sq_nonneg E)]
  let g : ℝ → ℝ := fun u =>
    (d * Real.exp (π * u / 1) + -b) / (-c * Real.exp (π * u / 1) + a)
  have n1 : ∀ u : ℝ, -c * Real.exp (π * u / 1) + a ≠ 0 := fun u =>
    right_ne_zero_of_mul (neg _ (Real.exp_pos _)).ne
  have n2 : ∀ u : ℝ, d * Real.exp (π * u / 1) + -b ≠ 0 := fun u =>
    left_ne_zero_of_mul (neg _ (Real.exp_pos _)).ne
  have g0 : ∀ u, g u < 0 := fun u =>
    by
    rcases mul_neg_iff.1 (neg _ (Real.exp_pos (π * u / 1))) with h | h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  have hp := Real.pi_pos
  refine ⟨fun u => 1 / π * Real.log (-g u), ?_, fun u u' he => ?_, fun u => ?_⟩
  · exact
      continuous_const.mul
        (Continuous.log ((Continuous.div (by fun_prop) (by fun_prop) n1).neg) fun u =>
          (neg_pos.2 (g0 u)).ne')
  · have h4 : g u = g u' :=
      by
      have h5 := mul_left_cancel₀ (one_div_ne_zero hp.ne') he
      exact neg_injective (Real.log_injOn_pos (neg_pos.2 (g0 u)) (neg_pos.2 (g0 u')) h5)
    rw [div_eq_div_iff (n1 u) (n1 u')] at h4
    have h5 : Real.exp (π * u / 1) = Real.exp (π * u' / 1) := by
      linear_combination h4 - (Real.exp (π * u / 1) - Real.exp (π * u' / 1)) * hdet
    have h6 := Real.exp_injective h5
    rw [div_one, div_one] at h6; exact mul_left_cancel₀ hp.ne' h6
  · have h4 := M'.lim one_pos L.m' (exp_low u) (n1 u) (n2 u)
    convert h4 using 2
    have e6 : log ((g u : ℝ) : ℂ) = Real.log (-g u) + π * I :=
      by
      have h5 : ((g u : ℝ) : ℂ) = exp (Real.log (-g u) + π * I) := by
        rw [Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (neg_pos.2 (g0 u))];
        push_cast; ring
      rw [h5, log_exp (by simp; linarith) (by simp)]
    change _ = ((1 : ℝ) : ℂ) / π * log ((g u : ℝ) : ℂ)
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [e6]; push_cast; field_simp

/-- **The vertical sides**, for whole lines. -/
lemma near₀ (C : Cf 1 1 Θ a b c d) (hΘ : MapsTo Θ (S 1) (S 1)) {lo hi W : ℝ} {Φ Ψ : ℂ → ℂ}
    (hJ : Jv 1 1 Θ = Ioo lo hi) (hlt : lo < hi) (q : QU 1 lo hi W Φ Ψ)
    (L : Lift V id 1 1 V V') (n1 : ¬Ms 1 V univ univ)
    (n2 : ¬Ms 1 (fun z => Θ (V' z)) univ univ) :
    ∃ σ : Bool,
      ∀ u : ℝ,
        Tendsto (fun z => if σ then (Ψ (V' z)).re else W - (Ψ (V' z)).re) (𝓝[S 1] (u : ℂ))
          (𝓝 0) :=
  by
  obtain ⟨v, v1, v2, v3⟩ := exists_low L n1
  have hv : ∀ u : ℝ, Tendsto V' (𝓝[S 1] (u : ℂ)) (𝓝[S 1] ((v u : ℂ) + (1 : ℝ) * I)) :=
    fun u =>
    tendsto_nhdsWithin_iff.2
      ⟨v3 u, by filter_upwards [self_mem_nhdsWithin] with z hz using L.m' hz⟩
  have h1 : ∀ u, v u ∉ Ioo lo hi := fun u hu =>
    by
    obtain ⟨w, hw⟩ := C.lim_up hΘ (hJ ▸ hu)
    exact
      n2
        ⟨u, mem_univ _, w, mem_univ _, hw.comp (hv u)⟩
          -- no value between, by the intermediate value theorem
  have h2 : ∀ u u', v u ≤ lo → hi ≤ v u' → False := fun u u' k1 k2 =>
    by
    obtain ⟨w, hw⟩ :=
      mem_range_of_exists_le_of_exists_ge v1 ⟨u, k1.trans (left_lt_add_div_two.2 hlt).le⟩
        ⟨u', (add_div_two_lt_right.2 hlt).le.trans k2⟩
    exact h1 w (hw ▸ ⟨left_lt_add_div_two.2 hlt, add_div_two_lt_right.2 hlt⟩)
  have h3 : ∀ u, v u ≤ lo ∨ hi ≤ v u := fun u => by by_contra! h; exact h1 u h
  have hm := Continuous.strictMono_of_inj v1 v2
  by_cases h4 : v 0 ≤ lo
  · have h5 : ∀ u, v u ≤ lo := fun u => (h3 u).resolve_right fun h => h2 0 u h4 h
    refine ⟨true, fun u => ?_⟩
    have h6 : v u < lo := by
      rcases hm with hm | hm
      · exact (hm (lt_add_one u)).trans_le (h5 _)
      · exact (hm (sub_one_lt u)).trans_le (h5 _)
    simpa [Function.comp_def] using (q.left _ h6).comp (hv u)
  · have h5 : ∀ u, hi ≤ v u := fun u =>
      (h3 u).resolve_left fun h => h2 u 0 h ((h3 0).resolve_left h4)
    refine ⟨false, fun u => ?_⟩
    have h6 : hi < v u := by
      rcases hm with hm | hm
      · exact (h5 _).trans_lt (hm (sub_one_lt u))
      · exact (h5 _).trans_lt (hm (lt_add_one u))
    simpa [Function.comp_def] using ((q.right _ h6).comp (hv u)).const_sub W
end

/-! ## 2. Intervals -/

/-- `μ` opens the interval `I` -/
structure Op (h : ℝ) (I : Set ℝ) (μ μ' : ℂ → ℂ) : Prop where
  L : Lift μ id h 1 μ μ'
  a : ∀ x ∈ I, ∃ u : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ))
  b : ∀ u : ℝ, ∃ x ∈ I, Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝 (x : ℂ))

lemma Op.lim {h : ℝ} {I : Set ℝ} {μ μ' : ℂ → ℂ} (O : Op h I μ μ') (u : ℝ) :
    ∃ x ∈ I,
      Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝[S h] (x : ℂ)) ∧
        Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ)) :=
  by
  obtain ⟨x, hx, h1⟩ := O.b u
  have h1' : Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝[S h] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨h1, by filter_upwards [self_mem_nhdsWithin] with z hz using O.L.m' hz⟩
  obtain ⟨u', h2⟩ := O.a x hx
  have h3 : Tendsto (fun z => z) (𝓝[S 1] (u : ℂ)) (𝓝 (u' : ℂ)) :=
    (h2.comp h1').congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz using O.L.r z hz)
  have := real_neBot one_pos u
  exact
    ⟨x, hx, h1', by rwa [tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h3]⟩

lemma Op.ms {h h₂ : ℝ} {I J : Set ℝ} {μ μ' ν ν' V : ℂ → ℂ} (O : Op h I μ μ')
    (O₂ : Op h₂ J ν ν') (hV : MapsTo V (S h) (S h₂))
    (H : Ms 1 (fun z => ν (V (μ' z))) univ univ) : Ms h V I J :=
  by
  obtain ⟨u, -, w, -, h1⟩ := H
  obtain ⟨x, hx, -, h2⟩ := O.lim u
  obtain ⟨y, hy, h3, -⟩ := O₂.lim w
  refine ⟨x, hx, y, hy, ?_⟩
  have h4 : Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝[S 1] (u : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨h2, by filter_upwards [self_mem_nhdsWithin] with z hz using O.L.m hz⟩
  have h5 : Tendsto (fun z => ν (V (μ' (μ z)))) (𝓝[S h] (x : ℂ)) (𝓝[S 1] (w : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨h1.comp h4, by
        filter_upwards [self_mem_nhdsWithin] with z hz using
          O₂.L.m (hV (O.L.m' (O.L.m hz)))⟩
  exact
    ((h3.mono_right nhdsWithin_le_nhds).comp h5).congr'
      (by
        filter_upwards [self_mem_nhdsWithin] with z hz using by
          rw [comp_apply, O.L.l z hz, O₂.L.l _ (hV hz)])

section
variable {h h' : ℝ} {P P' T T' : ℂ → ℂ} {I J : Set ℝ}

/-- the rectangle from the Moebius map -/
theorem srec_of (hQ : QuadMap) (L : Lift P P' h h' T T') {μ μ' ν ν' : ℂ → ℂ}
    (O : Op h I μ μ') (O₂ : Op h' J ν ν') {a b c d : ℝ}
    (C : Cf 1 1 (fun z => ν (T (μ' z))) a b c d) : ∃ W Φ Ψ, SRec h T I J W Φ Ψ :=
  by
  obtain ⟨LΘ, k1, k2, k3, k4⟩ := open_sides L O.L O₂.L O.a O.b O₂.a O₂.b
  obtain ⟨lo, hi, W, Φ, Ψ, e, q, q1, q2⟩ := rect₀ hQ LΘ C
  have hlt : lo < hi :=
    by
    obtain ⟨lo', hi', h1, h2⟩ := AlignWeight.cf_Jv_Ioo C LΘ.m
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 h1
    rw [← h2, e] at hx; exact hx.1.trans hx.2
  refine
    ⟨W, fun w => μ' (Φ w), fun z => Ψ (μ z), q.pos,
      ⟨O.L.d'.comp q1.d q1.m, O.L.m'.comp q1.m, fun x hx => by
        obtain ⟨l, j1, j2⟩ := q1.start x hx
        obtain ⟨l', j3, j4⟩ := k1 l j1
        exact ⟨l', j3, j4.comp j2⟩,
        fun x hx => by obtain ⟨l, j1, j2⟩ := q1.fin x hx; obtain ⟨l', j3, j4⟩ := k2 l j1; exact ⟨l',
          j3, j4.comp j2⟩⟩,
      ⟨q2.d.comp O.L.d O.L.m, q2.m.comp O.L.m, fun l hl => by
        obtain ⟨l', j1, j2⟩ := k3 l hl; exact (q2.bot l' j1).comp j2, fun l hl => by
        obtain ⟨l', j1, j2⟩ := k4 l hl; exact (q2.top l' j1).comp j2⟩,
      fun w hw => by simp only [O.L.r _ (q.m hw), q.l w hw], fun z hz => by
      simp only [q.r _ (O.L.m hz), O.L.l z hz], ?_⟩
  intro Q Q₂ V V' h₂ u v hh₂ M huv n1 n2
  obtain ⟨l, l', a1, a2, a3⟩ := exists_open hh₂ huv
  have O₃ : Op h₂ (Ioo u v) l l' := ⟨a1, a2, a3⟩
  obtain ⟨LV, -⟩ := open_sides M O.L O₃.L O.a O.b O₃.a O₃.b
  obtain ⟨σ, hσ⟩ :=
    near₀ C LΘ.m e hlt q LV (fun H => n1 (O.ms O₃ M.m H)) fun H =>
      n2
        (O₃.ms O₂ (V := fun z => T (V' z)) (fun z hz => L.m (M.m' hz))
          (H.congr fun z hz => by simp only [O.L.l _ (M.m' (O₃.L.m' hz))]))
  refine ⟨σ, fun y hy => ?_⟩
  obtain ⟨y', h1⟩ := O₃.a y hy
  have h2 : Tendsto l (𝓝[S h₂] (y : ℂ)) (𝓝[S 1] (y' : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨h1, by filter_upwards [self_mem_nhdsWithin] with z hz using O₃.L.m hz⟩
  exact
    ((hσ y').comp h2).congr'
      (by
        filter_upwards [self_mem_nhdsWithin] with z hz using by
          simp only [comp_apply, O₃.L.l z hz])

/-- **The rectangle of a side class of finite width.** -/
theorem exists_srec (hQ : QuadMap) (hh : 0 < h) (hh' : 0 < h') (L : Lift P P' h h' T T')
    {s t u v : ℝ} (hst : s < t) (huv : u < v)
    (hw : pw (Fam (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v))) ≠ ⊤) :
    ∃ W Φ Ψ, SRec h T (Ioo s t) (Ioo u v) W Φ Ψ :=
  by
  obtain ⟨μ, μ', Lμ, m1, m2⟩ := exists_open hh hst
  obtain ⟨ν, ν', Lν, n1, n2⟩ := exists_open hh' huv
  obtain ⟨LΘ, k1, k2, k3, k4⟩ := open_sides L Lμ Lν m1 m2 n1 n2
  rcases dich₁ LΘ with ⟨a, b, c, d, C⟩ | hT
  · exact srec_of hQ L ⟨Lμ, m1, m2⟩ ⟨Lν, n1, n2⟩ C
  · exact absurd ((transfer Lμ.d Lμ.m Lμ.d' Lμ.m' Lμ.l Lμ.r k1 k2 k3 k4).2 hT).width hw

end

lemma mob_comp {h h' h'' : ℝ} {T V : ℂ → ℂ} {a b c d a' b' c' d' : ℝ}
    (M : Mob h h' T a b c d) (N : Mob h' h'' V a' b' c' d') (hm : MapsTo T (S h) (S h')) :
    Mob h h'' (fun z => V (T z)) (a' * a + b' * c) (a' * b + b' * d) (c' * a + d' * c)
      (c' * b + d' * d) :=
  by
  refine ⟨by linear_combination (a' * d' - b' * c') * M.det + N.det, fun z hz => ?_⟩
  have h1 := M.eq z hz
  have h2 := N.eq _ (hm hz)
  push_cast
  linear_combination
    ((c : ℂ) * exp (π * z / h) + d) * h2 + (a' - c' * exp (π * V (T z) / h'')) * h1

/-- **The rectangle of a hop**: two intervals of the line on both sides of `m`. -/
theorem exists_hop (hQ : QuadMap) {h s m v : ℝ} (hh : 0 < h) (hs : s < m) (hv : m < v) :
    ∃ ε > 0,
      s < m - ε ∧
        m + ε < v ∧ ∃ W Φ Ψ, SRec h id (Ioo s (m - ε)) (Ioo (m + ε) v) W Φ Ψ ∧ 2 < W :=
  by
  have hπ := Real.pi_pos
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r < m - s ∧ r < v - m ∧ r < h :=
    by
    obtain ⟨r, h1, h2⟩ :=
      exists_between
        (show 0 < min (min (m - s) (v - m)) h from
          lt_min (lt_min (by linarith) (by linarith)) hh)
    rw [lt_min_iff, lt_min_iff] at h2; exact ⟨r, h1, h2.1.1, h2.1.2, h2.2⟩
  set ε := r * Real.exp (-(π * 3)) with hε
  have hε0 : 0 < ε := mul_pos r0 (Real.exp_pos _)
  have hεr : ε < r :=
    by
    have : Real.exp (-(π * 3)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    nlinarith
  have hst : s < m - ε := by linarith
  have huv : m + ε < v := by linarith
  refine ⟨ε, hε0, hst, huv, ?_⟩
  have L : Lift id id h h id id :=
    ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨μ, μ', Lμ, m1, m2, k, hk, M⟩ := exists_open' hh hst
  obtain ⟨ν, ν', Lν, n1, n2, k', hk', N⟩ := exists_open' hh huv
  have M' := mob_comp (M.inv Lμ) N Lμ.m'
  have e1 : Real.exp (π * (m - ε) / h) < Real.exp (π * (m + ε) / h) :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hπ) hh)
  have e2 : Real.exp (π * s / h) < Real.exp (π * (m - ε) / h) :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hπ) hh)
  have e3 : Real.exp (π * (m + ε) / h) < Real.exp (π * v / h) :=
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hπ) hh)
  have C : ∃ a b c d, Cf 1 1 (fun z => ν (id (μ' z))) a b c d :=
    by
    clear M N
    generalize Real.exp (π * s / h) = p at *
    generalize Real.exp (π * (m - ε) / h) = q at *
    generalize Real.exp (π * (m + ε) / h) = p₁ at *
    generalize Real.exp (π * v / h) = q₁ at *
    have hkk := mul_pos hk' hk
    have hdet := M'.det
    have a1 : k' * (k * q) + -k' * p₁ * -(-k) = -(k' * k * (p₁ - q)) := by ring
    have a2 : k' * -(-k * p) + -k' * p₁ * k = -(k' * k * (p₁ - p)) := by ring
    have a3 : -k' * (k * q) + k' * q₁ * -(-k) = k' * k * (q₁ - q) := by ring
    have a4 : -k' * -(-k * p) + k' * q₁ * k = k' * k * (q₁ - p) := by ring
    rw [a1, a2, a3, a4] at hdet M'
    have b1 := mul_pos hkk (sub_pos.2 e1)
    have b2 := mul_pos hkk (sub_pos.2 (e2.trans e1))
    have b3 := mul_pos hkk (sub_pos.2 (e1.trans e3))
    have b4 := mul_pos hkk (sub_pos.2 (e2.trans (e1.trans e3)))
    have c1 := mul_pos b1 b3
    have c2 := mul_pos b2 b4
    have c3 := mul_pos b1 b4
    have c4 := mul_pos b2 b3
    exact ⟨_, _, _, _, M', one_pos, one_pos, by linarith, by linarith, by linarith⟩
  obtain ⟨a, b, c, d, C⟩ := C
  obtain ⟨W, Φ, Ψ, R⟩ := srec_of hQ L ⟨Lμ, m1, m2⟩ ⟨Lν, n1, n2⟩ C
  refine
    ⟨W, Φ, Ψ, R, ?_⟩
      -- the half circles
  set F : ℂ → ℂ := fun w => m - r * exp (-(π * w)) with hF
  have him : ∀ z, (F z).im = r * (Real.exp (-(π * z.re)) * Real.sin (π * z.im)) := fun z =>
    by simp [hF, exp_im, exp_re]
  have hm : MapsTo F (Bx 3) (S h) := fun z hz =>
    by
    have h1 : 0 < Real.sin (π * z.im) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hz.2.1) (by nlinarith [hz.2.2])
    have h2 : Real.exp (-(π * z.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hz.1.1])
    have h3 := Real.sin_le_one (π * z.im)
    have h4 := Real.exp_pos (-(π * z.re))
    refine ⟨?_, ?_⟩ <;> rw [him]
    · positivity
    · have : Real.exp (-(π * z.re)) * Real.sin (π * z.im) ≤ 1 := by nlinarith
      nlinarith
  have hlim :
    ∀ x y₀ : ℝ,
      ∀ s : Set ℝ, Tendsto (fun y : ℝ => F (x + y * I)) (𝓝[s] y₀) (𝓝 (F (x + y₀ * I))) :=
    fun x y₀ s =>
    ((by fun_prop : Continuous fun y : ℝ => F (x + y * I)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hx :
    ∀ x ∈ Ioo (0 : ℝ) 3, ε < r * Real.exp (-(π * x)) ∧ r * Real.exp (-(π * x)) < r :=
    fun x hx =>
    ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith [hx.2])) r0, by
      have := Real.exp_lt_one_iff.2 (show -(π * x) < 0 by nlinarith [hx.1]); nlinarith⟩
  have q : Lines (S h) (sideA h (Ioo s (m - ε))) (sideB h id (Ioo (m + ε) v)) 3 F :=
    by
    refine
      ⟨by fun_prop, hm, fun x hx' =>
        ⟨_,
          ⟨m - r * Real.exp (-(π * x)),
            ⟨by linarith [(hx x hx').2], by linarith [(hx x hx').1]⟩, rfl⟩,
          tendsto_nhdsWithin_iff.2 ⟨?_, (pt_ev hx').1.mono fun y hy => hm hy⟩⟩,
        fun x hx' =>
        ⟨_,
          ⟨m + r * Real.exp (-(π * x)),
            ⟨by linarith [(hx x hx').1], by linarith [(hx x hx').2]⟩, rfl⟩,
          tendsto_sideB.2 ⟨?_, (pt_ev hx').2.mono fun y hy => hm hy⟩⟩⟩
    · refine (hlim x 0 (Ioi 0)).trans (le_of_eq ?_)
      congr 1; simp [hF]
    · refine (hlim x 1 (Iio 1)).trans (le_of_eq ?_)
      congr 1
      have : exp (-(π * (x + (1 : ℝ) * I))) = -exp (-(π * x)) := by
        rw [show (-(π * (x + (1 : ℝ) * I)) : ℂ) = -(π * x) - π * I by push_cast; ring,
          exp_sub, exp_pi_mul_I];
        ring
      simp only [hF, this]; push_cast; ring
  have :=
    q.mono R.ht R.pos.le differentiableOn_id (mapsTo_id _) (fun l hl => ⟨l, hl, tendsto_id⟩)
      fun l hl => ⟨l, hl, tendsto_id⟩
  linarith

end MLC.Sd
