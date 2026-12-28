/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitA
public import LeanPool.MandelbrotLocalConnectivity.TwoRiemann

/-! # Quadratic-like maps with critical point `0`: Riemann maps, and the two fixed points

First part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, section 0).
* `two_zeros`: `t² - ι(t)` has exactly two zeros in the unit disk if `|ι| ≤ ρ < 1`, with
  multiplicity (maximum principle in place of Rouché's theorem);
* `QE.fixed`: a quadratic-like map has exactly two fixed points if none has derivative `1`;
* `ql_of_top`: the topological form `TopQL` gives the form `QL` with Riemann maps, `F(ψ t) =
  φ(t²)` (converse of `topQL`). -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit

/-- the Riemann mapping theorem for simply connected domains, normalized at a point -/
lemma riem (hRM : Ident.RiemannMapping) {V : Set ℂ} (hV : IsOpen V)
    (hs : IsSimplyConnected V) (hne : V ≠ univ) {a : ℂ} (ha : a ∈ V) : ∃ φ, Unif φ V a :=
  by
  obtain ⟨φ, χ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hRM V hV hs.isPathConnected.isConnected.isPreconnected hne
      (fun K hK hKc x hx hb => TwoRiemann.no_holes hV hs hK hKc hx hb) a ha
  refine ⟨φ, h1, fun s hs t ht he => by rw [← h5 s hs, he, h5 t ht], ?_, h7⟩
  exact
    Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact h2 ht) fun x hx =>
      ⟨χ x, h4 hx, h6 x hx⟩

/-- a continuous square root of a holomorphic function without zeros is holomorphic -/
lemma root_diff {U : Set ℂ} (hU : IsOpen U) {s g : ℂ → ℂ} (hs : ContinuousOn s U)
    (hg : DifferentiableOn ℂ g U) (h : ∀ z ∈ U, s z ^ 2 = g z) (h0 : ∀ z ∈ U, g z ≠ 0) :
    DifferentiableOn ℂ s U := by
  intro z hz
  have hz0 : s z ≠ 0 := fun h1 => h0 z hz (by rw [← h z hz, h1]; simp)
  have hsz : ContinuousAt s z := hs.continuousAt (hU.mem_nhds hz)
  have d := (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have : HasDerivAt s (deriv g z / (s z + s z)) z :=
    by
    rw [hasDerivAt_iff_tendsto_slope] at d ⊢
    have h2 : Tendsto (fun w => s w + s z) (𝓝[≠] z) (𝓝 (s z + s z)) :=
      (hsz.tendsto.mono_left nhdsWithin_le_nhds).add_const _
    have h3 : s z + s z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hz0
    refine (d.div h2 h3).congr' ?_
    filter_upwards [h2.eventually_ne h3, nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w h4 h5 h6
    have h7 : w - z ≠ 0 := sub_ne_zero.2 h6
    simp only [slope_def_field, Pi.div_apply]
    rw [← h w h5, ← h z hz]; field_simp; ring
  exact this.differentiableAt.differentiableWithinAt

/-! ## Two zeros -/

/--
a holomorphic function with positive real part on a circle about `0` does not vanish at `0`
-/
lemma re_pos {w : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hw : DifferentiableOn ℂ w (closedBall 0 r))
    (h : ∀ t : ℂ, ‖t‖ = r → 0 < (w t).re) : w 0 ≠ 0 :=
  by
  intro h0
  have hd : DifferentiableOn ℂ (fun t => Complex.exp (-w t)) (closedBall 0 r) := hw.neg.cexp
  have hne : (sphere (0 : ℂ) r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  obtain ⟨t₀, ht₀, hmax⟩ :=
    (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne
      ((hd.continuousOn.mono sphere_subset_closedBall).norm)
  have h1 : ‖Complex.exp (-w 0)‖ ≤ ‖Complex.exp (-w t₀)‖ :=
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun t => Complex.exp (-w t))
        (U := ball (0 : ℂ) r) isBounded_ball ?_ (fun t ht => ?_)
        (subset_closure (mem_ball_self hr))
    · exact (hd.mono closure_ball_subset_closedBall).diffContOnCl
    · rw [frontier_ball _ hr.ne'] at ht; exact isMaxOn_iff.1 hmax t ht
  rw [h0, neg_zero, Complex.exp_zero, norm_one, Complex.norm_exp, neg_re] at h1
  have h2 := h t₀ (mem_sphere_zero_iff_norm.1 ht₀)
  have h3 : Real.exp (-(w t₀).re) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  linarith

lemma re_inv_pos {z : ℂ} (h : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]; exact div_pos h (Complex.normSq_pos.2 fun h1 => by rw [h1] at h; simp at h)

section zeros
variable {ι : ℂ → ℂ} {ρ r : ℝ}

lemma sq_re (hι : ∀ t ∈ ball (0 : ℂ) 1, ‖ι t‖ ≤ ρ) (hr : 0 < r) (hr1 : r < 1)
    (hρ : ρ < r ^ 2) {t : ℂ} (ht : ‖t‖ = r) : 0 < ((t ^ 2 - ι t) / t ^ 2).re :=
  by
  have ht0 : t ^ 2 ≠ 0 := pow_ne_zero 2 fun h => by rw [h, norm_zero] at ht; linarith
  rw [sub_div, div_self ht0, sub_re, one_re]
  have h1 : ‖ι t / t ^ 2‖ < 1 :=
    by
    rw [norm_div, norm_pow, ht, div_lt_one (by positivity)]
    exact (hι t (by rw [mem_ball_zero_iff, ht]; exact hr1)).trans_lt hρ
  linarith [Complex.re_le_norm (ι t / t ^ 2)]

/-- on the circle of radius `r`, `(t - a)(r² - ā t)/t = |t - a|²` -/
lemma blaschke {t a : ℂ} (ht : ‖t‖ = r) :
    (t - a) * ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) = ((‖t - a‖ ^ 2 : ℝ) : ℂ) * t :=
  by
  have h1 : ((r : ℂ)) ^ 2 = t * (starRingEnd ℂ) t := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; push_cast; rfl
  have h2 : ((‖t - a‖ ^ 2 : ℝ) : ℂ) = (t - a) * ((starRingEnd ℂ) t - (starRingEnd ℂ) a) :=
    by rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2]; ring

lemma bl_ne (hr : 0 < r) {t a : ℂ} (ht : ‖t‖ ≤ r) (ha : ‖a‖ < r) :
    (r : ℂ) ^ 2 - (starRingEnd ℂ) a * t ≠ 0 :=
  by
  intro h
  have h1 : ‖((r : ℂ)) ^ 2‖ = ‖(starRingEnd ℂ) a * t‖ := by rw [sub_eq_zero.1 h]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    RCLike.norm_conj] at h1
  nlinarith [norm_nonneg t, norm_nonneg a]

lemma exists_r (hρ : ρ < 1) (a b d : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hd : d ∈ ball (0 : ℂ) 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ρ < r ^ 2 ∧ ‖a‖ < r ∧ ‖b‖ < r ∧ ‖d‖ < r :=
  by
  rw [mem_ball_zero_iff] at ha hb hd
  have e : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 ∧ ρ < r ^ 2 ∧ ‖a‖ < r ∧ ‖b‖ < r ∧ ‖d‖ < r :=
    by
    have h1 : ∀ x : ℝ, x < 1 → ∀ᶠ r : ℝ in 𝓝[<] 1, x < r := fun x hx =>
      nhdsWithin_le_nhds (lt_mem_nhds hx)
    have h2 : ∀ᶠ r : ℝ in 𝓝[<] 1, ρ < r ^ 2 :=
      by
      have : Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] 1) (𝓝 (1 ^ 2)) :=
        ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
      exact this.eventually (lt_mem_nhds (by simpa using hρ))
    filter_upwards [h1 0 one_pos, self_mem_nhdsWithin, h2, h1 _ ha, h1 _ hb, h1 _ hd] with r
      a1 a2 a3 a4 a5 a6 using ⟨a1, a2, a3, a4, a5, a6⟩
  exact e.exists

lemma div_zero' {v : ℂ → ℂ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hv : DifferentiableOn ℂ v (ball 0 1)) (h0 : v a = 0) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧ ∀ t, v t = (t - a) * u t :=
  ⟨dslope v a, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 hv, fun t => by
    have := sub_smul_dslope v a t; rw [h0, sub_zero, smul_eq_mul] at this; exact this.symm⟩

lemma re_mul_pos {x : ℝ} {z : ℂ} (hx : 0 < x) (hz : 0 < z.re) : 0 < ((x : ℂ) * z).re := by
  rw [Complex.re_ofReal_mul]; exact mul_pos hx hz

lemma sub_ne_of {t a : ℂ} (ht : ‖t‖ = r) (ha : ‖a‖ < r) : t - a ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, ht] at ha; exact lt_irrefl _ ha

lemma sq_pos_of {t a : ℂ} (ht : ‖t‖ = r) (ha : ‖a‖ < r) : 0 < ‖t - a‖ ^ 2 := by
  have := norm_pos_iff.2 (sub_ne_of ht ha); positivity

lemma mem_one (hr1 : r < 1) {t : ℂ} (ht : ‖t‖ ≤ r) : t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; linarith

lemma zero_one (hd : DifferentiableOn ℂ ι (ball 0 1)) (hρ : ρ < 1)
    (hι : ∀ t ∈ ball (0 : ℂ) 1, ‖ι t‖ ≤ ρ) : ∃ a ∈ ball (0 : ℂ) 1, a ^ 2 - ι a = 0 :=
  by
  by_contra! hno
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨r, hr, hr1, hρr, -⟩ := exists_r hρ 0 0 0 b0 b0 b0
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  refine
    re_pos (w := fun t => t ^ 2 / (t ^ 2 - ι t)) hr
      (DifferentiableOn.div (by fun_prop) (DifferentiableOn.sub (by fun_prop) (hd.mono hs))
        fun t ht => hno t (hs ht))
      (fun t ht => ?_) (by simp)
  have h2 := re_inv_pos (sq_re hι hr hr1 hρr ht)
  rwa [inv_div] at h2

lemma zero_two (hρ : ρ < 1) (hι : ∀ t ∈ ball (0 : ℂ) 1, ‖ι t‖ ≤ ρ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hue : ∀ t, t ^ 2 - ι t = (t - a) * u t) : ∃ b ∈ ball (0 : ℂ) 1, u b = 0 :=
  by
  by_contra! hno
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨r, hr, hr1, hρr, har, -⟩ := exists_r hρ a 0 0 ha b0 b0
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  refine
    re_pos (w := fun t => t * ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) / u t) hr
      (DifferentiableOn.div (by fun_prop) (hu.mono hs) fun t ht => hno t (hs ht))
      (fun t ht => ?_) (by simp)
  have h3 := re_inv_pos (sq_re hι hr hr1 hρr ht)
  have hta := sub_ne_of ht har
  have h5 := re_mul_pos (sq_pos_of ht har) h3
  rw [inv_div, hue t] at h5
  have h7 := hno t (mem_one hr1 ht.le)
  have h6 :
    t * ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) / u t =
      ((‖t - a‖ ^ 2 : ℝ) : ℂ) * (t ^ 2 / ((t - a) * u t)) :=
    by
    rw [mul_div_assoc', div_eq_div_iff h7 (mul_ne_zero hta h7)]
    linear_combination t * u t * blaschke (a := a) ht
  change 0 < (t * ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) / u t).re
  rw [h6]; exact h5

lemma zero_three (hρ : ρ < 1) (hι : ∀ t ∈ ball (0 : ℂ) 1, ‖ι t‖ ≤ ρ) {a b d : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hdb : d ∈ ball (0 : ℂ) 1)
    {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x (ball 0 1))
    (hxe : ∀ t, t ^ 2 - ι t = (t - a) * ((t - b) * ((t - d) * x t))) : False :=
  by
  obtain ⟨r, hr, hr1, hρr, har, hbr, hdr⟩ := exists_r hρ a b d ha hb hdb
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have ne :
    ∀ t : ℂ,
      ‖t‖ ≤ r →
        ((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) * ((r : ℂ) ^ 2 - (starRingEnd ℂ) b * t) *
            ((r : ℂ) ^ 2 - (starRingEnd ℂ) d * t) ≠
          0 :=
    fun t ht =>
    mul_ne_zero (mul_ne_zero (bl_ne hr ht har) (bl_ne hr ht hbr)) (bl_ne hr ht hdr)
  refine
    re_pos (w := fun t =>
      t * x t /
        (((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) * ((r : ℂ) ^ 2 - (starRingEnd ℂ) b * t) *
          ((r : ℂ) ^ 2 - (starRingEnd ℂ) d * t)))
      hr
      (DifferentiableOn.div (differentiableOn_id.mul (hx.mono hs)) (by fun_prop) fun t ht =>
        ne t (mem_closedBall_zero_iff.1 ht))
      (fun t ht => ?_) (by simp)
  have h3 := sq_re hι hr hr1 hρr ht
  have pa := sq_pos_of ht har; have pb := sq_pos_of ht hbr; have pd := sq_pos_of ht hdr
  have h5 := re_mul_pos (inv_pos.2 (mul_pos (mul_pos pa pb) pd)) h3
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
  have e1 := blaschke (a := a) ht; have e2 := blaschke (a := b) ht;
  have e3 := blaschke (a := d) ht
  have n1 := ne t ht.le
  have qa : ((‖t - a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pa.ne'
  have qb : ((‖t - b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pb.ne'
  have qd : ((‖t - d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pd.ne'
  have h6 :
    t * x t /
        (((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) * ((r : ℂ) ^ 2 - (starRingEnd ℂ) b * t) *
          ((r : ℂ) ^ 2 - (starRingEnd ℂ) d * t)) =
      (((‖t - a‖ ^ 2 * ‖t - b‖ ^ 2 * ‖t - d‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((t ^ 2 - ι t) / t ^ 2) :=
    by
    rw [hxe, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul]
    generalize ((‖t - a‖ ^ 2 : ℝ) : ℂ) = A at e1 qa ⊢
    generalize ((‖t - b‖ ^ 2 : ℝ) : ℂ) = B at e2 qb ⊢
    generalize ((‖t - d‖ ^ 2 : ℝ) : ℂ) = D at e3 qd ⊢
    generalize (r : ℂ) ^ 2 - (starRingEnd ℂ) a * t = a' at e1 n1 ⊢
    generalize (r : ℂ) ^ 2 - (starRingEnd ℂ) b * t = b' at e2 n1 ⊢
    generalize (r : ℂ) ^ 2 - (starRingEnd ℂ) d * t = d' at e3 n1 ⊢
    rw [← div_eq_inv_mul, div_div,
      div_eq_div_iff n1
        (mul_ne_zero (pow_ne_zero 2 ht0) (mul_ne_zero (mul_ne_zero qa qb) qd))]
    have : ((t - a) * a') * ((t - b) * b') * ((t - d) * d') = (A * t) * (B * t) * (D * t) :=
      by rw [e1, e2, e3]
    linear_combination -x t * this
  change
    0 <
      (t * x t /
          (((r : ℂ) ^ 2 - (starRingEnd ℂ) a * t) * ((r : ℂ) ^ 2 - (starRingEnd ℂ) b * t) *
            ((r : ℂ) ^ 2 - (starRingEnd ℂ) d * t))).re
  rw [h6]; exact h5

/--
**Two zeros**: `t² - ι(t) = (t - a)(t - b) u(t)` with `u` zero-free, if `|ι| ≤ ρ < 1` on the unit
disk.
-/
theorem two_zeros (hd : DifferentiableOn ℂ ι (ball 0 1)) (hρ : ρ < 1)
    (hι : ∀ t ∈ ball (0 : ℂ) 1, ‖ι t‖ ≤ ρ) :
    ∃ a ∈ ball (0 : ℂ) 1,
      ∃ b ∈ ball (0 : ℂ) 1,
        ∃ u : ℂ → ℂ,
          DifferentiableOn ℂ u (ball 0 1) ∧
            (∀ t ∈ ball (0 : ℂ) 1, u t ≠ 0) ∧
              ∀ t, t ^ 2 - ι t = (t - a) * ((t - b) * u t) :=
  by
  obtain ⟨a, ha, h1⟩ := zero_one hd hρ hι
  obtain ⟨u, hu, hue⟩ :=
    div_zero' ha (v := fun t => t ^ 2 - ι t) (DifferentiableOn.sub (by fun_prop) hd) h1
  obtain ⟨b, hb, h2⟩ := zero_two hρ hι ha hu hue
  obtain ⟨v, hv, hve⟩ := div_zero' hb hu h2
  refine ⟨a, ha, b, hb, v, hv, fun d hdb h3 => ?_, fun t => by rw [← hve t]; exact hue t⟩
  obtain ⟨x, hx, hxe⟩ := div_zero' hdb hv h3
  exact zero_three hρ hι ha hb hdb hx fun t => by rw [← hxe t, ← hve t]; exact hue t

end zeros

section
variable {c : ℂ} {p : ℕ} {U V : Set ℂ}

lemma top_three (h : TopQL c p U V) {a b d v : ℂ} (hv : v ∈ V) (ha : a ∈ U) (hb : b ∈ U)
    (hd : d ∈ U) (ha' : (f c)^[p] a = v) (hb' : (f c)^[p] b = v) (hd' : (f c)^[p] d = v)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False :=
  by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1⟩ := h
  have h2 : ({ a, b, d } : Set ℂ) ⊆ U ∩ (f c)^[p] ⁻¹' { v } :=
    by
    rintro x (rfl | rfl | rfl)
    exacts [⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hd, hd'⟩]
  have h3 : ({ a, b, d } : Set ℂ).encard = 3 :=
    encard_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩
  have h4 := (encard_le_encard h2).trans (h1 v hv)
  rw [h3] at h4; exact absurd h4 (by norm_num)

/-- `U` is closed in the preimage of `V` -/
lemma top_closed (h : TopQL c p U V) {z : ℂ} (hz : z ∈ closure U) (hz' : (f c)^[p] z ∈ V) :
    z ∈ U := by
  obtain ⟨-, hV, -, -, -, -, -, h1, -⟩ := h
  obtain ⟨ε, hε, h2⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz')
  have h3 := h1 _ h2 (isCompact_closedBall _ _)
  have h4 : z ∈ closure (U ∩ (f c)^[p] ⁻¹' closedBall ((f c)^[p] z) ε) :=
    by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro N hN
    have h5 : (f c)^[p] ⁻¹' closedBall ((f c)^[p] z) ε ∈ 𝓝 z :=
      (Pseudo.f_iter_diff c p).continuous.continuousAt (closedBall_mem_nhds _ hε)
    obtain ⟨x, hx, hxU⟩ := hz _ (inter_mem hN h5)
    exact ⟨x, hx.1, hxU, hx.2⟩
  rw [h3.isClosed.closure_eq] at h4; exact h4.1

lemma top_ne_univ (h : TopQL c p U V) : V ≠ univ := by
  intro hV
  have h1 : IsClosed U := isClosed_of_closure_subset fun z hz => top_closed h hz (hV ▸ mem_univ _)
  obtain ⟨hU, -, -, -, hc, -, -, -, h0, -⟩ := h
  have h2 : U = univ := IsClopen.eq_univ ⟨h1, hU⟩ ⟨0, h0⟩
  rw [h1.closure_eq, h2] at hc
  exact NormedSpace.unbounded_univ ℂ ℂ hc.isBounded

/-- `f^{q+1}(z) = G(z²)` -/
def G (c : ℂ) (q : ℕ) (w : ℂ) : ℂ := (f c)^[q] (w + c)

lemma G_sq (c : ℂ) (q : ℕ) (z : ℂ) : G c q (z ^ 2) = (f c)^[q + 1] z := by
  rw [G, Function.iterate_succ_apply]; rfl

lemma G_diff (c : ℂ) (q : ℕ) : Differentiable ℂ (G c q) :=
  (Pseudo.f_iter_diff c q).comp (differentiable_id.add_const c)

lemma G_deriv {q : ℕ} (h : TopQL c (q + 1) U V) : deriv (G c q) 0 ≠ 0 :=
  by
  have hU := h.1; have h0 : (0 : ℂ) ∈ U := h.2.2.2.2.2.2.2.2.1; have hm := h.2.2.2.2.2.2.1
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hU 0 h0
  have key : InjOn (G c q) (ball 0 (ε ^ 2)) :=
    by
    have k1 : ∀ x : ℂ, x ^ 2 ∈ ball (0 : ℂ) (ε ^ 2) → x ∈ U := fun x hx => h1 (by
      rw [mem_ball_zero_iff, norm_pow] at hx; rw [mem_ball_zero_iff];
          exact lt_of_pow_lt_pow_left₀ 2 hε.le hx)
    have k2 :
      ∀ x y : ℂ,
        x ^ 2 ∈ ball (0 : ℂ) (ε ^ 2) →
          y ^ 2 ∈ ball (0 : ℂ) (ε ^ 2) →
            G c q (x ^ 2) = G c q (y ^ 2) → x ≠ 0 → x ^ 2 = y ^ 2 :=
      by
      intro x y hx hy he hx0
      by_contra hne
      have hxn : (-x) ^ 2 ∈ ball (0 : ℂ) (ε ^ 2) := by rwa [neg_sq]
      refine
        top_three h (v := (f c)^[q + 1] x) (hm (k1 x hx)) (k1 x hx) (k1 _ hxn) (k1 y hy) rfl
          ?_ ?_ ?_ ?_ ?_
      · rw [← G_sq, neg_sq, G_sq]
      · rw [← G_sq, ← he, G_sq]
      · exact fun e => hx0 (self_eq_neg.1 e)
      · exact fun e => hne (by rw [e])
      · exact fun e => hne (by rw [← e, neg_sq])
    intro a ha b hb he
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b two_pos
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · rw [hx, hy]
      · exact (k2 y x hb ha he.symm hy).symm
    · exact k2 x y ha hb he hx
  exact
    Koebe.deriv_ne_zero_of_injOn isOpen_ball (G_diff c q).differentiableOn key
      (mem_ball_self (by positivity))

/-- `0` is the only preimage of its value -/
lemma top_zero {q : ℕ} (h : TopQL c (q + 1) U V) {z : ℂ} (hz : z ∈ U)
    (he : (f c)^[q + 1] z = (f c)^[q + 1] 0) : z = 0 :=
  by
  by_contra hz0
  have hU := h.1; have h0 : (0 : ℂ) ∈ U := h.2.2.2.2.2.2.2.2.1;
  have hm := h.2.2.2.2.2.2.1
  have hd : deriv (f c)^[q + 1] z ≠ 0 := fun h1 => hz0 (h.2.2.2.2.2.2.2.2.2.1 z hz h1)
  have hF := Pseudo.f_iter_diff c (q + 1)
  have hst : HasStrictDerivAt (f c)^[q + 1] (deriv (f c)^[q + 1] z) z :=
    (hF.analyticAt z).hasStrictDerivAt
  set N : Set ℂ := U ∩ {x | ‖z‖ / 2 < ‖x‖}
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hN : N ∈ 𝓝 z :=
    (hU.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds
      ⟨hz, by change ‖z‖ / 2 < ‖z‖; linarith⟩
  have h2 : (f c)^[q + 1] '' N ∈ 𝓝 ((f c)^[q + 1] 0) := by
    rw [← he, ← hst.map_nhds_eq hd]; exact image_mem_map hN
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), (f c)^[q + 1] w ∈ (f c)^[q + 1] '' N :=
    hF.continuous.continuousAt h2
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), -w ∈ U :=
    (continuous_neg (G := ℂ)).continuousAt.eventually (by simpa using hU.mem_nhds h0)
  have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < ‖z‖ / 2 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hzn)] with w hw using by
      simpa using hw
  have h12 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ U := hU.mem_nhds h0
  obtain ⟨w, ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩ :=
    ((((h12.and h3).and h4).and h5).filter_mono
          (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and
        self_mem_nhdsWithin).exists
  obtain ⟨x, hx, hxe⟩ := h7
  have h11 : w ≠ 0 := h10
  have hxn : ‖z‖ / 2 < ‖x‖ := hx.2
  refine
    top_three h (hm h6) h6 h8 hx.1 rfl (by rw [← G_sq, neg_sq, G_sq]) hxe
      (fun e => h11 (self_eq_neg.1 e)) ?_ ?_
  · rintro rfl; linarith
  · rintro rfl; rw [norm_neg] at hxn; linarith

end

/-- **The Riemann maps of a quadratic-like restriction of `f_c^p`**: converse of `Lit.topQL`. -/
theorem ql_of_top (hRM : Ident.RiemannMapping) {c : ℂ} {p : ℕ} {U V : Set ℂ} (hp : 1 ≤ p)
    (h : TopQL c p U V) : QL (f c)^[p] U V := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hne := top_ne_univ h
  have hGd := G_deriv h
  have hz := fun z hz he => top_zero h (z := z) hz he
  have h3 := fun a b d v => top_three h (a := a) (b := b) (d := d) (v := v)
  obtain ⟨hU, hV, hUs, hVs, hc, hcV, hm, hpr, h0, -, -⟩ := h
  have hUne : U ≠ univ := fun h1 => NormedSpace.unbounded_univ ℂ ℂ (h1 ▸ hc.isBounded.subset
      subset_closure)
  set F := (f c)^[q + 1] with hFdef
  have hF : Differentiable ℂ F := Pseudo.f_iter_diff c (q + 1)
  obtain ⟨φ, hφ⟩ := riem hRM hV hVs hne (hm h0)
  obtain ⟨ξ, hξ⟩ := riem hRM hU hUs hUne h0
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := hφ.exists_inv
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hχ0 : χ' (F 0) = 0 := by rw [← hφ.zero, hl' 0 b0]
  -- k(z²) = χ'(F z)
  set k : ℂ → ℂ := fun w => χ' (G c q w) with hk
  have hks : ∀ z, k (z ^ 2) = χ' (F z) := fun z => by rw [hk]; simp only [G_sq]; rfl
  have hk0 : k 0 = 0 := by have := hks 0; rwa [zero_pow two_ne_zero, hχ0] at this
  have hG0 : G c q 0 = F 0 := by have := G_sq c q 0; rwa [zero_pow two_ne_zero] at this
  set W : Set ℂ := G c q ⁻¹' V with hW
  have hWo : IsOpen W := hV.preimage (G_diff c q).continuous
  have hW0 : (0 : ℂ) ∈ W := by change G c q 0 ∈ V; rw [hG0]; exact hm h0
  have hkd : DifferentiableOn ℂ k W := hχ'.comp (G_diff c q).differentiableOn fun w hw => hw
  have hsd : DifferentiableOn ℂ (dslope k 0) W := (Complex.differentiableOn_dslope (hWo.mem_nhds
      hW0)).2 hkd
  have hsq : MapsTo (fun z : ℂ => z ^ 2) U W :=
    fun z hz => by change G c q (z ^ 2) ∈ V; rw [G_sq]; exact hm hz
  set s₀ : ℂ → ℂ := fun z => dslope k 0 (z ^ 2) with hs₀
  have hs₀d : DifferentiableOn ℂ s₀ U := hsd.comp (by fun_prop) hsq
  have hs₀e : ∀ z, z ^ 2 * s₀ z = χ' (F z) := fun z => by
    have := sub_smul_dslope k 0 (z ^ 2); rw [sub_zero, hk0, sub_zero, smul_eq_mul, hks]
        at this; exact this
  have hs₀0 : ∀ z ∈ U, s₀ z ≠ 0 := by
    intro z hzU h1
    have h2 := hs₀e z; rw [h1, mul_zero] at h2
    have h4 : F z = F 0 := by rw [← hr' _ (hm hzU), ← h2, hφ.zero]
    have h5 := hz z hzU h4
    rw [h5] at h1
    simp only [hs₀, zero_pow two_ne_zero, dslope_same] at h1
    have hinj : InjOn χ' V := fun a ha b hb e => by rw [← hr' a ha, e, hr' b hb]
    have h6 := Koebe.deriv_ne_zero_of_injOn hV hχ' hinj (hm h0)
    have h7 : HasDerivAt k (deriv χ' (F 0) * deriv (G c q) 0) 0 := by
      have a1 : HasDerivAt χ' (deriv χ' (F 0)) (G c q 0) := by rw [hG0]; exact
          (hχ'.differentiableAt (hV.mem_nhds (hm h0))).hasDerivAt
      exact a1.comp 0 (G_diff c q 0).hasDerivAt
    rw [h7.deriv] at h1
    exact mul_ne_zero h6 hGd h1
  obtain ⟨s, hs, hs2⟩ := Complex.exists_continuousOn_pow_eq hUs hU hs₀d.continuousOn (by
      rintro ⟨z, hzU, h1⟩; exact hs₀0 z hzU h1) two_ne_zero
  have hsdiff : DifferentiableOn ℂ s U := root_diff hU hs hs₀d (fun z _ => hs2 z) hs₀0
  set χ : ℂ → ℂ := fun z => z * s z with hχdef
  have hχd : DifferentiableOn ℂ χ U := differentiableOn_id.mul hsdiff
  have hχ2 : ∀ z, χ z ^ 2 = χ' (F z) := fun z => by rw [← hs₀e, ← hs2 z, hχdef]; ring
  have hχF : ∀ z ∈ U, φ (χ z ^ 2) = F z := fun z hzU => by rw [hχ2, hr' _ (hm hzU)]
  have hχm : MapsTo χ U (ball 0 1) := fun z hzU => by
    have h1 := hm' (hm hzU)
    rw [← hχ2, mem_ball_zero_iff, norm_pow] at h1
    rw [mem_ball_zero_iff]; exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  have hχz : ∀ z ∈ U, χ z = 0 → z = 0 := fun z hzU h1 => hz z hzU (by rw [← hχF z hzU, h1,
      zero_pow two_ne_zero, hφ.zero])
  have hχ00 : χ 0 = 0 := by simp [hχdef]
  have hUc : IsPreconnected U := hUs.isPathConnected.isConnected.isPreconnected
  -- the image is open
  have hop : IsOpen (χ '' U) := by
    rcases (hχd.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨w, h1⟩ | h1
    · exfalso
      have h2 : ∀ z ∈ U, z = 0 := fun z hzU => hχz z hzU (by rw [h1 z hzU, ← h1 0 h0, hχ00])
      have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds h0)
      obtain ⟨z, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
      exact h6 (h2 z h5)
    · exact h1 U Subset.rfl hU
  -- and closed in the disk
  have hsurj : ball (0 : ℂ) 1 ⊆ χ '' U := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hop ⟨0, b0, 0,
        h0, hχ00⟩ ?_
    rintro t ⟨ht, ht1⟩
    rw [mem_ball_zero_iff] at ht1
    set ρ := (‖t‖ + 1) / 2 with hρ
    have hρ1 : ρ < 1 := by rw [hρ]; linarith
    have hρ2 : ‖t‖ < ρ := by rw [hρ]; linarith
    have hρ0 : 0 ≤ ρ := (norm_nonneg t).trans hρ2.le
    have hB : closedBall (0 : ℂ) (ρ ^ 2) ⊆ ball 0 1 := closedBall_subset_ball (pow_lt_one₀ hρ0 hρ1
        two_ne_zero)
    have hA := (isCompact_closedBall (0 : ℂ) (ρ ^ 2)).image_of_continuousOn
        (hφ.diff.continuousOn.mono hB)
    have hC := (hpr _ (by rintro _ ⟨x, hx, rfl⟩; exact hφ.image ▸ mem_image_of_mem _ (hB hx)) hA)
    have hD := (hC.image_of_continuousOn (hχd.continuousOn.mono inter_subset_left)).isClosed
    refine image_mono inter_subset_left (hD.closure_subset (mem_closure_iff_nhds.2 fun N hN => ?_))
    obtain ⟨x, ⟨hx1, hx2⟩, z, hzU, rfl⟩ := mem_closure_iff_nhds.1 ht _ (inter_mem hN
        (isOpen_ball.mem_nhds (show t ∈ ball (0 : ℂ) ρ by rwa [mem_ball_zero_iff])))
    refine ⟨χ z, hx1, z, ⟨hzU, χ z ^ 2, ?_, hχF z hzU⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_pow]; rw [mem_ball_zero_iff] at hx2; gcongr
  have hinj : InjOn χ U := by
    intro a ha b hb he
    by_contra hab
    have ha0 : χ a ≠ 0 := fun h1 => hab (by rw [hχz a ha h1, hχz b hb (he ▸ h1)])
    obtain ⟨d, hd, hde⟩ := hsurj (show -χ a ∈ ball (0 : ℂ)
      1 by rw [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]; exact hχm ha)
    refine h3 a b d (F a) (hm ha) ha hb hd rfl (by rw [← hχF b hb, ← he, hχF a ha])
        (by rw [← hχF d hd, hde, neg_sq, hχF a ha]) hab ?_ ?_
    · rintro rfl; exact ha0 (self_eq_neg.1 hde)
    · rintro rfl; rw [← he] at hde; exact ha0 (self_eq_neg.1 hde)
  -- the inverse of χ
  have hξU : MapsTo ξ (ball 0 1) U := fun t ht => hξ.image ▸ mem_image_of_mem _ ht
  have hθ : Unif (fun t => χ (ξ t)) (ball 0 1) 0 := by
    refine ⟨hχd.comp hξ.diff hξU, fun a ha b hb he => hξ.inj ha hb (hinj (hξU ha) (hξU hb) he),
        ?_, by simp only [hξ.zero, hχ00]⟩
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hχm (hξU ht)
    · obtain ⟨z, hzU, rfl⟩ := hsurj ht
      rw [← hξ.image] at hzU; obtain ⟨x, hx, rfl⟩ := hzU; exact ⟨x, hx, rfl⟩
  obtain ⟨η, hη, hηm, hηl, hηr⟩ := hθ.exists_inv
  refine ⟨⟨fun t => ξ (η t), φ, ⟨hξ.diff.comp hη hηm, fun a ha b hb he => ?_, ?_, ?_⟩, hφ,
      fun t ht => ?_⟩, hc, hcV⟩
  · have := hξ.inj (hηm ha) (hηm hb) he
    rw [← hηr a ha, ← hηr b hb, this]
  · refine Subset.antisymm ?_ fun z hzU => ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hξU (hηm ht)
    · have h1 := hzU; rw [← hξ.image] at h1; obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨χ (ξ x), hχm hzU, by simp only; rw [hηl x hx]⟩
  · have h1 : η 0 = 0 := by have := hηl 0 b0; simp only [hξ.zero, hχ00] at this; exact this
    change ξ (η 0) = 0
    rw [h1, hξ.zero]
  · have h1 : χ (ξ (η t)) = t := hηr t ht
    rw [← hχF _ (hξU (hηm ht)), h1]

/-! ## Fixed points of a quadratic-like map -/

/--
a quadratic-like map with critical point `e`, in Riemann maps; `QL g U V` is `QE g U V 0` -/
def QE (g : ℂ → ℂ) (U V : Set ℂ) (e : ℂ) : Prop :=
  (∃ ψ φ, Unif ψ U e ∧ Unif φ V (g e) ∧ ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)) ∧
    IsCompact (closure U) ∧ closure U ⊆ V

/--
**The fixed points of a quadratic-like map**: there are two, `a` and `b`, no others, and `a = b`
iff the derivative there is `1`.
-/
theorem QE.fix {g : ℂ → ℂ} {U V : Set ℂ} {e : ℂ} (h : QE g U V e)
    (hg : Differentiable ℂ g) :
    ∃ a ∈ U,
      ∃ b ∈ U,
        g a = a ∧
          g b = b ∧
            (∀ z ∈ U, g z = z → z = a ∨ z = b) ∧
              (a = b → deriv g a = 1) ∧ (a ≠ b → deriv g a ≠ 1 ∧ deriv g b ≠ 1) :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hc, hcV⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have hUo := isOpen_unif h1; have hVo := isOpen_unif h2
  have hψU : MapsTo ψ (ball 0 1) U := fun t ht => h1.image ▸ mem_image_of_mem _ ht
  have hUV : U ⊆ V := subset_closure.trans hcV
  set ι : ℂ → ℂ := fun t => χ (ψ t) with hι
  have hιd : DifferentiableOn ℂ ι (ball 0 1) := hχ.comp h1.diff fun t ht => hUV (hψU ht)
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ < 1, ∀ z ∈ closure U, ‖χ z‖ ≤ ρ :=
    by
    obtain ⟨z, hz, hmax⟩ :=
      hc.exists_isMaxOn ⟨e, subset_closure (mem_unif h1)⟩ ((hχ.continuousOn.mono hcV).norm)
    exact ⟨‖χ z‖, mem_ball_zero_iff.1 (hm (hcV hz)), fun w hw => isMaxOn_iff.1 hmax w hw⟩
  obtain ⟨a, ha, b, hb, u, hu, hu0, hue⟩ :=
    two_zeros hιd hρ fun t ht => hρ2 _ (subset_closure (hψU ht))
  have fx : ∀ t ∈ ball (0 : ℂ) 1, (g (ψ t) = ψ t ↔ t ^ 2 - ι t = 0) := fun t ht =>
    by
    rw [h3 t ht, sub_eq_zero]
    constructor
    · intro h4; rw [hι]; simp only; rw [← h4, hl _ (sq_mem_ball ht)]
    · intro h4; rw [h4, hι];
      exact
        hr _
          (hUV (hψU ht))
            -- the derivative
  have dr :
    ∀ t ∈ ball (0 : ℂ) 1, t ^ 2 - ι t = 0 → (deriv g (ψ t) = 1 ↔ deriv ι t = 2 * t) :=
    fun t ht h4 =>
    by
    have d1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    have n1 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h1.diff h1.inj ht
    have ht2 := sq_mem_ball ht
    have n2 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj ht2
    have d2 := (h2.diff.differentiableAt (isOpen_ball.mem_nhds ht2)).hasDerivAt
    have d3 : HasDerivAt (fun s => g (ψ s)) (deriv g (ψ t) * deriv ψ t) t :=
      (hg (ψ t)).hasDerivAt.comp t d1
    have d4 : HasDerivAt (fun s => φ (s ^ 2)) (deriv φ (t ^ 2) * (2 * t)) t :=
      HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t d2 (by simpa using hasDerivAt_pow 2 t)
    have e1 :=
      (d3.congr_of_eventuallyEq (f₁ := fun s => φ (s ^ 2))
            (by
              filter_upwards [isOpen_ball.mem_nhds ht] with s hs using
                (h3 s hs).symm)).unique
        d4
    have d5 : HasDerivAt ι (deriv ι t) t :=
      (hιd.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    have d6 : HasDerivAt (fun s => φ (ι s)) (deriv φ (t ^ 2) * deriv ι t) t :=
      by
      have : HasDerivAt φ (deriv φ (t ^ 2)) (ι t) := by rw [← sub_eq_zero.1 h4]; exact d2
      exact this.comp t d5
    have e2 :=
      (d6.congr_of_eventuallyEq (f₁ := ψ)
            (by
              filter_upwards [isOpen_ball.mem_nhds ht] with s hs using
                (hr _ (hUV (hψU hs))).symm)).unique
        d1
    constructor
    · intro h5; rw [h5, one_mul, ← e2] at e1; exact mul_left_cancel₀ n2 e1
    · intro h5; rw [← h5, e2] at e1;
      exact
        mul_right_cancel₀ n1
          (e1.trans (one_mul _).symm)
            -- the derivative of `t² - ι(t)` at `a`
  have da :
    ∀ x y : ℂ,
      x ∈ ball (0 : ℂ) 1 →
        (∀ t, t ^ 2 - ι t = (t - x) * ((t - y) * u t)) →
          2 * x - deriv ι x = (x - y) * u x :=
    fun x y hx hxy =>
    by
    have d5 : HasDerivAt ι (deriv ι x) x :=
      (hιd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have d7 : HasDerivAt (fun t => t ^ 2 - ι t) (2 * x - deriv ι x) x :=
      (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℂ => t ^ 2) (2 * x) x).sub d5
    have du := (hu.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    have d8 := ((hasDerivAt_id x).sub_const x).mul (((hasDerivAt_id x).sub_const y).mul du)
    have d9 : HasDerivAt (fun t => t ^ 2 - ι t) _ x :=
      d8.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp only [Pi.mul_apply, id]; exact hxy t)
    rw [d7.unique d9]; simp
  have ea : a ^ 2 - ι a = 0 := by rw [hue]; simp
  have eb : b ^ 2 - ι b = 0 := by rw [hue]; simp
  refine
    ⟨ψ a, hψU ha, ψ b, hψU hb, (fx a ha).2 ea, (fx b hb).2 eb, fun z hz hgz => ?_,
      fun hab => ?_, fun hab => ?_⟩
  · rw [← h1.image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have h4 := (fx t ht).1 hgz
    rw [hue] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · left; rw [sub_eq_zero.1 h5]
    · right; rw [sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (hu0 t ht))]
  · have h4 := h1.inj ha hb hab
    refine (dr a ha ea).2 ?_
    have h5 := da a b ha hue
    rw [h4, sub_self, zero_mul] at h5
    rw [h4]; exact (sub_eq_zero.1 h5).symm
  · have h4 : a ≠ b := fun h5 => hab (by rw [h5])
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · have h6 := da a b ha hue
      rw [(dr a ha ea).1 h5, sub_self] at h6
      exact mul_ne_zero (sub_ne_zero.2 h4) (hu0 a ha) h6.symm
    · have h6 := da b a hb fun t => by rw [hue]; ring
      rw [(dr b hb eb).1 h5, sub_self] at h6
      exact mul_ne_zero (sub_ne_zero.2 h4.symm) (hu0 b hb) h6.symm

lemma QE.fix_mem {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (hz : z ∈ U) (h : g z = z) : z ∈ Kf g U :=
  fun n => by rw [Function.iterate_fixed h]; exact hz

/-! ## Symmetry, and `0` lies in the filled Julia set -/

section
variable {c : ℂ} {p : ℕ} {U V : Set ℂ}

lemma top_neg (hp : 0 < p) (h : TopQL c p U V) {z : ℂ} (hz : z ∈ U) : -z ∈ U := by
  have hU := h.1; have h0 : (0 : ℂ) ∈ U := h.2.2.2.2.2.2.2.2.1; have hm := h.2.2.2.2.2.2.1
  have hUc : IsPreconnected U := h.2.2.1.isPathConnected.isConnected.isPreconnected
  have hN : IsOpen {w : ℂ | -w ∈ U} := hU.preimage continuous_neg
  refine hUc.subset_of_closure_inter_subset hN ⟨0, h0, by simpa using h0⟩ ?_ hz
  rintro w ⟨hw, hwU⟩
  have h1 : -w ∈ closure U := by
    have := map_mem_closure (f := fun x : ℂ => -x) continuous_neg hw (t := U) fun x hx => hx
    exact this
  exact top_closed h h1 (by rw [Pseudo.f_iter_even c w hp]; exact hm hwU)

lemma top_pm (hp : 0 < p) (h : TopQL c p U V) {u v : ℂ} (hu : u ∈ U) (hv : v ∈ U)
    (he : (f c)^[p] u = (f c)^[p] v) : v = u ∨ v = -u :=
  by
  by_contra! hne
  have hm := h.2.2.2.2.2.2.1
  by_cases hu0 : u = 0
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    subst hu0; exact hne.1 (top_zero h hv he.symm)
  · exact
      top_three h (hm hu) hu (top_neg hp h hu) hv rfl (Pseudo.f_iter_even c u hp) he.symm
        (fun e => hu0 (self_eq_neg.1 e)) hne.1.symm hne.2.symm

lemma Kf_neg (hp : 0 < p) (h : TopQL c p U V) {z : ℂ} (hz : z ∈ Kf (f c)^[p] U) :
    -z ∈ Kf (f c)^[p] U := by
  intro n
  rcases n with _ | n
  · exact top_neg hp h (hz 0)
  · rw [Function.iterate_succ_apply, Pseudo.f_iter_even c z hp, ←
      Function.iterate_succ_apply];
    exact hz (n + 1)

/--
if the critical point escapes, a restriction has the critical value outside of its domain -/
lemma escape {g : ℂ → ℂ} (n : ℕ) :
    ∀ {E V : Set ℂ},
      QL g E V → g^[n + 1] 0 ∉ E → ∃ E' V', QL g E' V' ∧ Kf g E' = Kf g E ∧ g 0 ∉ E' :=
  by
  induction n with
  | zero => exact fun h h1 => ⟨_, _, h, rfl, h1⟩
  | succ n ih =>
    intro E V h h1
    by_cases h2 : g 0 ∈ E
    · obtain ⟨E', V', a1, a2, a3⟩ :=
        ih (h.pull h2) fun h3 => h1 (by rw [Function.iterate_succ_apply']; exact h3.2)
      exact ⟨E', V', a1, a2.trans Primitive.Kf_pull_eq, a3⟩
    · exact ⟨E, V, h, rfl, h2⟩

/-- **The critical point is in the filled Julia set** if this set is connected. -/
theorem zero_mem_Kf (hRM : Ident.RiemannMapping) (hp : 0 < p) (h : TopQL c p U V)
    (hK : IsConnected (Kf (f c)^[p] U)) : (0 : ℂ) ∈ Kf (f c)^[p] U :=
  by
  by_contra h0
  obtain ⟨n, hn⟩ : ∃ n, ((f c)^[p])^[n] 0 ∉ U := by by_contra! h1; exact h0 h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by
      rcases n with _ | n
      · exact absurd h.2.2.2.2.2.2.2.2.1 hn
      · omega⟩
  obtain ⟨E, W, hE, hKE, hv⟩ := escape m (ql_of_top hRM hp h) hn
  have hs := simply_unif hE.1.choose_spec.choose_spec.1
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hc, hcV⟩ := hE
  have hEo := isOpen_unif h1
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := h2.exists_inv
  have hEV : E ⊆ W := subset_closure.trans hcV
  obtain ⟨τ, hτ, hτ2⟩ :=
    Complex.exists_continuousOn_pow_eq hs hEo (hχ'.continuousOn.mono hEV)
      (by
        rintro ⟨z, hz, h4⟩
        refine hv ?_
        rw [← h2.zero, ← h4, hr' z (hEV hz)]; exact hz)
      two_ne_zero
  set F := (f c)^[p]
  set K := Kf F U
  have hKEs : ∀ z ∈ K, z ∈ E := fun z hz => Kf_subset (by rw [hKE]; exact hz)
  have hKF : ∀ z ∈ K, F z ∈ K := fun z hz => Kf_maps hz
  have hneg : ∀ z ∈ K, -z ∈ K := fun z hz => Kf_neg hp h hz
  have sq : ∀ z ∈ K, χ z ^ 2 = τ (F z) ^ 2 := fun z hz =>
    by
    have hzE := hKEs z hz
    rw [hτ2, ← hr z hzE, h3 _ (hm hzE), hl' _ (sq_mem_ball (hm hzE)), hr z hzE]
  have hτ0 : ∀ z ∈ K, τ (F z) ≠ 0 := fun z hz h4 =>
    by
    have h5 := sq z hz; rw [h4, zero_pow two_ne_zero] at h5
    have h6 : χ z = 0 := by simpa using h5
    have h7 := hr z (hKEs z hz); rw [h6, h1.zero] at h7
    exact h0 (h7 ▸ hz)
  have h9 :=
    hK.isPreconnected.eq_or_eq_neg_of_sq_eq (f := χ) (g := fun z => τ (F z))
      (hχ.continuousOn.mono hKEs)
      (hτ.comp (Pseudo.f_iter_diff c p).continuous.continuousOn fun z hz =>
        hKEs _ (hKF z hz))
      (fun z hz => sq z hz) (fun {z} hz => hτ0 z hz)
  obtain ⟨z, hz⟩ := hK.nonempty
  have e : F (-z) = F z := Pseudo.f_iter_even c z hp
  have himg : χ z = χ (-z) := by
    rcases h9 with h9 | h9
    · rw [h9 hz, h9 (hneg z hz)]; simp only [e]
    · rw [h9 hz, h9 (hneg z hz)]; simp only [Pi.neg_apply, e]
  have h8 : z = -z :=
    (hr z (hKEs z hz)).symm.trans ((congrArg ψ himg).trans (hr _ (hKEs _ (hneg z hz))))
  exact h0 (by rw [self_eq_neg.1 h8] at hz; exact hz)

end

end MLC.LitRen
