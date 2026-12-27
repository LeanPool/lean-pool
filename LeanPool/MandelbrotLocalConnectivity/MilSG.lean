/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QuadDiff
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.Koebe

/-!
# Transversality at a parabolic cycle of multiplier `1`

`transverse`: if `z` has the exact period `p` under `f_c`, with multiplier `1`, then `∂/∂c
f_c^p(z) ≠ 0` (Thurston, Douady-Hubbard; Epstein).

Proof. Let `b_k = f^k(z)`, `α_k = 1 / (f^k)'(z)`, `q = ∑_{k < p} α_k / (w - b_k)`. The
push-forward of the quadratic differential `q dw²` is `q - (∑ α_k) / (w - c)` (`push_qq`), and
`∂_c f_c^p(z) = ∑ α_k` (`dc_iter`). If this is `0`, `q` is invariant. Then `∑ α_k b_k = 0`, so
`q` is integrable on the plane (`integrable_qq`). As `|q| = |f_* q| ≤ f_* |q|` have the same
integral, there is equality almost everywhere, so `q(-w) / q(w) ≥ 0`. This quotient is analytic at
the pole `b_0` with the value `0`, so it is `0`, and `q = 0`, a contradiction.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex

namespace MLC.Trv
open MLC.Quad MLC.FinOrb

variable {c z : ℂ} {p : ℕ}

/-- the points of the orbit -/
def bb (c z : ℂ) (k : ℕ) : ℂ := (f c)^[k] z
/-- the residues -/
noncomputable def al (c z : ℂ) (k : ℕ) : ℂ := (∏ j ∈ Finset.range k, 2 * bb c z j)⁻¹
/-- the differential -/
noncomputable def qq (c z : ℂ) (p : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p, al c z k / (w - bb c z k)

/-- the derivative with respect to the parameter -/
noncomputable def dd (c z : ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => 2 * bb c z k * dd c z k + 1

lemma dc_iter (c z : ℂ) (k : ℕ) : HasDerivAt (fun x => (f x)^[k] z) (dd c z k) c := by
  induction k with
  | zero => exact hasDerivAt_const _ _
  | succ k ih =>
    have h := (ih.pow 2).add (hasDerivAt_id' c)
    refine
      (h.congr_deriv (by simp only [dd, bb]; push_cast; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)
    simp only [Function.iterate_succ_apply']; rfl

/-- the hypotheses: a cycle of multiplier `1` -/
structure Hy (c z : ℂ) (p : ℕ) : Prop where
  pos : 0 < p
  fix : bb c z p = z
  inj : ∀ i < p, ∀ j < p, bb c z i = bb c z j → i = j
  mult : ∏ j ∈ Finset.range p, 2 * bb c z j = 1

namespace Hy
variable (H : Hy c z p)
include H

lemma ne {k : ℕ} (hk : k < p) : bb c z k ≠ 0 := fun h => by
  have h1 := H.mult
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hk) (by rw [h, mul_zero])] at h1
  exact zero_ne_one h1

lemma prod_ne {k : ℕ} (hk : k ≤ p) : ∏ j ∈ Finset.range k, 2 * bb c z j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj =>
    mul_ne_zero two_ne_zero (H.ne (by have := Finset.mem_range.1 hj; omega))

lemma al_ne {k : ℕ} (hk : k ≤ p) : al c z k ≠ 0 := inv_ne_zero (H.prod_ne hk)

omit H in
lemma al_succ {k : ℕ} : al c z (k + 1) = al c z k / (2 * bb c z k) := by
  rw [al, al, Finset.prod_range_succ, mul_inv, div_eq_mul_inv]

lemma al_p : al c z p = al c z 0 := by rw [al, al, H.mult]; simp

lemma bb_p : bb c z p = bb c z 0 := H.fix

omit H in
/-- the sum over the next points -/
lemma shift (g : ℕ → ℂ) (hg : g p = g 0) :
    ∑ k ∈ Finset.range p, g (k + 1) = ∑ k ∈ Finset.range p, g k :=
  by
  have h1 := Finset.sum_range_succ g p
  rw [Finset.sum_range_succ', hg] at h1
  exact add_right_cancel h1

lemma dd_eq {k : ℕ} (hk : k ≤ p) :
    dd c z k =
      (∏ j ∈ Finset.range k, 2 * bb c z j) * ∑ j ∈ Finset.range k, al c z (j + 1) :=
  by
  induction k with
  | zero => simp [dd]
  | succ k ih =>
    have h1 := H.prod_ne hk
    rw [dd, ih (by omega), Finset.sum_range_succ, mul_add, al, mul_inv_cancel₀ h1,
      Finset.prod_range_succ]
    ring

lemma dd_p : dd c z p = ∑ k ∈ Finset.range p, al c z k := by
  rw [H.dd_eq le_rfl, H.mult, one_mul, shift _ H.al_p]

/-- **The push-forward** -/
lemma push_qq {x : ℂ} (hx : x ≠ c) (hxb : ∀ k < p, x ≠ bb c z k) :
    push c (qq c z p) x = qq c z p x - (∑ k ∈ Finset.range p, al c z k) / (x - c) :=
  by
  set w := rt c x with hw
  have hw2 : w ^ 2 = x - c := rt_sq c x
  have hw0 : w ≠ 0 := fun h => by
    rw [h] at hw2
    exact hx (sub_eq_zero.1 (by rw [← hw2]; ring))
  have e1 :
    push c (qq c z p) x =
      ∑ k ∈ Finset.range p,
        (al c z k / (w - bb c z k) / (2 * w) ^ 2 +
          al c z k / (-w - bb c z k) / (2 * -w) ^ 2) :=
    by rw [push, ← hw, qq, qq, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  have e2 :
    qq c z p x - (∑ k ∈ Finset.range p, al c z k) / (x - c) =
      ∑ k ∈ Finset.range p,
        (al c z (k + 1) / (x - bb c z (k + 1)) - al c z (k + 1) / (x - c)) :=
    by
    rw [shift (fun k => al c z k / (x - bb c z k) - al c z k / (x - c))
        (by simp only [H.al_p, H.bb_p]),
      Finset.sum_sub_distrib, Finset.sum_div, qq]
  rw [e1, e2]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hb := H.ne hk
  have hb' : bb c z (k + 1) = bb c z k ^ 2 + c := by rw [bb, Function.iterate_succ_apply']; rfl
  have hxk : x - bb c z (k + 1) ≠ 0 :=
    sub_ne_zero.2
      (by
        rcases (show k + 1 < p ∨ k + 1 = p by omega) with h | h
        · exact hxb _ h
        · rw [h, H.bb_p]; exact hxb _ H.pos)
  have h4 : x - bb c z (k + 1) = (w - bb c z k) * (w + bb c z k) := by
    rw [hb']
    linear_combination -hw2
  rw [h4] at hxk
  have h1 := left_ne_zero_of_mul hxk; have h2 := right_ne_zero_of_mul hxk
  have h5 : -w - bb c z k = -(w + bb c z k) := by ring
  rw [h4, al_succ, h5, ← hw2]
  field_simp
  ring

/-- the first moment is `0` -/
lemma moment (h0 : ∑ k ∈ Finset.range p, al c z k = 0) :
    ∑ k ∈ Finset.range p, al c z k * bb c z k = 0 :=
  by
  have h1 := shift (p := p) (fun k => al c z k * bb c z k) (by simp only [H.al_p, H.bb_p])
  have h2 := shift (al c z) H.al_p
  have h3 :
    ∑ k ∈ Finset.range p, al c z (k + 1) * bb c z (k + 1) =
      ∑ k ∈ Finset.range p, (1 / 2 * (al c z k * bb c z k) + c * al c z (k + 1)) :=
    by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have hb := H.ne hk
    have hb' : bb c z (k + 1) = bb c z k ^ 2 + c := by
      rw [bb, Function.iterate_succ_apply']; rfl
    rw [hb', al_succ]; field_simp
  rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h0] at h1
  linear_combination -2 * h1

omit H in
lemma measurable_qq : Measurable (qq c z p) := by unfold qq; fun_prop

/-- **The differential is integrable.** -/
lemma integrable_qq (h0 : ∑ k ∈ Finset.range p, al c z k = 0) :
    Integrable fun x => ‖qq c z p x‖ :=
  by
  have hm := H.moment h0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k < p, ‖bb c z k‖ ≤ B :=
    ⟨∑ k ∈ Finset.range p, ‖bb c z k‖, fun k hk =>
      Finset.single_le_sum (f := fun k => ‖bb c z k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 hk)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 H.pos)
  set R := 2 * B + 1 with hR
  set K := ∑ k ∈ Finset.range p, 2 * ‖al c z k‖ * ‖bb c z k‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set G : ℂ → ℝ := fun x =>
    ∑ k ∈ Finset.range p,
        ‖al c z k‖ * (ball (bb c z k) (2 * R)).indicator (fun x => 1 / ‖x - bb c z k‖) x +
      8 * K * (1 + ‖x‖) ^ (-3 : ℝ) with
    hG
  have hGi : Integrable G :=
    (integrable_finsetSum _ fun i _ => (integrable_inv_norm _ _).const_mul _).add
      ((integrable_one_add_norm (by simp; norm_num)).const_mul _)
  refine
    hGi.mono' measurable_qq.norm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_norm]
  have hx1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hind :
    ∀ k ∈ Finset.range p,
      0 ≤
        ‖al c z k‖ * (ball (bb c z k) (2 * R)).indicator (fun x => 1 / ‖x - bb c z k‖) x :=
    fun k _ => mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => by positivity) _)
  have h3 : (1 + ‖x‖) ^ (-3 : ℝ) = ((1 + ‖x‖) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx1.le, Real.rpow_natCast]
  rcases lt_or_ge ‖x‖ R with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by rw [h3]; positivity))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    rw [indicator_of_mem
        (mem_ball_iff_norm.2
          (by have := norm_sub_le x (bb c z k); have := hB k hk; linarith)),
      norm_div, mul_one_div]
  · refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg hind))
    have hx : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    have hd : ∀ k < p, ‖x‖ / 2 ≤ ‖x - bb c z k‖ := fun k hk => by
      have := norm_sub_norm_le x (bb c z k); have := hB k hk; linarith
    have e :
      qq c z p x =
        ∑ k ∈ Finset.range p, al c z k * bb c z k ^ 2 / (x ^ 2 * (x - bb c z k)) :=
      by
      have e1 :
        qq c z p x =
          qq c z p x - (∑ k ∈ Finset.range p, al c z k) / x -
            (∑ k ∈ Finset.range p, al c z k * bb c z k) / x ^ 2 :=
        by rw [h0, hm]; simp
      rw [e1, qq, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ←
        Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h4 : x - bb c z k ≠ 0 :=
        norm_pos_iff.1 (by have := hd k (Finset.mem_range.1 hk); linarith)
      field_simp; ring
    have h5 : ‖qq c z p x‖ ≤ K / ‖x‖ ^ 3 :=
      by
      rw [e, hK, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have h4 := hd k (Finset.mem_range.1 hk)
      have h6 : 0 < ‖x - bb c z k‖ := by linarith
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4
          (by positivity : 0 ≤ 2 * ‖al c z k‖ * ‖bb c z k‖ ^ 2 * ‖x‖ ^ 2)]
    refine h5.trans ?_
    rw [h3, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 := by gcongr; linarith
    calc
      K * (1 + ‖x‖) ^ 3 ≤ K * (2 * ‖x‖) ^ 3 := by gcongr
      _ = 8 * K * ‖x‖ ^ 3 := by ring

omit H in
lemma ae_good : ∀ᵐ x : ℂ, x ≠ c ∧ ∀ k < p, x ≠ bb c z k :=
  by
  filter_upwards [(countable_singleton c).ae_notMem volume,
    ((Finset.range p).image (bb c z)).finite_toSet.countable.ae_notMem volume] with x h1 h2
  exact
    ⟨h1, fun k hk e =>
      h2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, e.symm⟩))⟩

/-- the differential is invariant up to the triangle inequality, which is an equality -/
lemma ae_eq (h0 : ∑ k ∈ Finset.range p, al c z k = 0) :
    ∀ᵐ x : ℂ, pushR c (fun w => ‖qq c z p w‖) x = ‖qq c z p x‖ :=
  by
  have hi := H.integrable_qq h0
  obtain ⟨h1, h2⟩ :=
    integral_pushR (c := c) (g := fun w => ‖qq c z p w‖) (S := univ) MeasurableSet.univ
      (by simpa using hi)
  simp only [preimage_univ, Measure.restrict_univ, integrableOn_univ] at h1 h2
  have h3 : ∀ᵐ x : ℂ, 0 ≤ pushR c (fun w => ‖qq c z p w‖) x - ‖qq c z p x‖ :=
    by
    filter_upwards [ae_good (c := c) (z := z) (p := p)] with x hx
    have h4 := H.push_qq hx.1 hx.2
    rw [h0, zero_div, sub_zero] at h4
    rw [sub_nonneg]
    conv_lhs => rw [← h4]
    rw [push, pushR]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_div, norm_pow, le_refl]
  have h5 :=
    (integral_eq_zero_iff_of_nonneg_ae h3 (h1.sub hi)).1
      (by
        have := integral_sub h1 hi
        rw [this, h2, sub_self])
  filter_upwards [h5] with x hx using sub_eq_zero.1 hx

/-- `-b_0` is not on the cycle -/
lemma neg_ne {k : ℕ} (hk : k < p) : -bb c z 0 ≠ bb c z k := fun h => by
  have h1 : bb c z (0 + 1) = bb c z (k + 1) := by
    simp only [bb, Function.iterate_succ_apply'] at h ⊢
    simp only [f, ← h, neg_sq]
  have h2 : k = 0 := by
    by_contra h0
    rcases (show k + 1 < p ∨ k + 1 = p by omega) with h3 | h3
    · have := H.inj _ (by omega) _ h3 h1; omega
    · rw [h3, H.bb_p] at h1
      have := H.inj _ (by omega) _ H.pos h1; omega
  rw [h2] at h
  exact H.ne H.pos (self_eq_neg.1 h.symm)

omit H in
lemma term_an {a b x : ℂ} (h : x ≠ b) : AnalyticAt ℂ (fun w => a / (w - b)) x := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w - b) x := analyticAt_id.fun_sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun _ : ℂ => a) x := analyticAt_const
  exact h2.fun_div h1 (sub_ne_zero.2 h)

omit H in
lemma qq_an {x : ℂ} (hx : ∀ k < p, x ≠ bb c z k) : AnalyticAt ℂ (qq c z p) x := by
  unfold qq
  exact Finset.analyticAt_fun_sum _ fun k hk => term_an (hx k (Finset.mem_range.1 hk))

/-- the differential without the pole `b_0` -/
lemma split :
    ∃ r : ℂ → ℂ,
      AnalyticAt ℂ r (bb c z 0) ∧
        ∀ w, w ≠ bb c z 0 → (w - bb c z 0) * qq c z p w = al c z 0 + (w - bb c z 0) * r w :=
  by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := H.pos; omega⟩
  refine
    ⟨fun w => ∑ k ∈ Finset.range n, al c z (k + 1) / (w - bb c z (k + 1)), ?_, fun w hw =>
      ?_⟩
  · refine Finset.analyticAt_fun_sum _ fun k hk => term_an fun h => ?_
    have := H.inj 0 H.pos (k + 1) (by have := Finset.mem_range.1 hk; omega) h
    omega
  · have := sub_ne_zero.2 hw
    rw [qq, Finset.sum_range_succ']; field_simp; ring

/-- equality in the triangle inequality at the points near the pole -/
lemma tri (h0 : ∑ k ∈ Finset.range p, al c z k = 0) {w : ℂ} (hw : ∀ k < p, w ≠ bb c z k)
    (hw' : ∀ k < p, -w ≠ bb c z k) (hw0 : w ≠ 0) :
    ‖qq c z p w + qq c z p (-w)‖ = ‖qq c z p w‖ + ‖qq c z p (-w)‖ :=
  by
  by_contra hne
  have hlt : ‖qq c z p w + qq c z p (-w)‖ < ‖qq c z p w‖ + ‖qq c z p (-w)‖ :=
    lt_of_le_of_ne (norm_add_le _ _) hne
  have c1 : ContinuousAt (qq c z p) w := (qq_an hw).continuousAt
  have c2 : ContinuousAt (fun u => qq c z p (-u)) w :=
    ContinuousAt.comp (g := qq c z p) (f := fun u => -u) (qq_an hw').continuousAt
      continuousAt_neg
  have h1 :
    ∀ᶠ u in 𝓝 w, ‖qq c z p u + qq c z p (-u)‖ < ‖qq c z p u‖ + ‖qq c z p (-u)‖ ∧ u ≠ 0 :=
    ((c1.add c2).norm.eventually_lt (c1.norm.add c2.norm) hlt).and (isOpen_ne.mem_nhds hw0)
  have h2 : map (f c) (𝓝 w) = 𝓝 (f c w) :=
    (Quad.differentiable_f c).analyticAt w |>.hasStrictDerivAt.map_nhds_eq
      (by rw [(Quad.hasDerivAt_f c w).deriv]; exact mul_ne_zero two_ne_zero hw0)
  have h3 :
    ∀ᶠ x in 𝓝 (f c w),
      ∃ u,
        f c u = x ∧ ‖qq c z p u + qq c z p (-u)‖ < ‖qq c z p u‖ + ‖qq c z p (-u)‖ ∧ u ≠ 0 :=
    by rw [← h2]; exact eventually_map.2 (h1.mono fun u hu => ⟨u, rfl, hu⟩)
  obtain ⟨S, hS, hSo, hwS⟩ := _root_.mem_nhds_iff.1 h3
  obtain ⟨x, ⟨h6, h7, h8⟩, hxS⟩ :=
    (Measure.dense_of_ae
          ((H.ae_eq h0).and (ae_good (c := c) (z := z) (p := p)))).exists_mem_open
      hSo ⟨_, hwS⟩
  obtain ⟨u, hu, h4, h5⟩ := hS hxS
  have h9 := H.push_qq h7 h8
  rw [h0, zero_div, sub_zero, push_eq _ hu] at h9
  rw [pushR_eq _ hu, ← h9] at h6
  have hu2 : 0 < ‖2 * u‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero h5)
  have e1 :
    qq c z p u / (2 * u) ^ 2 + qq c z p (-u) / (2 * -u) ^ 2 =
      (qq c z p u + qq c z p (-u)) / (2 * u) ^ 2 :=
    by rw [add_div]; congr 2; ring
  rw [e1, mul_neg, norm_neg, norm_div, norm_pow, ← add_div,
    div_left_inj₀ (by positivity)] at h6
  exact h4.ne h6.symm

/-- **The sum of the residues is not `0`.** -/
theorem sum_ne : ∑ k ∈ Finset.range p, al c z k ≠ 0 := fun h0 => by
  set b := bb c z 0 with hb
  have hb0 : b ≠ 0 := H.ne H.pos
  obtain ⟨r, hr, hrq⟩ := H.split
  have hal : al c z 0 ≠ 0 := H.al_ne (Nat.zero_le _)
  set F : ℂ → ℂ := fun w => al c z 0 + (w - b) * r w with hF
  have hFa : AnalyticAt ℂ F b := analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hr)
  have hFb : F b = al c z 0 := by simp [hF]
  have hneg : AnalyticAt ℂ (fun w => qq c z p (-w)) b := AnalyticAt.comp (g := qq c z p) (f :=
      fun w => -w) (qq_an fun k hk => H.neg_ne hk) analyticAt_id.neg
  set g : ℂ → ℂ := fun w => (w - b) * qq c z p (-w) / F w with hg
  have hga : AnalyticAt ℂ g b := ((analyticAt_id.sub analyticAt_const).mul hneg).div hFa (by
      rw [hFb]; exact hal)
  have hgb : g b = 0 := by simp [hg]
  -- the other points of the cycle are away
  have hev : ∀ᶠ w in 𝓝 b, F w ≠ 0 ∧ w ≠ 0 ∧ (∀ k < p, -w ≠ bb c z k) ∧ ∀ k < p, k ≠ 0 → w ≠ bb c z
      k := by
    refine (hFa.continuousAt.eventually_ne (by rw [hFb]; exact hal)).and (Filter.Eventually.and
        (isOpen_ne.mem_nhds hb0) (Filter.Eventually.and ?_ ?_))
    · have := (Filter.eventually_all_finset (Finset.range p)).2 fun k hk => (continuousAt_neg (x
        := b)).eventually_ne (H.neg_ne (Finset.mem_range.1 hk))
      exact this.mono fun w hw k hk => hw k (Finset.mem_range.2 hk)
    · have := (Filter.eventually_all_finset ((Finset.range p).erase 0)).2 fun k hk =>
        (continuousAt_id (x := b)).eventually_ne (fun h => (Finset.mem_erase.1 hk).1 (H.inj 0
        H.pos k (Finset.mem_range.1 (Finset.mem_erase.1 hk).2) h).symm)
      exact this.mono fun w hw k hk hk0 => hw k (Finset.mem_erase.2 ⟨hk0, Finset.mem_range.2 hk⟩)
  -- the quotient is `≥ 0`
  have hpos : ∀ᶠ w in 𝓝 b, g w = ‖g w‖ := by
    filter_upwards [hev] with w ⟨h1, h2, h3, h4⟩
    rcases eq_or_ne w b with hwb | hwb
    · rw [hwb, hgb]; simp
    have hwk : ∀ k < p, w ≠ bb c z k := fun k hk => by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hwb
      · exact h4 k hk hk0
    have h5 : (w - b) * qq c z p w = F w := hrq w hwb
    have hwb' := sub_ne_zero.2 hwb
    have hq0 : qq c z p w ≠ 0 := fun h => h1 (by rw [← h5, h, mul_zero])
    have h6 : g w = qq c z p (-w) / qq c z p w := by simp only [hg]; rw [← h5]; field_simp
    have h7 := H.tri h0 hwk h3 h2
    have h8 : ‖1 + g w‖ = ‖(1 : ℂ)‖ + ‖g w‖ := by
      have e : 1 + g w = (qq c z p w + qq c z p (-w)) / qq c z p w := by rw [h6]; field_simp
      have h9 : 0 < ‖qq c z p w‖ := norm_pos_iff.2 hq0
      rw [e, h6, norm_div, norm_div, h7, norm_one]; field_simp
    have h9 := (sameRay_iff_norm_add.2 h8)
    have h10 := h9.norm_smul_eq
    simpa using h10
  -- so it is `0`
  have hzero : ∀ᶠ w in 𝓝 b, g w = 0 := by
    rcases hga.eventually_constant_or_nhds_le_map_nhds with h | h
    · rwa [hgb] at h
    · exfalso
      rw [hgb] at h
      have h1 : ∀ᶠ y in 𝓝 (0 : ℂ), y = ((‖y‖ : ℝ) : ℂ) := h (eventually_map.2 hpos)
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      have h3 := h2 (((-(ε / 2) : ℝ)) : ℂ) (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs,
          abs_neg, abs_of_pos (by positivity)]; linarith)
      have h4 : -(ε / 2) = ‖(((-(ε / 2) : ℝ)) : ℂ)‖ := by exact_mod_cast h3
      have := norm_nonneg (((-(ε / 2) : ℝ)) : ℂ)
      linarith
  have hq : ∀ᶠ w in 𝓝 b, qq c z p (-w) = 0 := by
    have h1 : ∀ᶠ w in 𝓝[≠] b, qq c z p (-w) = 0 := by
      filter_upwards [nhdsWithin_le_nhds hzero, nhdsWithin_le_nhds hev, self_mem_nhdsWithin]
          with w h1 h2 h3
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h3)
      · exact absurd h h2.1
    exact (hneg.frequently_zero_iff_eventually_zero).1 h1.frequently
  -- the identity theorem
  set U : Set ℂ := (((Finset.range p).image (bb c z) : Finset ℂ) : Set ℂ)ᶜ with hU
  have hUm : ∀ x, x ∈ U ↔ ∀ k < p, x ≠ bb c z k := fun x => by
    simp only [hU, mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range, not_exists,
        not_and]
    exact forall₂_congr fun k _ => ne_comm
  have hUc : IsPreconnected U := ((Finset.finite_toSet
        _).countable.isPathConnected_compl_of_one_lt_rank (by
        rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hz : EqOn (qq c z p) 0 U := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x hx => qq_an ((hUm
        x).1 hx)) hUc ((hUm (-b)).2 fun k hk => H.neg_ne hk) ?_
    have h1 : Tendsto (fun x : ℂ => -x) (𝓝 (-b)) (𝓝 b) :=
      by have := (continuous_neg (G := ℂ)).tendsto (-b); rwa [neg_neg] at this
    filter_upwards [h1.eventually hq] with x hx
    rwa [neg_neg] at hx
  have : (𝓝[≠] b).NeBot := inferInstance
  obtain ⟨w, ⟨h1, -, -, h4⟩, hwb⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {b}ᶜ))).exists
  refine h1 ?_
  rw [← show (w - b) * qq c z p w = F w from hrq w hwb, hz ((hUm w).2 fun k hk => ?_)]
  · simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · exact hwb
    · exact h4 k hk hk0

end Hy

/-- **Transversality** at a parabolic cycle of multiplier `1` -/
theorem transverse (D : IsCycle c p z 1) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun x => (f x)^[p] z) d c :=
  by
  have H : Hy c z p :=
    ⟨D.pos, D.fix, fun i hi j hj h =>
      (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := f c) (x := z)
            (by rw [D.per]; exact hi) (by rw [D.per]; exact hj)).1
        h,
      by have := D.mult; rw [(iter_deriv c z p).deriv] at this; exact this⟩
  exact ⟨_, by rw [H.dd_p]; exact H.sum_ne, dc_iter c z p⟩

end MLC.Trv
