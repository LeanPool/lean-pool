/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LcA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# Waves, E5, part B: the limit at a real point is unique

`Q` is bounded and holomorphic on the strip `S h`, and injective up to integer translations.

* **`lim_uniq`**: two curves that converge to the same real point, and along which `Q` converges,
  give the same limit. (The half circles around the point have infinite width, so some of them
  have short images.)
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Wr5
open MLC.Funnel MLC.Pw MLC.Surf MLC.CanonProof

/-- the length is at least the distance of two points -/
lemma seg_norm (c : Cv) {N : Set ℂ} (hN : ∀ r ∈ Ioo c.a c.b, c.γ r ∈ N) {s t : ℝ}
    (hs : s ∈ Ioo c.a c.b) (ht : t ∈ Ioo c.a c.b) :
    ENNReal.ofReal ‖c.γ t - c.γ s‖ ≤ c.len (N.indicator fun _ => 1) :=
  by
  wlog hst : s < t generalizing s t
  · rcases (not_lt.1 hst).eq_or_lt with e | h
    · rw [e]; simp
    · rw [norm_sub_rev]; exact this ht hs h
  set w := c.γ t - c.γ s with hw
  by_cases h0 : w = 0
  · rw [h0]; simp
  have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using h0
  have h1 : ‖I * (starRingEnd ℂ w) / ‖w‖‖ = 1 := by simp [h0]
  have h2 :
    ((I * (starRingEnd ℂ w) / ‖w‖) * c.γ t).im -
        ((I * (starRingEnd ℂ w) / ‖w‖) * c.γ s).im =
      ‖w‖ :=
    by
    rw [← sub_im, ← mul_sub, ← hw]
    have : I * (starRingEnd ℂ w) / ‖w‖ * w = (‖w‖ : ℂ) * I :=
      by
      have h3 : w * (starRingEnd ℂ w) = (‖w‖ : ℂ) ^ 2 := by
        rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
      field_simp; linear_combination h3
    rw [this]; simp
  have := Lc.seg c h1 hst hs ht fun r hr => hN r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  rwa [h2] at this

/-- the half circle: `s` = logarithm of the radius, `y` = angle -/
lemma circ (x r s y : ℝ) :
    (x - r * exp (-π * (s + y * I)) : ℂ) =
      x + ((r * Real.exp (-π * s) : ℝ) : ℂ) * exp (((π * (1 - y) : ℝ) : ℂ) * I) :=
  by
  have : exp (((π * (1 - y) : ℝ) : ℂ) * I) = -exp (-π * (y * I)) := by
    rw [show (((π * (1 - y) : ℝ) : ℂ) * I) = π * I + -π * (y * I) by push_cast; ring,
      exp_add, exp_pi_mul_I];
    ring
  rw [this, mul_add, exp_add]; push_cast; ring

/-- a point of the upper half plane on the circle of radius `R` about `x` -/
lemma circ_pt {x R : ℝ} {z : ℂ} (hz : 0 < z.im) (h : ‖z - x‖ = R) :
    ∃ y ∈ Ioo (0 : ℝ) 1, z = x + (R : ℂ) * exp (((π * (1 - y) : ℝ) : ℂ) * I) :=
  by
  have hπ := Real.pi_pos
  have him : 0 < (z - x).im := by simpa using hz
  have h1 : 0 < arg (z - x) :=
    by
    refine (arg_nonneg_iff.2 him.le).lt_of_ne fun h => ?_
    exact him.ne' (arg_eq_zero_iff.1 h.symm).2
  have h2 : arg (z - x) < π := (arg_le_pi _).lt_of_ne fun h => him.ne' (arg_eq_pi_iff.1 h).2
  refine
    ⟨1 - arg (z - x) / π,
      ⟨by rw [sub_pos, div_lt_one hπ]; exact h2, by have := div_pos h1 hπ; linarith⟩, ?_⟩
  rw [show π * (1 - (1 - arg (z - x) / π)) = arg (z - x) by field_simp; ring, ← h,
    norm_mul_exp_arg_mul_I];
  ring

theorem lim_uniq {Q : ℂ → ℂ} {p₁ p₂ : ℂ} {h B x a₁ b₁ a₂ b₂ : ℝ} (hh : 0 < h) (hd :
    DifferentiableOn ℂ Q (S h)) (hB : ∀ z ∈ S h, ‖Q z‖ ≤ B) (hi : ∀ z ∈ S h, ∀ w ∈ S h, Q z =
    Q w → ∃ n : ℤ, w = z + n)
    {k₁ k₂ : ℝ → ℂ} (h1 : a₁ < b₁) (h2 : a₂ < b₂) (c1 : ContinuousOn k₁ (Ioo a₁ b₁))
        (c2 : ContinuousOn k₂ (Ioo a₂ b₂)) (m1 : ∀ t ∈ Ioo a₁ b₁, k₁ t ∈ S h) (m2 : ∀ t ∈ Ioo a₂
        b₂, k₂ t ∈ S h)
    (x1 : Tendsto k₁ (𝓝[<] b₁) (𝓝 (x : ℂ))) (x2 : Tendsto k₂ (𝓝[<] b₂) (𝓝 (x : ℂ)))
        (q1 : Tendsto (fun t => Q (k₁ t)) (𝓝[<] b₁) (𝓝 p₁)) (q2 : Tendsto (fun t => Q (k₂ t))
        (𝓝[<] b₂) (𝓝 p₂)) : p₁ = p₂ := by
  by_contra hne
  have hπ := Real.pi_pos
  set η := ‖p₁ - p₂‖ / 3 with hη
  have hη0 : 0 < η := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) (by norm_num)
  -- each curve meets all small circles at points where `Q` is close to the limit
  have meet : ∀ {k : ℝ → ℂ} {a b : ℝ} {p : ℂ}, a < b → ContinuousOn k (Ioo a b) → (∀ t ∈ Ioo a b,
      k t ∈ S h) → Tendsto k (𝓝[<] b) (𝓝 (x : ℂ)) → Tendsto (fun t => Q (k t)) (𝓝[<] b) (𝓝 p) →
      ∃ r > 0, ∀ R ∈ Ioo 0 r, ∃ z ∈ S h, ‖z - x‖ = R ∧ ‖Q z - p‖ < η := fun {k a b p}
          hab kc km kx kq => by
    have e1 : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b ∧ ‖Q (k t) - p‖ < η := (show ∀ᶠ t in 𝓝[<] b,
        t ∈ Ioo a b from Ioo_mem_nhdsLT hab).and ((tendsto_iff_norm_sub_tendsto_zero.1
        kq).eventually_lt_const hη0)
    obtain ⟨t₀, ht₀, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).1 e1
    have hm : (t₀ + b) / 2 ∈ Ioo t₀ b := ⟨by linarith [show t₀ < b from ht₀], by linarith [show t₀
        < b from ht₀]⟩
    have hpos : 0 < ‖k ((t₀ + b) / 2) - x‖ := norm_pos_iff.2 fun e => by
      have := (km _ (h3 hm).1).1
      rw [sub_eq_zero.1 e, ofReal_im] at this; exact lt_irrefl _ this
    refine ⟨_, hpos, fun R hR => ?_⟩
    obtain ⟨s, h4, h5⟩ := (((tendsto_iff_norm_sub_tendsto_zero.1 kx).eventually_lt_const hR.1).and
        (show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo ((t₀ + b) / 2) b from Ioo_mem_nhdsLT hm.2)).exists
    have hsub : Icc ((t₀ + b) / 2) s ⊆ Ioo t₀ b := fun u hu => ⟨hm.1.trans_le hu.1,
        hu.2.trans_lt h5.2⟩
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc' h5.1.le (((kc.mono fun v hv => (h3 (hsub
        hv)).1).sub continuousOn_const).norm) (⟨h4.le, hR.2.le⟩ : R ∈ Icc _ _)
    exact ⟨k u, km _ (h3 (hsub hu)).1, e, (h3 (hsub hu)).2⟩
  obtain ⟨r₁, r1, M1⟩ := meet h1 c1 m1 x1 q1
  obtain ⟨r₂, r2, M2⟩ := meet h2 c2 m2 x2 q2
  obtain ⟨r, r0, r3, r4, r5, r6⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ h ∧ r ≤ 1 / 2 :=
    ⟨min (min r₁ r₂) (min h (1 / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the family of the half circles
  set e : ℂ → ℂ := fun ζ => x - r * exp (-π * ζ) with he
  have en : ∀ ζ : ℂ, 0 < ζ.re → ‖e ζ - x‖ < r := fun ζ hζ => by
    have : e ζ - x = -(r * exp (-π * ζ)) := by rw [he]; ring
    rw [this, norm_neg, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg r0.le]
    refine mul_lt_of_lt_one_right r0 (Real.exp_lt_one_iff.2 ?_)
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Left.neg_neg_iff]
    positivity
  have ei : ∀ ζ : ℂ, ζ.im ∈ Ioo 0 1 → 0 < (e ζ).im := fun ζ hζ => by
    have h3 := circ x r ζ.re ζ.im
    rw [re_add_im] at h3
    rw [he]; simp only []; rw [h3, add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ (by linarith [hζ.2]))
        (by nlinarith [hζ.1]))
  have eS : ∀ {W : ℝ}, ∀ ζ ∈ Bx W, e ζ ∈ S h := fun ζ hζ => ⟨ei ζ hζ.2, by
    have h3 := (abs_im_le_norm (e ζ - x)).trans_lt (en ζ hζ.1.1)
    rw [sub_im, ofReal_im, sub_zero] at h3
    exact ((le_abs_self _).trans_lt h3).trans_le r5⟩
  have eI : ∀ {W : ℝ}, InjOn (fun ζ => Q (e ζ)) (Bx W) := fun {W} ζ hζ ξ hξ hq => by
    obtain ⟨n, hn⟩ := hi _ (eS ζ hζ) _ (eS ξ hξ) hq
    have h3 : |(n : ℝ)| < 1 := by
      have : (n : ℂ) = (e ξ - x) - (e ζ - x) := by rw [hn]; ring
      have h4 : ‖(n : ℂ)‖ < 1 := by rw [this]; exact (norm_sub_le _ _).trans_lt (by
          linarith [en ζ hζ.1.1, en ξ hξ.1.1])
      simpa using h4
    have h4 : n = 0 := by rw [abs_lt] at h3; have a1 : (-1 : ℤ) < n := by exact_mod_cast h3.1
                          have a2 : n < (1 : ℤ) := by exact_mod_cast h3.2
                          omega
    have h5 : exp (-π * ζ) = exp (-π * ξ) := by
      rw [h4, Int.cast_zero, add_zero] at hn
      have : (r : ℂ) * exp (-π * ζ) = r * exp (-π * ξ) :=
        by simp only [he] at hn; linear_combination hn
      exact mul_left_cancel₀ (ofReal_ne_zero.2 r0.ne') this
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h5
    have h6 : ξ - ζ = 2 * m * I := by
      have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      exact mul_left_cancel₀ hπ' (by linear_combination hm)
    have h7 : ξ.im - ζ.im = 2 * m := by have := congrArg im h6; simpa using this
    have h8 : m = 0 := by
      have a1 : (-1 : ℝ) < m := by linarith [hζ.2.2, hξ.2.1]
      have a2 : (m : ℝ) < 1 := by linarith [hζ.2.1, hξ.2.2]
      have a1 : (-1 : ℤ) < m := by exact_mod_cast a1
      have a2 : m < (1 : ℤ) := by exact_mod_cast a2
      omega
    rw [h8, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at h6; exact h6.symm
  have eD : ∀ {W : ℝ}, DifferentiableOn ℂ (fun ζ => Q (e ζ)) (Bx W) := fun {W}
      => hd.comp (by rw [he]; fun_prop) fun ζ hζ => eS ζ hζ
  -- the metric
  set u : ℝ≥0∞ := (ENNReal.ofReal η)⁻¹ with hu
  have hη1 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη0).ne'
  have hA : u ^ 2 * volume (closedBall (0 : ℂ) B) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.2 hη1)) measure_closedBall_lt_top.ne
  have bound : ∀ W : ℝ, ENNReal.ofReal W ≤ u ^ 2 * volume (closedBall (0 : ℂ) B) := fun W => by
    have h3 := leaf_lower (W := W) eD eI (X := Ioo 0 W) Subset.rfl
    rw [Real.volume_Ioo, sub_zero] at h3
    refine h3.trans ((pw_le (ρ := (closedBall (0 : ℂ) B).indicator fun _ => u)
        ⟨measurable_const.indicator isClosed_closedBall.measurableSet, ?_⟩).trans (le_of_eq ?_))
    · rintro c ⟨s, hs, ca, cb, cl⟩
      have hR : r * Real.exp (-π * s) ∈ Ioo 0 r := ⟨by positivity, mul_lt_of_lt_one_right r0
          (Real.exp_lt_one_iff.2 (by nlinarith [hs.1]))⟩
      obtain ⟨z₁, z1, z2, z3⟩ := M1 _ ⟨hR.1, hR.2.trans_le r3⟩
      obtain ⟨z₂, w1, w2, w3⟩ := M2 _ ⟨hR.1, hR.2.trans_le r4⟩
      obtain ⟨y₁, hy₁, g1⟩ := circ_pt z1.1 z2
      obtain ⟨y₂, hy₂, g2⟩ := circ_pt w1.1 w2
      rw [← circ] at g1 g2
      have f1 : c.γ y₁ = Q z₁ := by rw [cl y₁ hy₁, g1]
      have f2 : c.γ y₂ = Q z₂ := by rw [cl y₂ hy₂, g2]
      have h4 := seg_norm c (N := closedBall 0 B) (fun y hy => by
        rw [ca, cb] at hy
        rw [cl y hy, mem_closedBall_zero_iff]
        exact hB _ (eS (W := W) _ ⟨by simpa using hs, by simpa using hy⟩)) (s := y₂) (t := y₁)
            (by rw [ca, cb]; exact hy₂) (by rw [ca, cb]; exact hy₁)
      rw [f1, f2] at h4
      have h5 : η ≤ ‖Q z₁ - Q z₂‖ := by
        have h6 : ‖p₁ - p₂‖ ≤ ‖Q z₁ - p₁‖ + ‖Q z₁ - Q z₂‖ + ‖Q z₂ - p₂‖ := by
          rw [show p₁ - p₂ = -(Q z₁ - p₁) + (Q z₁ - Q z₂) + (Q z₂ - p₂) by ring]
          exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (by rw
              [norm_neg])) _)
        have : ‖p₁ - p₂‖ = 3 * η := by rw [hη]; ring
        linarith
      have h7 : c.len ((closedBall (0 : ℂ) B).indicator fun _ => u) = u * c.len ((closedBall (0 :
          ℂ) B).indicator fun _ => 1) := by
        unfold Cv.len
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hη1)]
        refine lintegral_congr fun t => ?_
        by_cases hN : c.γ t ∈ closedBall (0 : ℂ) B <;> simp only [hN, indicator_of_mem,
            indicator_of_notMem, not_false_eq_true, one_mul, zero_mul, mul_zero, hu]
      rw [h7]
      calc (1 : ℝ≥0∞) = u * ENNReal.ofReal η := (ENNReal.inv_mul_cancel hη1
          ENNReal.ofReal_ne_top).symm
        _ ≤ _ := mul_le_mul_right ((ENNReal.ofReal_le_ofReal h5).trans h4) _
    · have h5 : ∀ z, ((closedBall (0 : ℂ) B).indicator (fun _ => u) z) ^ 2 = (closedBall (0 : ℂ)
        B).indicator (fun _ => u ^ 2) z := fun z => by
        by_cases hz : z ∈ closedBall (0 : ℂ) B
        · rw [indicator_of_mem hz, indicator_of_mem hz]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
      simp_rw [h5]
      rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
  have h3 := bound ((u ^ 2 * volume (closedBall (0 : ℂ) B)).toReal + 1)
  rw [← ENNReal.ofReal_toReal hA] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h3
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h4
  linarith

end MLC.Wr5
