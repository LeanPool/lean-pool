/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import LeanPool.LogConcaveMoments.Equality

/-! The sharp forward Hölder-type inequality for centered log-concave laws. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set Filter Topology

variable {f : ℝ → ℝ}

lemma chord {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ici 0) φ) (h0 : φ 0 = 0) {p q : ℝ} (hp : 0 < p)
    (hpq : p < q) :
    q * φ p ≤ p * φ q ∧ (q * φ p = p * φ q → ∀ s, 0 ≤ s → s ≤ q → q * φ s = s * φ q) := by
  have hq : 0 < q := hp.trans hpq
  -- convexity in cleared form
  have cv : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → x < z →
      (z - x) * φ y ≤ (z - y) * φ x + (y - x) * φ z := by
    intro x y z hx hxy hyz hxz
    have hd : 0 < z - x := sub_pos.2 hxz
    have := hφ.2 (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hxz.le))
      (show 0 ≤ (z - y) / (z - x) from div_nonneg (by linarith) hd.le)
      (show 0 ≤ (y - x) / (z - x) from div_nonneg (by linarith) hd.le) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (z - y) / (z - x) * x + (y - x) / (z - x) * z = y by field_simp; ring] at this
    calc _ ≤ (z - x) * ((z - y) / (z - x) * φ x + (y - x) / (z - x) * φ z) :=
          mul_le_mul_of_nonneg_left this hd.le
      _ = _ := by field_simp
  have up : ∀ s, 0 ≤ s → s ≤ q → q * φ s ≤ s * φ q := by
    intro s h1 h2
    have := cv 0 s q le_rfl h1 h2 hq
    rw [h0] at this; linarith
  refine ⟨up p hp.le hpq.le, fun he s h1 h2 => le_antisymm (up s h1 h2) ?_⟩
  rcases le_total s p with h | h
  · have k := cv s p q h1 h hpq.le (h.trans_lt hpq)
    have : (q - p) * (s * φ q) ≤ (q - p) * (q * φ s) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · have k := cv 0 p s le_rfl hp.le h (hp.trans_le h)
    rw [h0] at k
    have : p * (s * φ q) ≤ p * (q * φ s) := by nlinarith
    exact le_of_mul_le_mul_left this hp

/-- **Log-convexity of the normalized absolute moments.** If `f` is a log-concave probability
density with mean zero, then `s ↦ log ((1 + s) ∫ |x| ^ s f)` is convex on `[0, ∞)`. -/
theorem logConvex_moments (hf : IsLogConcave f) (h1 : ∫ x, f x = 1) (hm : ∫ x, x * f x = 0) :
    ConvexOn ℝ (Ici 0) fun s : ℝ => log ((1 + s) * ∫ x, |x| ^ s * f x) :=
  mom_logConvex hf (integrable_of_integral_eq_one h1) (by rw [h1]; exact one_pos) hm

/-- **Sharp forward comparison of absolute moments**, with the equality case. -/
theorem forward_holder (hf : IsLogConcave f) (h1 : ∫ x, f x = 1) (hm : ∫ x, x * f x = 0)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ x, |x| ^ p * f x) ^ (1 / p) / (∫ x, |x| ^ q * f x) ^ (1 / q) ≤
        (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ∧
      ((∫ x, |x| ^ p * f x) ^ (1 / p) / (∫ x, |x| ^ q * f x) ^ (1 / q) =
          (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ↔
        ∃ c > 0, f =ᵐ[volume] (Icc (-c) c).indicator fun _ => 1 / (2 * c)) := by
  have hi := integrable_of_integral_eq_one h1
  have pos : 0 < ∫ x, f x := by rw [h1]; exact one_pos
  have hq := hp.trans hpq
  have A := mom_pos hf hi pos hp.le
  have B := mom_pos hf hi pos hq.le
  have m0 : Mom f 0 = 1 := by simp [Mom, h1]
  obtain ⟨c1, c2⟩ := chord (mom_logConvex hf hi pos hm) (by simp [m0]) hp hpq
  have rp : ∀ s, 0 < s → ∫ x, |x| ^ s * f x = Mom f s / (s + 1) := by
    intro s hs; rw [Mom]; field_simp; ring
  set P := (p + 1) ^ (1 / p) with hP
  set Q := (q + 1) ^ (1 / q) with hQ
  have P0 : 0 < P := by positivity
  have Q0 : 0 < Q := by positivity
  set u := Mom f p ^ (1 / p) with hu
  set v := Mom f q ^ (1 / q) with hv
  have u0 : 0 < u := by positivity
  have v0 : 0 < v := by positivity
  have L : (∫ x, |x| ^ p * f x) ^ (1 / p) / (∫ x, |x| ^ q * f x) ^ (1 / q) = u / v * (Q / P) := by
    rw [rp p hp, rp q hq, div_rpow A.le (by positivity), div_rpow B.le (by positivity),
      ← hu, ← hv, ← hP, ← hQ]
    field_simp
  have lu : log u = log (Mom f p) / p := by rw [hu, log_rpow A]; ring
  have lv : log v = log (Mom f q) / q := by rw [hv, log_rpow B]; ring
  rw [L]
  have QP : 0 < Q / P := by positivity
  constructor
  · refine mul_le_of_le_one_left QP.le ((div_le_one v0).2 ?_)
    rw [← log_le_log_iff u0 v0, lu, lv, div_le_div_iff₀ hp hq]
    linarith
  · constructor
    · intro he
      have he' : u / v = 1 := by
        have : u / v * (Q / P) = 1 * (Q / P) := by rw [he, one_mul]
        exact mul_right_cancel₀ QP.ne' this
      have huv : log u = log v := by rw [(div_eq_one_iff_eq v0.ne').1 he']
      rw [lu, lv, div_eq_div_iff hp.ne' hq.ne'] at huv
      have aff := c2 (by linarith)
      refine ⟨v, v0, unif_of_mom hf hi hm v0 hq fun s h0 h2 => ?_⟩
      have := aff s h0 h2
      rw [← exp_log (mom_pos hf hi pos h0), rpow_def_of_pos v0, lv]
      congr 1
      field_simp
      linarith
    · rintro ⟨c, hc, he⟩
      have M : ∀ s, 0 ≤ s → Mom f s = c ^ s := by
        intro s hs
        rw [← mom_unif hc hs, Mom, Mom]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [he] with x hx
        rw [hx, unif]
      have e1 : u = c := by
        rw [hu, M p hp.le, ← rpow_mul hc.le, mul_one_div_cancel hp.ne', rpow_one]
      have e2 : v = c := by
        rw [hv, M q hq.le, ← rpow_mul hc.le, mul_one_div_cancel hq.ne', rpow_one]
      rw [e1, e2, div_self hc.ne', one_mul]

/-- The same comparison for a mean-zero random variable with a log-concave density. -/
theorem forward_holder_rv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) (hf : IsLogConcave f)
    (hlaw : μ.map X = volume.withDensity fun x => ENNReal.ofReal (f x)) (hm : ∫ ω, X ω ∂μ = 0)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤
        (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ∧
      ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) =
          (q + 1) ^ (1 / q) / (p + 1) ^ (1 / p) ↔
        ∃ c > 0, f =ᵐ[volume] (Icc (-c) c).indicator fun _ => 1 / (2 * c)) := by
  have mf := hf.measurable
  have tr : ∀ g : ℝ → ℝ, Measurable g → ∫ ω, g (X ω) ∂μ = ∫ x, g x * f x := by
    intro g hg
    rw [← integral_map hX hg.aestronglyMeasurable, hlaw,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul]; ring
  have h1 : ∫ x, f x = 1 := by
    have := tr (fun _ => 1) measurable_const
    simpa using this.symm
  rw [tr (fun x => x) measurable_id] at hm
  rw [tr (fun x => |x| ^ p) (by fun_prop), tr (fun x => |x| ^ q) (by fun_prop)]
  exact forward_holder hf h1 hm hp hpq

end LogConcaveMoments
