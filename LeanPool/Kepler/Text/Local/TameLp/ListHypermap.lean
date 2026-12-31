/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Crttxat, ListHypermap
module

public import LeanPool.Kepler.Text.Local.TameLp.Jgtdebu

/-!
# Arc Properties, `HRXEFDM`, and `CRTTXAT` Face-Size Bound

Self-contained real-analytic arc inequalities and the `CRTTXAT` face-cardinality
bound ported from Flyspeck `tame/arc_properties.hl`, `tame/HRXEFDM.hl`, and
`tame/CRTTXAT.hl`.
-/

@[expose] public section

/-! ### Section: `Crttxat` -/
section
namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan

/-! ## 1. Certified Taylor Cosine Bounds and `arcLen` Inequalities -/

private theorem nonneg_of_deriv_chain (f f₁ : ℝ → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (hstep : ∀ t : ℝ, HasDerivAt f (f₁ t) t)
    (hpos : ∀ t ∈ Set.Icc 0 X, 0 ≤ f₁ t) (hzero : f 0 = 0) :
    ∀ t ∈ Set.Icc 0 X, 0 ≤ f t := by
  have hdiff : Differentiable ℝ f := fun t => (hstep t).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 X) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 X) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht => by
        rw [(hstep t).deriv]; exact hpos t (Set.Ioo_subset_Icc_self (interior_Icc (a := (0:ℝ)) ▸
          ht))
  intro t ht
  have hv := hmono ⟨le_rfl, hX⟩ ht ht.1
  rwa [hzero] at hv

private theorem hasDerivAt_pow_div (n : ℕ) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1 : ℕ) * c)) (t ^ n / c) t := by
  have h := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℕ) * c)
  refine h.congr_deriv ?_
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.add_sub_cancel]; field_simp

private theorem taylor_cos_bounds (t : ℝ) (ht : 0 ≤ t) :
    (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t) ∧
    (Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) := by
  have d : ∀ (k : ℕ) (f d' : ℝ), f = (k + 1 : ℕ) * d' →
      ∀ s : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) / f) (s ^ k / d') s := fun k f d' h s =>
    h ▸ hasDerivAt_pow_div k d' s
  have h0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ 1 - Real.cos s := fun s _ => sub_nonneg.mpr (Real.cos_le_one s)
  have h1 := nonneg_of_deriv_chain (fun s => s - Real.sin s) (fun s => 1 - Real.cos s) ht
    (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)) h0 (by simp)
  have h2 := nonneg_of_deriv_chain (fun s => s ^ 2 / 2 - 1 + Real.cos s)
    (fun s => s - Real.sin s) ht
    (fun s => (((d 1 2 1 (by norm_num) s).sub (hasDerivAt_const s 1)).add
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h1 (by simp)
  have h3 := nonneg_of_deriv_chain (fun s => s ^ 3 / 6 - s + Real.sin s)
    (fun s => s ^ 2 / 2 - 1 + Real.cos s) ht
    (fun s => (((d 2 6 2 (by norm_num) s).sub (hasDerivAt_id s)).add
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h2 (by simp)
  have h4 := nonneg_of_deriv_chain (fun s => s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s)
    (fun s => s ^ 3 / 6 - s + Real.sin s) ht
    (fun s => ((((d 3 24 6 (by norm_num) s).sub (d 1 2 1 (by norm_num) s)).add
      (hasDerivAt_const s 1)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h3 (by simp)
  have h5 := nonneg_of_deriv_chain (fun s => s ^ 5 / 120 - s ^ 3 / 6 + s - Real.sin s)
    (fun s => s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s) ht
    (fun s => ((((d 4 120 24 (by norm_num) s).sub (d 2 6 2 (by norm_num) s)).add
      (hasDerivAt_id s)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h4 (by simp)
  have h6 := nonneg_of_deriv_chain
    (fun s => s ^ 6 / 720 - s ^ 4 / 24 + s ^ 2 / 2 - 1 + Real.cos s)
    (fun s => s ^ 5 / 120 - s ^ 3 / 6 + s - Real.sin s) ht
    (fun s => (((((d 5 720 120 (by norm_num) s).sub (d 3 24 6 (by norm_num) s)).add
      (d 1 2 1 (by norm_num) s)).sub (hasDerivAt_const s 1)).add
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h5 (by simp)
  have h7 := nonneg_of_deriv_chain
    (fun s => s ^ 7 / 5040 - s ^ 5 / 120 + s ^ 3 / 6 - s + Real.sin s)
    (fun s => s ^ 6 / 720 - s ^ 4 / 24 + s ^ 2 / 2 - 1 + Real.cos s) ht
    (fun s => (((((d 6 5040 720 (by norm_num) s).sub (d 4 120 24 (by norm_num) s)).add
      (d 2 6 2 (by norm_num) s)).sub (hasDerivAt_id s)).add
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h6 (by simp)
  have h8 := nonneg_of_deriv_chain
    (fun s => s ^ 8 / 40320 - s ^ 6 / 720 + s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s)
    (fun s => s ^ 7 / 5040 - s ^ 5 / 120 + s ^ 3 / 6 - s + Real.sin s) ht
    (fun s => ((((((d 7 40320 5040 (by norm_num) s).sub (d 5 720 120 (by norm_num) s)).add
      (d 3 24 6 (by norm_num) s)).sub (d 1 2 1 (by norm_num) s)).add
      (hasDerivAt_const s 1)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h7 (by simp)
  exact ⟨by linarith [h6 t ⟨ht, le_rfl⟩], by linarith [h8 t ⟨ht, le_rfl⟩]⟩

theorem taylor_cos_lo (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t * t / 2 + t * t * t * t / 24 - t * t * t * t * t * t / 720 ≤ Real.cos t := by
  have _ := ht1
  have h := (taylor_cos_bounds t ht).1
  linarith [show t * t = t ^ 2 by ring, show t * t * t * t = t ^ 4 by ring,
    show t * t * t * t * t * t = t ^ 6 by ring]

private noncomputable def arcLen (a b c : ℝ) : ℝ :=
  Real.arccos ((a * a + b * b - c * c) / (2 * a * b))

private theorem arcLen_sym (a b c : ℝ) : arcLen a b c = arcLen b a c := by
  unfold arcLen; congr 1; ring

private theorem arcLen_num_eqs :
    arcLen 2 2.52 2 = Real.arccos (63 / 100) ∧
      arcLen 2.52 2.52 2 = Real.arccos (2719 / 3969) := by
  unfold arcLen; constructor <;> congr 1 <;> norm_num

private theorem estimate0 : arcLen 2 2.52 2 - arcLen 2.52 2.52 2 ≥ 0.073 := by
  obtain ⟨e1, e2⟩ := arcLen_num_eqs
  have h1 : (2223 / 2500 : ℝ) ≤ Real.arccos (63 / 100) := by
    have ht := (taylor_cos_bounds (2223 / 2500) (by norm_num)).1
    have hnum : (63 / 100 : ℝ) ≤ Real.cos (2223 / 2500) := by norm_num at ht; linarith
    rw [← Real.arccos_cos (x := 2223 / 2500) (by norm_num) (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos hnum
  have h2 : Real.arccos (2719 / 3969) ≤ 4081 / 5000 := by
    have ht := (taylor_cos_bounds (4081 / 5000) (by norm_num)).2
    have hnum : Real.cos (4081 / 5000) ≤ 2719 / 3969 := by norm_num at ht; linarith
    rw [← Real.arccos_cos (x := 4081 / 5000) (by norm_num) (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos hnum
  rw [e1, e2]; linarith

private theorem arc_lemma5_num : arcLen 2.52 2.52 2 ≥ 0.816 := by
  have ht := (taylor_cos_bounds (102 / 125) (by norm_num)).1
  have hnum : (2719 / 3969 : ℝ) ≤ Real.cos (102 / 125) := by norm_num at ht; linarith
  rw [arcLen_num_eqs.2,
    show (0.816 : ℝ) = 102 / 125 by norm_num,
    ← Real.arccos_cos (x := 102 / 125) (by norm_num) (by linarith [Real.pi_gt_three])]
  exact Real.arccos_le_arccos hnum

private theorem arcV_eq_arcLen (v w : V3) : arcV 0 v w = arcLen ‖v‖ ‖w‖ (dist v w) := by
  rw [arcV, arcLen, dist_zero_right, dist_zero_right, dist_eq_norm]
  congr 1
  have hdot : (v ⬝ᵥ w) * 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2 := by
    have h1 := real_inner_self_eq_norm_sq v
    have h2 := real_inner_self_eq_norm_sq w
    have h3 := real_inner_self_eq_norm_sq (v - w)
    have h4 : inner ℝ v w = v ⬝ᵥ w := inner_eq_dot v w
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w] at h3
    linarith
  have hl : (v - (0 : V3)) ⬝ᵥ (w - (0 : V3)) = v ⬝ᵥ w := by
    rw [← inner_eq_dot, ← inner_eq_dot]; simp
  rw [hl]
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  · by_cases hw : ‖w‖ = 0
    · simp [norm_eq_zero.mp hw]
    · field_simp; linarith

private theorem arc_lemma1 {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    arcLen a b 2 ≤ arcLen a b c :=
  Real.arccos_le_arccos (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))

private noncomputable def arcPhi (b t : ℝ) : ℝ := (t * t + (b * b - 4)) / (2 * b * t)
private noncomputable def arcPhiD (b t : ℝ) : ℝ := (t * t - (b * b - 4)) / (2 * b * (t * t))

private theorem hasDerivAt_arcPhi (b t : ℝ) (hb : b ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x => arcPhi b x) (arcPhiD b t) t := by
  have h1 : HasDerivAt (fun x => x * x + (b * b - 4)) (2 * t) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).add (hasDerivAt_const t _)).congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun x => 2 * b * x) (2 * b) t :=
    ((hasDerivAt_const t (2 * b)).mul (hasDerivAt_id t)).congr_deriv (by simp)
  exact (h1.fun_div h2 (mul_ne_zero (mul_ne_zero two_ne_zero hb) ht)).congr_deriv (by
    unfold arcPhiD; field_simp; ring)

private theorem arcPhi_mem_Ioo {b t : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52) (ht : 2 ≤ t) (ht' : t ≤ 2.52)
  :
    arcPhi b t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold arcPhi
  exact ⟨div_pos (by nlinarith) (by nlinarith),
    (div_lt_one (by nlinarith)).mpr (by nlinarith)⟩

private theorem hasDerivAt_arcLen_x (b t : ℝ) (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (ht : 2 ≤ t) (ht' : t ≤ 2.52) :
    HasDerivAt (fun x => arcLen x b 2)
      (-(arcPhiD b t) / Real.sqrt (1 - arcPhi b t * arcPhi b t)) t := by
  have hmem := arcPhi_mem_Ioo hb hb' ht ht'
  have hc := (Real.hasDerivAt_arccos (by linarith [hmem.1]) hmem.2.ne).comp t
    (hasDerivAt_arcPhi b t (by linarith) (by linarith))
  have hfe : (fun x => arcLen x b 2) = (fun x => Real.arccos (arcPhi b x)) := by
    funext x; unfold arcLen arcPhi; congr 1; ring
  rw [hfe]
  exact hc.congr_deriv (by rw [sq]; ring)

private theorem lmfun_nonneg (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun; split_ifs with hh
  · exact div_nonneg (sub_nonneg.mpr hh) (by norm_num [h0])
  · exact le_rfl

private theorem lmfun_le_one_of_one_le {h : ℝ} (hh : 1 ≤ h) : lmfun h ≤ 1 := by
  unfold lmfun; split_ifs
  · exact (div_le_one (by norm_num [h0])).mpr (by linarith)
  · norm_num

private theorem arc_lemma3 {x b : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 2.52)
    (hb : 2 ≤ b) (hb' : b ≤ 2.52) :
    arcLen 2.52 b 2 + lmfun (x / 2) * (arcLen 2 b 2 - arcLen 2.52 b 2) ≤ arcLen x b 2 := by
  have hlm : lmfun (x / 2) = (2.52 - x) / 0.52 := by
    have hxs : x / 2 ≤ h0 := by norm_num [h0]; linarith
    simp only [lmfun, hxs, ite_true]
    rw [show h0 = 1.26 from rfl]; ring
  rw [hlm]
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · norm_num
  rcases eq_or_lt_of_le hx' with rfl | hx_lt
  · norm_num
  let f : ℝ → ℝ := fun u => arcLen u b 2
  let f' : ℝ → ℝ := fun u => -(arcPhiD b u) / Real.sqrt (1 - arcPhi b u * arcPhi b u)
  have hf : ∀ u ∈ Set.Icc (2 : ℝ) 2.52, HasDerivAt f (f' u) u :=
    fun u hu => hasDerivAt_arcLen_x b u hb hb' hu.1 hu.2
  have hcont : ContinuousOn f (Set.Icc 2 2.52) :=
    fun u hu => (hf u hu).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hx_gt
    (hcont.mono (Set.Icc_subset_Icc_right hx'))
    (fun u hu => hf u ⟨hu.1.le, hu.2.le.trans hx'⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hx_lt
    (hcont.mono (Set.Icc_subset_Icc_left hx))
    (fun u hu => hf u ⟨hx.trans hu.1.le, hu.2.le⟩)
  have hc1_mem : c₁ ∈ Set.Icc (2 : ℝ) 2.52 := ⟨hc₁.1.le, hc₁.2.le.trans hx'⟩
  have hc2_mem : c₂ ∈ Set.Icc (2 : ℝ) 2.52 := ⟨hx.trans hc₂.1.le, hc₂.2.le⟩
  have hc12 : c₁ ≤ c₂ := hc₁.2.le.trans hc₂.1.le
  have hb0 : 0 < b := by linarith
  have hc10 : 0 < c₁ := by linarith [hc1_mem.1]
  have hc20 : 0 < c₂ := by linarith [hc2_mem.1]
  have hD_pos : 0 < arcPhiD b c₁ := div_pos (by nlinarith only [hc1_mem.1, hb, hb']) (by positivity)
  have hD_le : arcPhiD b c₁ ≤ arcPhiD b c₂ := by
    unfold arcPhiD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (c₂ * c₂ - (b * b - 4)) * (2 * b * (c₁ * c₁)) -
        (c₁ * c₁ - (b * b - 4)) * (2 * b * (c₂ * c₂)) =
        2 * b * (b * b - 4) * (c₂ - c₁) * (c₂ + c₁) := by ring
    have hnn : 0 ≤ 2 * b * (b * b - 4) * (c₂ - c₁) * (c₂ + c₁) := by
      have : 0 ≤ b * b - 4 := by nlinarith only [hb]
      have : 0 ≤ c₂ - c₁ := by linarith
      positivity
    linarith
  have hφ_le : arcPhi b c₁ ≤ arcPhi b c₂ := by
    unfold arcPhi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (c₂ * c₂ + (b * b - 4)) * (2 * b * c₁) -
        (c₁ * c₁ + (b * b - 4)) * (2 * b * c₂) =
        2 * b * (c₂ - c₁) * (c₁ * c₂ - (b * b - 4)) := by ring
    have hnn : 0 ≤ 2 * b * (c₂ - c₁) * (c₁ * c₂ - (b * b - 4)) := by
      have : 0 ≤ c₂ - c₁ := by linarith
      have : 0 ≤ c₁ * c₂ - (b * b - 4) := by nlinarith only [hc1_mem.1, hc2_mem.1, hb, hb']
      positivity
    linarith
  have hm₁ := arcPhi_mem_Ioo hb hb' hc1_mem.1 hc1_mem.2
  have hm₂ := arcPhi_mem_Ioo hb hb' hc2_mem.1 hc2_mem.2
  have hs₂_pos : 0 < Real.sqrt (1 - arcPhi b c₂ * arcPhi b c₂) :=
    Real.sqrt_pos.mpr (by nlinarith only [hm₂.1, hm₂.2])
  have hs_le : Real.sqrt (1 - arcPhi b c₂ * arcPhi b c₂) ≤
      Real.sqrt (1 - arcPhi b c₁ * arcPhi b c₁) :=
    Real.sqrt_le_sqrt (by nlinarith only [hm₁.1, hm₂.1, hφ_le])
  have hf'_anti : f' c₂ ≤ f' c₁ := by
    simp only [f', neg_div]
    exact neg_le_neg (div_le_div₀ (hD_pos.le.trans hD_le) hD_le hs₂_pos hs_le)
  rw [hslope₁, hslope₂, div_le_div_iff₀ (by linarith) (by linarith)] at hf'_anti
  change f 2.52 + (2.52 - x) / 0.52 * (f 2 - f 2.52) ≤ f x
  have hlin : 0.52 * (f 2.52 + (2.52 - x) / 0.52 * (f 2 - f 2.52) - f x) =
      (f 2.52 - f x) * (x - 2) - (f x - f 2) * (2.52 - x) := by ring
  linarith

private theorem arc_lemma4 {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 2.52) :
    0.073 ≤ arcLen 2 x 2 - arcLen 2.52 x 2 := by
  have hmono : MonotoneOn (fun t => arcLen t 2.52 2 - arcLen t 2 2) (Set.Icc 2 2.52) := by
    have hd : ∀ t ∈ Set.Icc (2 : ℝ) 2.52,
        HasDerivAt (fun u => arcLen u 2.52 2 - arcLen u 2 2)
          (-(arcPhiD 2.52 t) / Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t)
            - -(arcPhiD 2 t) / Real.sqrt (1 - arcPhi 2 t * arcPhi 2 t)) t := fun t ht =>
      (hasDerivAt_arcLen_x 2.52 t (by norm_num) (by norm_num) ht.1 ht.2).sub
        (hasDerivAt_arcLen_x 2 t (by norm_num) (by norm_num) ht.1 ht.2)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 2.52)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Set.Ioo_subset_Icc_self (interior_Icc (a := (2:ℝ)) ▸
        ht))).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    obtain ⟨ht2, ht2'⟩ := Set.Ioo_subset_Icc_self (interior_Icc (a := (2:ℝ)) ▸ ht)
    have ht0 : t ≠ 0 := by linarith
    rw [(hd t ⟨ht2, ht2'⟩).deriv,
      show arcPhiD 2 t = 1 / 4 by unfold arcPhiD; field_simp; ring,
      show arcPhi 2 t = t / 4 by unfold arcPhi; field_simp; ring]
    simp only [neg_div]
    have hD1le : arcPhiD 2.52 t ≤ 13 / 100 := by
      unfold arcPhiD; rw [div_le_iff₀ (by positivity)]; nlinarith only [ht2, ht2']
    have hphi34 : arcPhi 2.52 t ≤ 3 / 4 := by
      unfold arcPhi; rw [div_le_iff₀ (by positivity)]; nlinarith only [ht2, ht2']
    have hphi0 : 0 < arcPhi 2.52 t := (arcPhi_mem_Ioo (by norm_num) (by norm_num) ht2 ht2').1
    have hs12 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t) :=
      (Real.le_sqrt (by norm_num) (by nlinarith only [hphi0, hphi34])).mpr
        (by nlinarith only [hphi0, hphi34])
    have hu : arcPhiD 2.52 t / Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t) ≤ 13 / 50 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hs2_pos : 0 < Real.sqrt (1 - (t / 4) * (t / 4)) :=
      Real.sqrt_pos.mpr (by nlinarith only [ht2, ht2'])
    have hq28 : Real.sqrt (1 - (t / 4) * (t / 4)) ≤ 25 / 28 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith only [ht2, ht2'])
    have hv : (7 : ℝ) / 25 ≤ 1 / 4 / Real.sqrt (1 - (t / 4) * (t / 4)) :=
      (le_div_iff₀ hs2_pos).mpr (by linarith)
    linarith
  have hFge := hmono ⟨hx, hx'⟩ ⟨by norm_num, le_rfl⟩ hx'
  rw [arcLen_sym 2 x 2, arcLen_sym 2.52 x 2]
  linarith [arcLen_sym 2 2.52 2 ▸ estimate0]

/-! ## 2. `HRXEFDM` / `CRTTXAT` Support and Capstone -/

theorem two_le_norm_of_mem_ballAnnulus {v : V3} (hv : v ∈ ballAnnulus) : 2 ≤ ‖v‖ := by
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right] at hv
  exact le_of_not_gt hv.2

private theorem setSum_mono_pt {α : Type*} {s : Set α} {g h : α → ℝ}
    (hs : s.Finite) (hle : ∀ y ∈ s, g y ≤ h y) : setSum s g ≤ setSum s h := by
  simp only [setSum, hs, dite_true]
  exact Finset.sum_le_sum fun y hy => hle y (hs.mem_toFinset.mp hy)

private theorem setSum_image_injOn {α β : Type*} {s : Set α} (hs : s.Finite)
    {φ : α → β} (hφ : Set.InjOn φ s) (g : β → ℝ) :
    setSum (φ '' s) g = setSum s (fun x => g (φ x)) := by
  have hfin : (φ '' s).Finite := hs.image φ
  simp only [setSum, hfin, hs, dite_true]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro x hx; exact hfin.mem_toFinset.mpr ⟨x, hs.mem_toFinset.mp hx, rfl⟩
  · intro x hx y hy h; exact hφ (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) h
  · intro y hy; obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hy; exact ⟨x, hs.mem_toFinset.mpr hx,
    rfl⟩

private theorem face_sum_snd_eq_fst {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) (g : V3 → ℝ) :
    setSum ((hypermapOfFanTl V E hfan).face x) (fun d => g d.2) =
      setSum ((hypermapOfFanTl V E hfan).face x) (fun d => g d.1) := by
  set H := hypermapOfFanTl V E hfan
  have hffe : (H.face x).Finite := H.face_finite x
  have hfw : ∀ y ∈ H.face x, H.faceMap y ∈ H.face x := by
    rintro y ⟨n, rfl⟩
    exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  simp only [setSum, hffe, dite_true]
  refine Finset.sum_bij (fun y _ => H.faceMap y)
    (fun y hy => hffe.mem_toFinset.mpr (hfw y (hffe.mem_toFinset.mp hy)))
    (fun _ _ _ _ h => H.faceMap.injective h) ?_ fun y hy => ?_
  · intro z hz
    have himg : hffe.toFinset.image (fun d => H.faceMap d) = hffe.toFinset :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun y hy => hffe.mem_toFinset.mpr (hfw y (hffe.mem_toFinset.mp
          hy)))
        (by rw [Finset.card_image_of_injOn fun _ _ _ _ h => H.faceMap.injective h])
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp (himg.symm ▸ hz)
    exact ⟨y, hy, hyz⟩
  · have hd : y ∈ dart1OfFan V E := dartsTl_coe ▸ H.face_subset_darts hx (hffe.mem_toFinset.mp hy)
    change g y.2 = g (H.faceMap y).1
    rw [faceMapTl_apply hd]; rfl

private theorem face_fst_injOn {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hsimple : (hypermapOfFanTl V E hfan).Simple) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    Set.InjOn (Prod.fst : V3 × V3 → V3) ((hypermapOfFanTl V E hfan).face x) := by
  set H := hypermapOfFanTl V E hfan
  intro y hy z hz heq
  have hface_eq : H.face y = H.face x := orbitMap_eq_of_mem H.faceMap_permutes hy
  have hyd : y ∈ dart1OfFan V E := dartsTl_mem (H.face_subset_darts hx hy)
  have hzd : z ∈ dart1OfFan V E := dartsTl_mem (H.face_subset_darts hx hz)
  have hznode : z ∈ H.node y := by
    rw [nodeTl_eq_image hfan hyd]
    exact ⟨z.2, ⟨heq ▸ hzd, (FAN_in_setOfEdge 0 V E z.1 z.2 hfan hzd).2.1⟩, Prod.ext heq rfl⟩
  have hmem : z ∈ H.node y ∩ H.face y := ⟨hznode, hface_eq.symm ▸ hz⟩
  rw [hsimple y (H.face_subset_darts hx hy)] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

theorem CRTTXAT_lemma1 (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hsimple : (hypermapOfFanTl V E hfan).Simple) (hc : Contravening V)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet)
    (hff : f.Finite) :
    12 + (f.ncard : ℝ) - (V.ncard : ℝ) ≤ setSum f (fun x => lmfun (hDartP2 x)) := by
  have _ := hff
  set H := hypermapOfFanTl V E hfan
  have hVfin : V.Finite := hfan.2.2.1.1
  obtain ⟨x, hx, hfx⟩ := hf
  rw [← hfx]
  have hffe : (H.face x).Finite := H.face_finite x
  have hAj : Set.InjOn Prod.fst (H.face x) := face_fst_injOn hfan hsimple hx
  have hsubA : Prod.fst '' H.face x ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact (FAN_in_setOfEdge 0 V E y.1 y.2 hfan (dartsTl_mem (H.face_subset_darts hx hy))).1
  have hAfin : (Prod.fst '' H.face x).Finite := hffe.image Prod.fst
  have hVAdiff : (V \ Prod.fst '' H.face x).Finite := hVfin.sdiff
  have hkey : setSum (H.face x) (fun y => lmfun (hDartP2 y)) =
      setSum (Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) :=
    (setSum_image_injOn hffe hAj (fun v : V3 => lmfun (‖v‖ / 2))).symm
  have hscript : scriptL V = setSum V (fun v : V3 => lmfun (‖v‖ / 2)) := by
    simp only [scriptL, setSum, hVfin, dite_true]
  have hsplit : setSum V (fun v : V3 => lmfun (‖v‖ / 2)) =
      setSum (Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) +
        setSum (V \ Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) := by
    rw [← setSum_union_disjoint disjoint_sdiff_self_right hAfin hVAdiff,
      Set.union_sdiff_cancel hsubA]
  have hbd : setSum (V \ Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) ≤
      ((V \ Prod.fst '' H.face x).ncard : ℝ) * 1 :=
    setSum_le_of_le hVAdiff fun v hv =>
      lmfun_le_one_of_one_le (by linarith [two_le_norm_of_mem_ballAnnulus (hc.2.1 hv.1)])
  have hnc' : ((V \ Prod.fst '' H.face x).ncard : ℝ) + ((Prod.fst '' H.face x).ncard : ℝ) =
      (V.ncard : ℝ) := by
    rw [← Nat.cast_add, Set.ncard_sdiff_add_ncard_of_subset hsubA hVfin]
  have hcardA : (Prod.fst '' H.face x).ncard = (H.face x).ncard := Set.InjOn.ncard_image hAj
  change 12 + ((H.face x).ncard : ℝ) - (V.ncard : ℝ) ≤ setSum (H.face x) (fun y => lmfun (hDartP2
    y))
  rw [← hcardA]
  linarith [hc.2.2.1]

theorem CRTTXAT
    (hsimple : ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Contravening V → (hypermapOfFanTl V (ESTD V) hfan).Simple)
    (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hpb : PerimeterBound V (ESTD V) hfan) :
    Tame9a (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan
  have hnb : ∀ v ∈ V, 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := fun v hv => by
    have hba := hc.2.1 hv
    have hle : ‖v‖ ≤ 2 * h0 := by simpa [ballAnnulus] using hba.1
    exact ⟨two_le_norm_of_mem_ballAnnulus hba, by norm_num [h0] at hle; linarith⟩
  intro x hx
  have hxd : x ∈ dart1OfFan V (ESTD V) := dartsTl_mem hx
  refine ⟨CARD_FACE_GE_3_TL hfan hxd
    (fun v hv => SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hc.2.2.2.2.2.1 v hv)), ?_⟩
  set f := H.face x
  have hffe : f.Finite := H.face_finite x
  have hbd : ∀ d ∈ f, 2 ≤ ‖d.1‖ ∧ ‖d.1‖ ≤ 2.52 ∧ 2 ≤ ‖d.2‖ ∧ ‖d.2‖ ≤ 2.52 ∧ 2 ≤ dist d.1 d.2 := by
    intro d hd
    have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem (H.face_subset_darts hx hd)
    have hV := FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan hd1
    exact ⟨(hnb d.1 hV.1).1, (hnb d.1 hV.1).2, (hnb d.2 hV.2.1).1, (hnb d.2 hV.2.1).2,
      Packing.dist_ge_two hc.1 hV.1 hV.2.1 (edge_ne_of_fan hfan hd1)⟩
  have hfset : f ∈ H.faceSet := ⟨x, hx, rfl⟩
  have hbase := CRTTXAT_lemma1 V (ESTD V) hfan (hsimple V hfan hc) hc hfset hffe
  have hlm2 : 12 + (f.ncard : ℝ) - (V.ncard : ℝ) ≤ setSum f (fun d => lmfun (‖d.2‖ / 2)) := by
    rw [face_sum_snd_eq_fst hfan hx (fun v => lmfun (‖v‖ / 2))]; exact hbase
  have hchain : setSum f (fun d => arcLen 2.52 ‖d.2‖ 2 +
      lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) ≤ 2 * Real.pi := by
    calc _ ≤ setSum f (fun d => arcLen ‖d.1‖ ‖d.2‖ 2) :=
            setSum_mono_pt hffe fun d hd =>
              arc_lemma3 (hbd d hd).1 (hbd d hd).2.1 (hbd d hd).2.2.1 (hbd d hd).2.2.2.1
      _ ≤ setSum f (fun d => arcLen ‖d.1‖ ‖d.2‖ (dist d.1 d.2)) :=
            setSum_mono_pt hffe fun d hd =>
              arc_lemma1 (hbd d hd).1 (hbd d hd).2.2.1 (hbd d hd).2.2.2.2
      _ = setSum f (fun d => arcV 0 d.1 d.2) :=
            wk_setSum_congr fun d _ => (arcV_eq_arcLen d.1 d.2).symm
      _ ≤ 2 * Real.pi := hpb f hfset
  have hs1s2 : setSum f (fun d => arcLen 2.52 2.52 2 +
      lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) ≤
      setSum f (fun d => arcLen 2.52 ‖d.2‖ 2) :=
    setSum_mono_pt hffe fun d hd => by
      have h3 := arc_lemma3 (x := ‖d.2‖) (b := 2.52) (hbd d hd).2.2.1 (hbd d hd).2.2.2.1
        (by norm_num) (by norm_num)
      rw [arcLen_sym ‖d.2‖ 2.52 2, arcLen_sym 2 2.52 2] at h3; linarith
  have hsplit : setSum f (fun d => arcLen 2.52 ‖d.2‖ 2) +
      setSum f (fun d => lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) =
      setSum f (fun d => arcLen 2.52 ‖d.2‖ 2 +
        lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) := by
    simp only [setSum, hffe, dite_true, Finset.sum_add_distrib]
  have hs3lo : (12 + (f.ncard : ℝ) - (V.ncard : ℝ)) * 0.073 ≤
      setSum f (fun d => lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) := by
    calc _ ≤ setSum f (fun d => lmfun (‖d.1‖ / 2)) * 0.073 :=
            mul_le_mul_of_nonneg_right hbase (by norm_num)
      _ ≤ _ := by
            simp only [setSum, hffe, dite_true, Finset.sum_mul]
            exact Finset.sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_left
                (arc_lemma4 (hbd d (hffe.mem_toFinset.mp hd)).2.2.1
                  (hbd d (hffe.mem_toFinset.mp hd)).2.2.2.1) (lmfun_nonneg _)
  have hs1lo : (f.ncard : ℝ) * arcLen 2.52 2.52 2 +
      (12 + (f.ncard : ℝ) - (V.ncard : ℝ)) * 0.073 ≤
      setSum f (fun d => arcLen 2.52 2.52 2 +
        lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) := by
    have hpt452 : 0.073 ≤ arcLen 2.52 2 2 - arcLen 2.52 2.52 2 := by
      have h := arc_lemma4 (x := (2.52 : ℝ)) (by norm_num) (by norm_num)
      rwa [arcLen_sym 2 2.52 2] at h
    have hrew : setSum f (fun d => arcLen 2.52 2.52 2 +
        lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) =
        (f.ncard : ℝ) * arcLen 2.52 2.52 2 +
          setSum f (fun d => lmfun (‖d.2‖ / 2)) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2) := by
      simp only [setSum, hffe, dite_true, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card f hffe, Finset.sum_mul]
    have hw0 : 0 ≤ setSum f (fun d => lmfun (‖d.2‖ / 2)) := by
      simp only [setSum, hffe, dite_true]; exact Finset.sum_nonneg fun _ _ => lmfun_nonneg _
    rw [hrew]
    linarith [mul_le_mul_of_nonneg_right hlm2 (show (0 : ℝ) ≤ 0.073 by norm_num),
      mul_le_mul_of_nonneg_left hpt452 hw0]
  have hcardV : (V.ncard : ℝ) ≤ 15 := by
    rcases hc.2.2.2.2.1 with h | h | h <;> rw [h] <;> norm_num
  have hkarc : (f.ncard : ℝ) * 0.816 ≤ (f.ncard : ℝ) * arcLen 2.52 2.52 2 :=
    mul_le_mul_of_nonneg_left arc_lemma5_num (Nat.cast_nonneg _)
  have hk : (f.ncard : ℝ) < 7 := by linarith [Real.pi_lt_d4]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hk)

end Kepler.Text.TameLp
end

/-! ### Section: `ListHypermap` -/
section
/-!
# List Hypermaps (`hypermapOfList`) and `REVERSE`/`MAP` Transport

Combinatorial list-hypermap construction and transport lemmas ported from
Flyspeck `list_hypermap-compiled.hl`, `tame_defs2.hl`, `ELLLNYZ.hl`, and `tame_list.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan

/-! ## 1. `hypermapOfList` Construction (`list_hypermap-compiled.hl`:152–517) -/

section S1HypermapOfList
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open Kepler.Graphs (fgraph)

theorem listPairs_nil_iff : listPairs ([] : List ℕ) = [] := by simp [listPairs]

theorem findFaceDarts_none {L : fgraph ℕ} {z : ℕ × ℕ}
    (hn : L.find? (fun l => decide (z ∈ listPairs l)) = none) :
    findFaceDarts L z = [] := by
  simp [findFaceDarts, hn, listPairs_nil_iff]

theorem findFaceDarts_some {L : fgraph ℕ} {z : ℕ × ℕ} {l' : List ℕ}
    (hs : L.find? (fun l => decide (z ∈ listPairs l)) = some l') :
    findFaceDarts L z = listPairs l' ∧ z ∈ listPairs l' ∧ l' ∈ L :=
  ⟨by simp [findFaceDarts, hs], by simpa using List.find?_some hs, List.mem_of_find?_eq_some hs⟩

/-! ### 1a. Generic `getD` and `idxOf` Layer -/

section GenericList
variable {α : Type*}

theorem getD_eq_getElem_of_lt {s : List α} {j : ℕ} (hj : j < s.length) (d : α) :
    s.getD j d = s[j]'hj := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem headD_eq_getD_zero (s : List α) (d : α) : s.headD d = s.getD 0 d := by
  cases s <;> rfl

theorem getD_next {s : List α} {j : ℕ} (hj1 : j + 1 < s.length) (d : α) :
    s.getD ((j + 1) % s.length) d = s.getD (j + 1) d := by
  rw [Nat.mod_eq_of_lt hj1]

theorem getD_prev {s : List α} {j : ℕ} (hj : j < s.length) (hj0 : j ≠ 0) (d : α) :
    s.getD ((j + s.length - 1) % s.length) d = s.getD (j - 1) d := by
  rw [show j + s.length - 1 = (j - 1) + s.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : j - 1 < s.length)]

theorem getD_wrap_next {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((s.length - 1 + 1) % s.length) d = s.getD 0 d := by
  rw [show s.length - 1 + 1 = s.length by omega, Nat.mod_self]

theorem getD_wrap_prev {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((0 + s.length - 1) % s.length) d = s.getD (s.length - 1) d := by
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length)]

theorem getD_mem {s : List α} {j : ℕ} (d : α) : s.getD j d ∈ s ∨ s.getD j d = d := by
  by_cases hj : j < s.length
  · exact Or.inl (getD_eq_getElem_of_lt hj d ▸ List.getElem_mem hj)
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)])

theorem getLastD_eq_getElem_last {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s[s.length - 1]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)];
    rfl

theorem li_getD_congr_default {s : List α} {j : ℕ} (hj : j < s.length) {d d' : α} :
    s.getD j d = s.getD j d' := by
  rw [getD_eq_getElem_of_lt hj, getD_eq_getElem_of_lt hj]

theorem li_getLastD_getD {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s.getD (s.length - 1) d := by
  rw [getLastD_eq_getElem_last hpos, getD_eq_getElem_of_lt (by omega : s.length - 1 < s.length)]

theorem li_idxOf_of_lawful {α : Type*} {e f : BEq α}
    (he : @LawfulBEq α e) (hf : @LawfulBEq α f) (s : List α) (x : α) :
    @List.idxOf α e x s = @List.idxOf α f x s := by
  induction s generalizing x with
  | nil => rfl
  | cons b t ih =>
    rw [@List.idxOf_cons α b t x e, @List.idxOf_cons α b t x f]
    by_cases h : b = x
    · subst h
      rw [@beq_self_eq_true α e he.toReflBEq b, @beq_self_eq_true α f hf.toReflBEq b, ih]
    · have hb : ∀ (g : BEq α), @LawfulBEq α g → @BEq.beq α g b x = false := fun g hg =>
        Bool.eq_false_iff.mpr fun ht => h ((@beq_iff_eq α g hg).mp ht)
      rw [hb e he, hb f hf, ih]

theorem flatten_nodup_inj {β : Type*} {S : List (List β)}
    (hn : S.flatten.Nodup) {s₁ s₂ : List β} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S)
    {d : β} (hd₁ : d ∈ s₁) (hd₂ : d ∈ s₂) : s₁ = s₂ := by
  induction S with
  | nil => cases h₁
  | cons s t ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exact absurd rfl (hn.2.2 d hd₁ d (List.mem_flatten.mpr ⟨s₂, h₂, hd₂⟩))
    · exact absurd rfl (hn.2.2 d hd₂ d (List.mem_flatten.mpr ⟨s₁, h₁, hd₁⟩))
    · exact ih hn.2.1 h₁ h₂

theorem flatten_nodup_mem {β : Type*} {S : List (List β)}
    (hn : S.flatten.Nodup) {s : List β} (hs : s ∈ S) : s.Nodup :=
  (List.nodup_flatten.mp hn).1 s hs

variable [BEq α] [LawfulBEq α]

theorem getElem_idxOf {s : List α} {x : α} (hx : x ∈ s) :
    s[s.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x :=
  List.getElem_idxOf _

theorem idxOf_getElem {s : List α} (hn : s.Nodup) {i : ℕ} (hi : i < s.length) :
    s.idxOf s[i] = i :=
  hn.idxOf_getElem i hi

/-! ### 1b. `nextEl` and `prevEl` Layer -/

theorem nextEl_eq_getD {s : List α} {x : α} (hx : x ∈ s) :
    nextEl s x = s.getD ((s.idxOf x + 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold nextEl
  by_cases he : s.idxOf x = s.length - 1
  · simp only [he, ↓reduceIte, getD_wrap_next hpos, headD_eq_getD_zero]
  · simp only [he, ↓reduceIte, getD_next (by omega : s.idxOf x + 1 < s.length)]

theorem nextEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) : nextEl s x ∈ s := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  rw [nextEl_eq_getD hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

variable [DecidableEq α]

omit [BEq α] [LawfulBEq α] in
theorem prevEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) : prevEl s x ∈ s := by
  unfold prevEl
  split
  · exact hx
  split
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rcases getD_mem (s := s) (j := s.length - 1) (d := x) with h | h
    · simpa [List.getD_eq_getElem?_getD] using h
    · rw [List.getD_eq_getElem?_getD] at h; rw [h]; exact hx
  · rcases getD_mem (s := s) (d := x) with h | h
    · exact h
    · rw [h]; exact hx

theorem li_idxOf_congr (s : List α) (x : α) :
    @List.idxOf α (instBEqOfDecidableEq (α := α)) x s = List.idxOf x s :=
  li_idxOf_of_lawful inferInstance inferInstance s x

private theorem prevEl_eq_getD_aux {s : List α} {x : α} (hx : x ∈ s) :
    prevEl s x = s.getD ((s.idxOf x + s.length - 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold prevEl
  simp only [hx, not_true_eq_false, ↓reduceIte, li_idxOf_congr]
  split
  · rename_i h0; rw [h0, getD_wrap_prev hpos]; exact li_getLastD_getD hpos x
  · rename_i hne; exact (getD_prev hilt hne x).symm

theorem prevEl_nextEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    prevEl s (nextEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hnext_idx : s.idxOf (nextEl s x) = (s.idxOf x + 1) % s.length := by
    rw [nextEl_eq_getD hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  rw [prevEl_eq_getD_aux (nextEl_mem_of_mem hx), hnext_idx]
  have hmod : ((s.idxOf x + 1) % s.length + s.length - 1) % s.length = s.idxOf x := by
    rcases eq_or_lt_of_le (show s.idxOf x + 1 ≤ s.length by omega) with h | h
    · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length)];
      omega
    · rw [Nat.mod_eq_of_lt h, show s.idxOf x + 1 + s.length - 1 = s.idxOf x + s.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
  rw [hmod, li_getD_congr_default hilt (d' := x), getD_eq_getElem_of_lt hilt, getElem_idxOf hx]

theorem nextEl_prevEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    nextEl s (prevEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hy_idx : s.idxOf (prevEl s x) = (s.idxOf x + s.length - 1) % s.length := by
    rw [prevEl_eq_getD_aux hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  rw [nextEl_eq_getD (prevEl_mem_of_mem hx), hy_idx]
  have hmod : ((s.idxOf x + s.length - 1) % s.length + 1) % s.length = s.idxOf x := by
    rcases Nat.eq_zero_or_pos (s.idxOf x) with h0 | hp
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length),
        show s.length - 1 + 1 = s.length by omega, Nat.mod_self]
    · rw [show s.idxOf x + s.length - 1 = (s.idxOf x - 1) + s.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : s.idxOf x - 1 < s.length),
        show s.idxOf x - 1 + 1 = s.idxOf x by omega, Nat.mod_eq_of_lt hilt]
  rw [hmod, li_getD_congr_default hilt (d' := x), getD_eq_getElem_of_lt hilt, getElem_idxOf hx]

end GenericList

/-! ### 1e. `findFaceDarts` Layer -/

theorem dart_in_face (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ findFaceDarts L d ↔ d ∈ listOfDarts L := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none =>
    rw [findFaceDarts_none hval]
    refine ⟨by simp, fun hm => ?_⟩
    obtain ⟨_, hl, hdl⟩ := List.mem_flatten.mp hm
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact absurd (decide_eq_true hdl) (List.find?_eq_none.mp hval l' hl')
  | some l' =>
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hval
    rw [heq]
    exact ⟨fun hm => List.mem_flatten.mpr ⟨listPairs l', List.mem_map.mpr ⟨l', hl'mem, rfl⟩, hm⟩,
      fun _ => hdl'⟩

theorem mem_darts_of_mem_findFace (L : fgraph ℕ) {y d : ℕ × ℕ}
    (h : y ∈ findFaceDarts L d) : y ∈ listOfDarts L := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval] at h; simp at h
  | some l' =>
    obtain ⟨heq, _, hl'mem⟩ := findFaceDarts_some hval
    exact List.mem_flatten.mpr ⟨listPairs l', List.mem_map.mpr ⟨l', hl'mem, rfl⟩, heq ▸ h⟩

theorem findFaceDarts_ex_of_self {L : fgraph ℕ} {z : ℕ × ℕ} (hz : z ∈ findFaceDarts L z) :
    ∃ l : List ℕ, l ∈ L ∧ findFaceDarts L z = listPairs l ∧ z ∈ listPairs l := by
  cases hval : L.find? (fun l => decide (z ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval] at hz; simp at hz
  | some l' =>
    obtain ⟨heq, hzl', hl'mem⟩ := findFaceDarts_some hval
    exact ⟨l', hl'mem, heq, hzl'⟩

theorem findFaceDarts_eq_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {l : List ℕ} (hl : l ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    findFaceDarts L d = listPairs l := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => exact absurd (decide_eq_true hd) (List.find?_eq_none.mp hval l hl)
  | some l' =>
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hval
    rw [heq]
    exact flatten_nodup_inj hn (List.mem_map.mpr ⟨l', hl'mem, rfl⟩)
      (List.mem_map.mpr ⟨l, hl, rfl⟩) hdl' hd

theorem findFaceDarts_congr_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {z d : ℕ × ℕ} (hd : d ∈ listOfDarts L) (hz : z ∈ findFaceDarts L d) :
    findFaceDarts L z = findFaceDarts L d := by
  obtain ⟨l1, hl1, e1, hd1⟩ := findFaceDarts_ex_of_self ((dart_in_face L z).mpr
    (mem_darts_of_mem_findFace L hz))
  obtain ⟨l0, hl0, e0, _⟩ := findFaceDarts_ex_of_self ((dart_in_face L d).mpr hd)
  rw [e1, e0]
  exact flatten_nodup_inj hn (List.mem_map.mpr ⟨l1, hl1, rfl⟩)
    (List.mem_map.mpr ⟨l0, hl0, rfl⟩) hd1 (e0 ▸ hz)

theorem findFaceDarts_nodup {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) (d : ℕ × ℕ) :
    (findFaceDarts L d).Nodup := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval]; simp
  | some l' =>
    rw [(findFaceDarts_some hval).1]
    exact flatten_nodup_mem hn (List.mem_map.mpr ⟨l', List.mem_of_find?_eq_some hval, rfl⟩)

/-! ### 1f. `fList`, `nList`, and `eList` Layer -/

theorem findFace_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : findFaceDarts L (fList L d) = findFaceDarts L d :=
  findFaceDarts_congr_of_mem hn hd (nextEl_mem_of_mem ((dart_in_face L d).mpr hd))

theorem fList_mem_darts {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L d ∈ listOfDarts L := by
  have _ := hn
  exact mem_darts_of_mem_findFace L (nextEl_mem_of_mem ((dart_in_face L d).mpr hd))

theorem fList_prev_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L (prevEl (findFaceDarts L d) d) = d := by
  have hdn := (dart_in_face L d).mpr hd
  change nextEl (findFaceDarts L (prevEl (findFaceDarts L d) d)) (prevEl (findFaceDarts L d) d) = d
  rw [findFaceDarts_congr_of_mem hn hd (prevEl_mem_of_mem hdn)]
  exact nextEl_prevEl (findFaceDarts_nodup hn d) hdn

theorem prev_fList_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : prevEl (findFaceDarts L (fList L d)) (fList L d) = d := by
  rw [findFace_fList hn hd]
  exact prevEl_nextEl (findFaceDarts_nodup hn d) ((dart_in_face L d).mpr hd)

theorem eList_inj {a b : ℕ × ℕ} (h : eList a = eList b) : a = b :=
  Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem bijOn_eList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn eList {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun d hd => hL.2.2 d hd, fun _ _ _ _ heq => eList_inj heq, fun y hy => ⟨eList y, hL.2.2 y hy,
    rfl⟩⟩

theorem nList_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : nList L (fList L d) = eList d :=
  congrArg eList (prev_fList_inverse hn hd)

theorem bijOn_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) :
    Set.BijOn (fList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun _ hd => fList_mem_darts hn hd,
   fun a ha b hb heq => by
     rw [← prev_fList_inverse hn ha, ← prev_fList_inverse hn hb, heq],
   fun y hy => ⟨prevEl (findFaceDarts L y) y,
     mem_darts_of_mem_findFace L (prevEl_mem_of_mem ((dart_in_face L y).mpr hy)),
     fList_prev_inverse hn hy⟩⟩

theorem bijOn_nList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn (nList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun d hd => hL.2.2 _ (mem_darts_of_mem_findFace L (prevEl_mem_of_mem ((dart_in_face L d).mpr
      hd))),
   fun a ha b hb heq => by
     rw [← fList_prev_inverse hL.1 ha, ← fList_prev_inverse hL.1 hb, eList_inj heq],
   fun y hy => ⟨fList L (eList y), fList_mem_darts hL.1 (hL.2.2 y hy),
     by rw [nList_fList hL.1 (show eList y ∈ listOfDarts L from hL.2.2 y hy)]; cases y; rfl⟩⟩

/-! ### 1g. `hypermapOfList` Structure Construction -/

/-- Construct the hypermap on the oriented dart pairs of a well-formed face list. -/
noncomputable def hypermapOfList (L : fgraph ℕ) (hL : GoodList L) : Hypermap (ℕ × ℕ) :=
  have hN : (listOfDarts L).Nodup := hL.1
  have hsd : ((listOfDarts L).toFinset : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} :=
    Set.ext fun _ => List.mem_toFinset
  have hbe' := bijOn_res hsd (bijOn_eList hL)
  have hbn' := bijOn_res hsd (bijOn_nList hL)
  have hbf' := bijOn_res hsd (bijOn_fList hN)
  { darts := (listOfDarts L).toFinset
    edgeMap := extendPerm (listOfDarts L).toFinset eList hbe'
    nodeMap := extendPerm (listOfDarts L).toFinset (nList L) hbn'
    faceMap := extendPerm (listOfDarts L).toFinset (fList L) hbf'
    edgeMap_permutes := extendPerm_permutes
    nodeMap_permutes := extendPerm_permutes
    faceMap_permutes := extendPerm_permutes
    comp_eq_one := Equiv.Perm.ext fun d => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ))
      · have hd' : d ∈ listOfDarts L := List.mem_toFinset.mp hd
        have hfd : fList L d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (fList_mem_darts hN hd')
        have hnd : nList L (fList L d) ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (nList_fList hN hd' ▸ hL.2.2 d hd')
        rw [apply_extendPerm_of_mem hd, apply_extendPerm_of_mem hfd, apply_extendPerm_of_mem hnd,
          nList_fList hN hd']; cases d; rfl
      · rw [extendPerm_permutes d hd, extendPerm_permutes d hd, extendPerm_permutes d hd] }

theorem darts_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) :
    (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} :=
  Set.ext fun _ => List.mem_toFinset

theorem edgeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).edgeMap d = eList d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem nodeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).nodeMap d = nList L d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem faceMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).faceMap d = fList L d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

end S1HypermapOfList

open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs (fgraph)

/-! ### 1i. `GoodGraphV4` and `GoodListNodes` Definitions (`tame_defs2.hl`:31–80) -/

/-- List the distinct vertex labels appearing in the face cycles. -/
def listOfElements (L : fgraph ℕ) : List ℕ := L.flatten.eraseDups

/-- Set of vertex labels appearing in the face cycles. -/
def elementsOfList (L : fgraph ℕ) : Set ℕ := {x | x ∈ listOfElements L}

/-- Partition the oriented dart pairs by their common first vertex. -/
def nodesOfListSet (L : fgraph ℕ) : Set (Set (ℕ × ℕ)) :=
  (fun x : ℕ => {d | d ∈ listOfDarts L ∧ d.1 = x}) '' {x | x ∈ listOfElements L}

/-- The hypermap node orbits coincide with the first-vertex classes of the list darts. -/
def GoodListNodesTl (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  (hypermapOfList L hL).nodeSet = nodesOfListSet L

/-! ## 2. List Rotation, Reversal, and Map Transport (`ELLLNYZ.hl` & `tame_list.hl`) -/

section LA7ReverseMap
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open scoped List
open Kepler.Graphs (fgraph)

variable {α : Type*}

/-- Rotate a face list forward by one entry. -/
def la7RotOne {α : Type*} (l : List α) : List α := l.rotate 1

theorem la7_eList_involutory (d : ℕ × ℕ) : eList (eList d) = d := by cases d; rfl

theorem la7_nodup_map_on {α β : Type*} {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) (hn : l.Nodup) : (l.map f).Nodup :=
  hn.map_on hinj

theorem la7_mem_rotOne {α : Type*} {l : List α} {z : α} : z ∈ la7RotOne l ↔ z ∈ l :=
  List.mem_rotate

theorem la7_length_rotOne {α : Type*} (l : List α) : (la7RotOne l).length = l.length :=
  List.length_rotate l 1

theorem la7_getElem_rotOne {l : List α} {i : ℕ} (hi : i < l.length) :
    (la7RotOne l)[i]'(Nat.lt_of_lt_of_eq hi (la7_length_rotOne l).symm)
      = l[(i + 1) % l.length]'(Nat.mod_lt (i + 1) (by omega)) :=
  List.getElem_rotate l 1 i _

theorem la7_length_listPairs {α : Type*} (l : List α) : (listPairs l).length = l.length := by
  simp [listPairs]; omega

theorem la7_listPairs_reverse (l : List α) :
    listPairs l.reverse = la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse) :=
      by
  have hzlp : (l.zip (l.drop 1 ++ l.take 1)).length = l.length := la7_length_listPairs l
  have hlen : (listPairs l.reverse).length =
      (la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse)).length := by
    simp [la7_length_rotOne, la7_length_listPairs]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hilt : i < l.length := by rw [la7_length_listPairs, List.length_reverse] at hi1; exact hi1
  rcases Nat.lt_or_ge i (l.length - 1) with hA | hB
  · have hA1 : i < (l.reverse.drop 1).length := by rw [List.length_drop, List.length_reverse]; omega
    have hA2 : l.length - 1 - (i + 1) < (l.drop 1).length := by rw [List.length_drop]; omega
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate,
      Nat.mod_eq_of_lt (by omega : i + 1 < l.length), List.getElem_append_left hA1,
      List.getElem_append_left hA2, List.getElem_drop, Nat.add_comm 1 i,
      Nat.add_comm 1 (l.length - 1 - (i + 1)), List.getElem_reverse, List.length_reverse,
      List.length_map, List.getElem_map, show l.length - 1 - i = l.length - 1 - (i + 1) + 1 by
        omega]
  · obtain rfl : i = l.length - 1 := by omega
    have hB1 : (l.reverse.drop 1).length ≤ l.length - 1 := by rw [List.length_drop,
      List.length_reverse]
    have hB2 : (l.drop 1).length ≤ l.length - 1 := by rw [List.length_drop]
    have hleft : l.length - 1 - (l.reverse.drop 1).length = 0 := by
      rw [List.length_drop, List.length_reverse]
      omega
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate,
      show (l.length - 1 + 1) % l.length = 0 by rw [show l.length - 1 + 1 = l.length by omega,
        Nat.mod_self],
      List.getElem_append_right hB1, List.getElem_append_right hB2,
      hleft,
      show l.length - 1 - (l.drop 1).length = 0 by rw [List.length_drop]; omega,
      Nat.sub_self, List.getElem_reverse, Nat.sub_zero, List.length_reverse, List.length_map,
      List.getElem_take, List.getElem_map]

theorem la7_mem_listPairs_reverse {l : List α} {d : α × α} :
    d ∈ listPairs l.reverse ↔ (d.2, d.1) ∈ listPairs l := by
  rw [la7_listPairs_reverse, la7_mem_rotOne, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨_, hc, hcd⟩ => hcd ▸ hc, fun h => ⟨(d.2, d.1), h, rfl⟩⟩

variable [BEq α] [LawfulBEq α]

theorem la7_idxOf_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    (la7RotOne l).idxOf x = (l.idxOf x + l.length - 1) % l.length := by
  cases l with
  | nil => cases hx
  | cons y t =>
    have hyt : la7RotOne (y :: t) = t ++ [y] := by
      change (y :: t).rotate 1 = t ++ [y]
      rw [List.rotate_cons_succ, List.rotate_zero]
    have hnd : y ∉ t := (List.nodup_cons.mp hn).1
    rw [hyt]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem hnd, List.idxOf_cons_self, List.idxOf_cons_self,
        List.length_cons, Nat.zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega),
          Nat.add_zero]
    · have hyx : y ≠ x := fun hc => hnd (hc ▸ hxt)
      have hlt : t.idxOf x < t.length := List.idxOf_lt_length_iff.mpr hxt
      rw [List.idxOf_append_of_mem hxt, List.idxOf_cons_ne t hyx, List.length_cons,
        show t.idxOf x + 1 + (t.length + 1) - 1 = t.idxOf x + (t.length + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem la7_idxOf_rotOne_shift {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    ((la7RotOne l).idxOf x + 1) % l.length = l.idxOf x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [la7_idxOf_rotOne hn hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length),
      show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
  · rw [show l.idxOf x + l.length - 1 = (l.idxOf x - 1) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : l.idxOf x - 1 < l.length),
      show l.idxOf x - 1 + 1 = l.idxOf x by omega, Nat.mod_eq_of_lt hilt]

theorem la7_idxOf_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    (l.map f).idxOf (f d) = l.idxOf d := by
  induction l with
  | nil => cases hd
  | cons a t ih =>
    rw [List.map_cons]
    by_cases hfa : f a = f d
    · have hda : a = d := hinj a List.mem_cons_self d hd hfa
      rw [hda, List.idxOf_cons_self, List.idxOf_cons_self]
    · have had : a ≠ d := fun hc => hfa (hc ▸ rfl)
      have hdt : d ∈ t := (List.mem_cons.mp hd).resolve_left had.symm
      rw [List.idxOf_cons_ne (l := t.map f) hfa, List.idxOf_cons_ne t had]
      exact congrArg Nat.succ (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv)) hdt)

theorem la7_idxOf_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    l.reverse.idxOf x = l.length - (l.idxOf x + 1) := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    have hnd := (List.nodup_cons.mp hn).1
    rw [List.reverse_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem (List.mem_reverse.not.mpr hnd), List.idxOf_cons_self,
        List.length_reverse, List.idxOf_cons_self, List.length_cons]; omega
    · have hax : a ≠ x := fun hc => hnd (hc ▸ hxt)
      rw [List.idxOf_append_of_mem (List.mem_reverse.mpr hxt), ih (List.nodup_cons.mp hn).2 hxt,
        List.idxOf_cons_ne t hax, List.length_cons]; omega

private theorem nextEl_of_notMem {s : List α} {x : α} (hx : x ∉ s) : nextEl s x = x := by
  unfold nextEl
  cases s with
  | nil => rfl
  | cons a t =>
    have hidx : (a :: t).idxOf x = (a :: t).length := List.idxOf_eq_length_iff.mpr hx
    simp [hidx, List.getD_eq_getElem?_getD]

theorem la7_nextEl_rotOne {l : List α} (hn : l.Nodup) :
    ∀ x, nextEl (la7RotOne l) x = nextEl l x := fun x => by
  by_cases hx : x ∈ l
  · have hpos : 0 < l.length := List.length_pos_of_mem hx
    have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    rw [nextEl_eq_getD (la7_mem_rotOne.mpr hx), nextEl_eq_getD hx, la7_length_rotOne,
      la7_idxOf_rotOne_shift hn hx, getD_eq_getElem_of_lt (la7_length_rotOne l ▸ hilt),
      la7_getElem_rotOne hilt, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  · exact (nextEl_of_notMem (mt la7_mem_rotOne.mp hx)).trans (nextEl_of_notMem hx).symm

theorem la7_nextEl_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    nextEl (l.map f) (f d) = f (nextEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hj : (l.idxOf d + 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [nextEl_eq_getD (List.mem_map_of_mem hd), la7_idxOf_map hinj hd, List.length_map,
    nextEl_eq_getD hd, getD_eq_getElem_of_lt (by rw [List.length_map]; exact hj),
    List.getElem_map, getD_eq_getElem_of_lt hj]

variable [DecidableEq α]

theorem la7_prevEl_getD {l : List α} {x : α} (hx : x ∈ l) :
    prevEl l x = l.getD ((l.idxOf x + l.length - 1) % l.length) x :=
  prevEl_eq_getD_aux hx

theorem la7_prevEl_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl (la7RotOne l) x = prevEl l x := by
  have hp : prevEl l x ∈ la7RotOne l := la7_mem_rotOne.mpr (prevEl_mem_of_mem hx)
  calc prevEl (la7RotOne l) x = prevEl (la7RotOne l) (nextEl l (prevEl l x)) := by rw [nextEl_prevEl
    hn hx]
    _ = prevEl (la7RotOne l) (nextEl (la7RotOne l) (prevEl l x)) := by rw [la7_nextEl_rotOne hn]
    _ = prevEl l x := prevEl_nextEl (List.nodup_rotate.mpr hn) hp

theorem la7_prevEl_map {β : Type*} [BEq β] [LawfulBEq β] [DecidableEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    prevEl (l.map f) (f d) = f (prevEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hj : (l.idxOf d + l.length - 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [la7_prevEl_getD (List.mem_map_of_mem hd), la7_idxOf_map hinj hd, List.length_map,
    la7_prevEl_getD hd, getD_eq_getElem_of_lt (by rw [List.length_map]; exact hj),
    List.getElem_map, getD_eq_getElem_of_lt hj]

/-! ### 2b. `REVERSE` Conjugation Chain and `MAP` Transport -/

theorem la7_nextEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    nextEl l.reverse x = prevEl l x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [nextEl_eq_getD (List.mem_reverse.mpr hx), la7_idxOf_reverse hn hx, List.length_reverse,
    la7_prevEl_getD hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · rw [h0, show l.length - (0 + 1) + 1 = l.length by omega, getD_wrap_prev hpos, Nat.mod_self,
      getD_eq_getElem_of_lt (by rw [List.length_reverse]; omega), List.getElem_reverse,
      getD_eq_getElem_of_lt (by omega : l.length - 1 < l.length)]
    congr 1
  · rw [show l.length - (l.idxOf x + 1) + 1 = l.length - l.idxOf x by omega,
      Nat.mod_eq_of_lt (by omega : l.length - l.idxOf x < l.length), getD_prev hilt hp.ne',
      getD_eq_getElem_of_lt (by rw [List.length_reverse]; omega), List.getElem_reverse,
      getD_eq_getElem_of_lt (by omega : l.idxOf x - 1 < l.length)]
    congr 1; omega

theorem la7_prevEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl l.reverse x = nextEl l x := by
  simpa using (la7_nextEl_reverse (List.nodup_reverse.mpr hn) (List.mem_reverse.mpr hx)).symm

private theorem mem_listOfDarts_iff (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ listOfDarts L ↔ ∃ l ∈ L, d ∈ listPairs l := by
  simp [listOfDarts]

theorem la7_listOfDarts_reverse (L : fgraph ℕ) (d : ℕ × ℕ) :
    (d.2, d.1) ∈ listOfDarts (L.map List.reverse) ↔ d ∈ listOfDarts L := by
  simp only [mem_listOfDarts_iff, List.mem_map]
  exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, hm⟩ => ⟨l, hl, la7_mem_listPairs_reverse.mp hm⟩,
    fun ⟨l, hl, hm⟩ => ⟨l.reverse, ⟨l, hl, rfl⟩, la7_mem_listPairs_reverse.mpr hm⟩⟩

theorem la7_dart_in_findFace (L : fgraph ℕ) (d : ℕ × ℕ) (hd : d ∈ listOfDarts L) :
    d ∈ findFaceDarts L d := (dart_in_face L d).mpr hd

theorem la7_findFace_nodup (L : fgraph ℕ) (d : ℕ × ℕ) (hnd : (listOfDarts L).Nodup) :
    (findFaceDarts L d).Nodup := findFaceDarts_nodup hnd d

theorem la7_findFace_reverse (L : fgraph ℕ) (hgood : GoodList L) (p1 p2 : ℕ)
    (hd : (p1, p2) ∈ listOfDarts L) :
    findFaceDarts (L.map List.reverse) (p1, p2)
      = la7RotOne (((findFaceDarts L (p2, p1)).map (fun d : ℕ × ℕ => (d.2, d.1))).reverse) := by
  unfold findFaceDarts
  rw [List.find?_map]
  have hfc : L.find? ((fun l => decide ((p1, p2) ∈ listPairs l)) ∘ List.reverse) =
      L.find? (fun l => decide ((p2, p1) ∈ listPairs l)) :=
    List.find?_congr rfl fun l _ =>
      Bool.decide_congr (la7_mem_listPairs_reverse (l := l) (d := (p1, p2)))
  rw [hfc]
  cases hf : L.find? (fun l => decide ((p2, p1) ∈ listPairs l)) with
  | none =>
    obtain ⟨l, hl, hdl⟩ := (mem_listOfDarts_iff L (p2, p1)).mp (hgood.2.2 _ hd)
    exact absurd (decide_eq_true hdl) (List.find?_eq_none.mp hf l hl)
  | some m => exact la7_listPairs_reverse m

theorem la7_goodList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    GoodList (L.map List.reverse) := by
  have hperm : listOfDarts (L.map List.reverse) ~ (listOfDarts L).map (fun d : ℕ × ℕ => (d.2, d.1))
    := by
    change ((L.map List.reverse).map listPairs).flatten ~ ((L.map listPairs).flatten).map _
    rw [List.map_map, List.map_flatten, List.map_map]
    refine List.Perm.flatten_congr ?_
    clear hgood
    induction L with
    | nil => exact List.Forall₂.nil
    | cons a t ih =>
      refine List.Forall₂.cons ?_ ih
      rw [Function.comp_apply, la7_listPairs_reverse]
      exact (List.rotate_perm _ 1).trans (List.reverse_perm _)
  obtain ⟨hnd, hne, hswap⟩ := hgood
  exact ⟨hperm.nodup_iff.mpr (hnd.map_on fun _ _ _ _ h => eList_inj h),
    fun _ hl => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact mt List.reverse_eq_nil_iff.mp (hne m hm),
    fun d hd => (la7_listOfDarts_reverse L d).mpr (hswap (d.2, d.1) ((la7_listOfDarts_reverse L
      (d.2, d.1)).mp hd))⟩

theorem la7_darts_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    {d : ℕ × ℕ | d ∈ listOfDarts (L.map List.reverse)} = {d : ℕ × ℕ | d ∈ listOfDarts L} :=
  Set.ext fun d =>
    ⟨fun h => hgood.2.2 _ ((la7_listOfDarts_reverse L (eList d)).mp h),
     fun h => (la7_listOfDarts_reverse L (d.2, d.1)).mpr (hgood.2.2 d h)⟩

theorem la7_faceMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) : fList (L.map List.reverse) (eList d) = nList L d := by
  let sw : ℕ × ℕ → ℕ × ℕ := fun x => (x.2, x.1)
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map sw := List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinj : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2), sw u = sw v → u =
    v :=
    fun _ _ _ _ h => eList_inj h
  have hmapnd : ((findFaceDarts L (d.1, d.2)).map sw).Nodup :=
    (findFaceDarts_nodup hgood.1 _).map_on hinj
  change nextEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1) =
    sw (prevEl (findFaceDarts L d) d)
  rw [la7_findFace_reverse L hgood d.2 d.1 (hgood.2.2 d hd),
    la7_nextEl_rotOne (List.nodup_reverse.mpr hmapnd),
    la7_nextEl_reverse hmapnd hmem, la7_prevEl_map hinj hFd]

theorem la7_nodeMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) : nList (L.map List.reverse) (eList d) = fList L d := by
  let sw : ℕ × ℕ → ℕ × ℕ := fun x => (x.2, x.1)
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map sw := List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinj : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2), sw u = sw v → u =
    v :=
    fun _ _ _ _ h => eList_inj h
  have hmapnd : ((findFaceDarts L (d.1, d.2)).map sw).Nodup :=
    (findFaceDarts_nodup hgood.1 _).map_on hinj
  change eList (prevEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1)) = nextEl
    (findFaceDarts L d) d
  rw [la7_findFace_reverse L hgood d.2 d.1 (hgood.2.2 d hd),
    la7_prevEl_rotOne (List.nodup_reverse.mpr hmapnd) (List.mem_reverse.mpr hmem),
    la7_prevEl_reverse hmapnd hmem, la7_nextEl_map hinj hFd]
  exact la7_eList_involutory _

end LA7ReverseMap

/-! ## 3. Hypermap-Level Bridges (`IsHypermapOfListTl`, `REVERSE`, and `MAP`) -/

section HypermapTypeBridge
open Kepler.Assembly (listOfDarts eList fList nList GoodList)
open Kepler.Graphs (fgraph)

/-- A hypermap with exactly the dart set and permutation actions specified by the face list. -/
structure IsHypermapOfListTl (L : fgraph ℕ) (H : Hypermap (ℕ × ℕ)) : Prop where
  darts_eq : (↑H.darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L}
  edgeMap_eq : ∀ d ∈ H.darts, H.edgeMap d = eList d
  nodeMap_eq : ∀ d ∈ H.darts, H.nodeMap d = nList L d
  faceMap_eq : ∀ d ∈ H.darts, H.faceMap d = fList L d

theorem hypermapOfList_isHypermapOfListTl (L : fgraph ℕ) (hL : GoodList L) :
    IsHypermapOfListTl L (hypermapOfList L hL) :=
  ⟨darts_hypermapOfList L hL, fun _ hd => edgeMap_hypermapOfList L hL hd,
    fun _ hd => nodeMap_hypermapOfList L hL hd, fun _ hd => faceMap_hypermapOfList L hL hd⟩

theorem darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    (↑(hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts : Set (ℕ × ℕ))
      = (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := by
  rw [darts_hypermapOfList, darts_hypermapOfList]; exact la7_darts_reverse L hgood

theorem mem_darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    eList d ∈ (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts := by
  have hdL : d ∈ listOfDarts L := List.mem_toFinset.mp hd
  apply Finset.mem_coe.mp
  rw [darts_hypermapOfList_reverse L hgood, darts_hypermapOfList]
  exact hgood.2.2 d hdL

theorem faceMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).faceMap (eList d)
      = (hypermapOfList L hgood).nodeMap d := by
  rw [faceMap_hypermapOfList _ _ (mem_darts_hypermapOfList_reverse L hgood hd),
    la7_faceMap_reverse L hgood d (List.mem_toFinset.mp hd), nodeMap_hypermapOfList L hgood hd]

theorem nodeMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).nodeMap (eList d)
      = (hypermapOfList L hgood).faceMap d := by
  rw [nodeMap_hypermapOfList _ _ (mem_darts_hypermapOfList_reverse L hgood hd),
    la7_nodeMap_reverse L hgood d (List.mem_toFinset.mp hd), faceMap_hypermapOfList L hgood hd]

end HypermapTypeBridge

end Kepler.Text.TameLp
end
