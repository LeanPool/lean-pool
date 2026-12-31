/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.WindowCoefficients

/-!
# Gluing, change of the base point, and the case of one point (PROOF.md, 5, 5.7)

Auxiliary facts for the estimate for one window: equality near the points of `F` on the line gives
equality near `F` on the circle (`glue`); the left end of the period does not matter (`rebase`); a
rescaled bump times a window function is a window function (`cut_window`). The last theorem,
`one_point`, is the easy case of the estimate: `F` meets the window in at most one point.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set
open scoped ZeroAtInfty

/-- End of (5.7), with care for the end points: if `Φ` has the values `A` on `[a, a + 2π)`, `A` and
`φ` vanish off `[a, a + ℓ]`, and `A = φ` near the points of this interval that lie in `F`, then near
`F` the function `Φ` is `φ` continued with period `2π`. -/
theorem glue (F : Set 𝕋) (Φ : Wiener) (φ A : ℝ → ℂ) (a ℓ : ℝ) (hℓ : ℓ ≤ 1)
    (hφ : ∀ x ∉ Icc a (a + ℓ), φ x = 0) (hA : ∀ x ∉ Icc a (a + ℓ), A x = 0)
    (hΦ : ∀ x ∈ Ico a (a + 2 * Real.pi), ev Φ (x : 𝕋) = A x)
    (h : ∀ y ∈ Icc a (a + ℓ), (y : 𝕋) ∈ F → ∀ᶠ x in 𝓝 y, A x = φ x) :
    ∀ᶠ x in 𝓝ˢ F, ev Φ x = AddCircle.liftIco (2 * Real.pi) a φ x := by
  have hpi := Real.pi_gt_three
  have lift : ∀ x ∈ Ico a (a + 2 * Real.pi),
      AddCircle.liftIco (2 * Real.pi) a φ (x : 𝕋) = φ x :=
    fun x hx => AddCircle.liftIco_coe_apply hx
  rw [eventually_nhdsSet_iff_forall]
  intro x hxF
  obtain ⟨y, hy, rfl⟩ := exists_rep a x
  suffices H : ∀ᶠ z : ℝ in 𝓝 y, ev Φ (z : 𝕋) = AddCircle.liftIco (2 * Real.pi) a φ (z : 𝕋) from
    QuotientAddGroup.isOpenMap_coe.nhds_le y H
  have h1 : ∀ᶠ z in 𝓝 y, A z = φ z := by
    by_cases hyI : y ∈ Icc a (a + ℓ)
    · exact h y hyI hxF
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hyI] with z hz
      rw [hA z hz, hφ z hz]
  have h2 : ∀ᶠ z in 𝓝 y, z ∈ Ioo (a - 1) (a + 2 * Real.pi) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], hy.2⟩
  filter_upwards [h1, h2] with z hz1 hz2
  by_cases hza : a ≤ z
  · rw [hΦ z ⟨hza, hz2.2⟩, lift z ⟨hza, hz2.2⟩, hz1]
  · have e : ((z + 2 * Real.pi : ℝ) : 𝕋) = (z : 𝕋) := by
      rw [coe_eq_iff]; exact ⟨1, by push_cast; ring⟩
    have m : z + 2 * Real.pi ∈ Ico a (a + 2 * Real.pi) := ⟨by linarith [hz2.1], by linarith⟩
    have n : z + 2 * Real.pi ∉ Icc a (a + ℓ) := fun h => by linarith [h.2, hz2.1]
    rw [← e, hΦ _ m, lift _ m, hA _ n, hφ _ n]

/-- The base-point remark of (2.3): if `A` vanishes off `[a, a + ℓ]` and off `[a', a' + ℓ']`, and
`Φ = A` on `[a', a' + 2π)`, then also `Φ = A` on `[a, a + 2π)`. -/
theorem rebase (Φ : Wiener) (A : ℝ → ℂ) (a ℓ a' ℓ' : ℝ) (hℓ : ℓ ≤ 5) (hℓ' : ℓ' ≤ 5)
    (h0 : ∀ x ∉ Icc a (a + ℓ), A x = 0) (h0' : ∀ x ∉ Icc a' (a' + ℓ'), A x = 0)
    (h : ∀ x ∈ Ico a' (a' + 2 * Real.pi), ev Φ (x : 𝕋) = A x) :
    ∀ x ∈ Ico a (a + 2 * Real.pi), ev Φ (x : 𝕋) = A x := by
  have hpi := Real.pi_gt_three
  intro x hx
  obtain ⟨x', hx', e⟩ := exists_rep a' (x : 𝕋)
  rw [← e, h x' hx']
  have uniq : ∀ c : ℝ, x' ∈ Ico c (c + 2 * Real.pi) → x ∈ Ico c (c + 2 * Real.pi) → x' = x := by
    intro c h1 h2
    obtain ⟨k, hk⟩ := (coe_eq_iff x' x).mp e
    have k1 : (k : ℝ) < 1 := by
      by_contra h; have := h1.2; have := h2.1; nlinarith
    have k2 : (-1 : ℝ) < k := by
      by_contra h; have := h1.1; have := h2.2; nlinarith
    have k3 : k < 1 := by exact_mod_cast k1
    have k4 : -1 < k := by exact_mod_cast k2
    have : k = 0 := by omega
    rw [hk, this]; simp
  by_cases hxx : x' = x
  · rw [hxx]
  · have z1 : A x' = 0 := by
      by_contra hne
      have m1 : x' ∈ Icc a (a + ℓ) := by by_contra h; exact hne (h0 _ h)
      exact hxx (uniq a ⟨m1.1, by linarith [m1.2]⟩ hx)
    have z2 : A x = 0 := by
      by_contra hne
      have m1 : x ∈ Icc a' (a' + ℓ') := by by_contra h; exact hne (h0' _ h)
      exact hxx (uniq a' hx' ⟨m1.1, by linarith [m1.2]⟩)
    rw [z1, z2]

/-- A rescaled bump times a window function: if `c ≥ 1` and the length `ρ ℓ₀` of the bump is at most
`c ℓ`, the product is a window function on the interval of the bump, with height `4 Bβ c ^ 2 B`. -/
theorem cut_window {β φ : ℝ → ℂ} {a₀ ℓ₀ Bβ a ℓ B : ℝ} (hβ : IsWindow β a₀ ℓ₀ Bβ)
    (hφ : IsWindow φ a ℓ B) (hℓ₀ : 0 < ℓ₀) (hℓ : 0 < ℓ) (x₀ ρ : ℝ) (hρ : 0 < ρ) (c : ℝ)
    (hc : 1 ≤ c) (hcl : ρ * ℓ₀ ≤ c * ℓ) :
    IsWindow (fun x => β ((x - x₀) / ρ) * φ x) (x₀ + ρ * a₀) (ρ * ℓ₀) (4 * Bβ * (c ^ 2 * B)) := by
  have hB := hφ.height_nonneg
  have hp : 0 < ρ * ℓ₀ := mul_pos hρ hℓ₀
  have hc2 : c ≤ c ^ 2 := by nlinarith
  refine (hβ.rescale x₀ ρ hρ).mul hp hφ.contDiff (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
  · exact (hφ.bound₀ x).trans (by nlinarith)
  · refine (hφ.bound₁ x).trans ?_
    rw [div_le_div_iff₀ hℓ hp]
    calc B * (ρ * ℓ₀) ≤ B * (c * ℓ) := by gcongr
      _ = c * (B * ℓ) := by ring
      _ ≤ c ^ 2 * (B * ℓ) := by gcongr
      _ = _ := by ring
  · refine (hφ.bound₂ x).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc B * (ρ * ℓ₀) ^ 2 ≤ B * (c * ℓ) ^ 2 := by gcongr
      _ = _ := by ring

/-- A fixed bump: a window function on `[lo, hi]` that is `1` on `[lo + m, hi - m]`. It is used
twice, in `one_point` and in `two_point`. -/
theorem exists_bump (lo hi m : ℝ) (hlh : lo < hi) (hm : 0 < m) : ∃ (β : ℝ → ℂ) (Bβ : ℝ), 0 < Bβ ∧
    IsWindow β lo (hi - lo) Bβ ∧ ∀ t, lo + m ≤ t → t ≤ hi - m → β t = 1 := by
  let β : ℝ → ℂ := fun t => ((Real.smoothTransition ((t - lo) / m) *
    Real.smoothTransition ((hi - t) / m) : ℝ) : ℂ)
  have hβ : ContDiff ℝ 2 β := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact (contDiff_smooth.comp (by fun_prop)).mul (contDiff_smooth.comp (by fun_prop))
  obtain ⟨Bβ, h1, h2⟩ := exists_isWindow β lo (hi - lo) (by linarith) hβ (by
    intro x hx
    simp only [β]
    by_cases h : x < lo
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)]
      simp
    · have : hi < x := by
        by_contra h'
        exact hx ⟨by linarith, by linarith⟩
      rw [Real.smoothTransition.zero_of_nonpos (x := (hi - x) / m)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)]
      simp)
  refine ⟨β, Bβ, h1, h2, fun t h3 h4 => ?_⟩
  simp only [β]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hm).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hm).mpr (by linarith))]
  simp

/-- (5) The estimate for one window if `F` meets the window in at most one point `y₀`: some `Φ`
vanishes off the window, equals `φ` near `F`, and has `‖Φ • S‖ ≤ B M ℓ`. -/
theorem one_point (S : PF) (F : Set 𝕋) (M : ℝ) (φ : ℝ → ℂ) (a ℓ B y₀ : ℝ) (hM : 0 < M)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hφ : IsWindow φ a ℓ B)
    (hF : ∀ y ∈ Icc a (a + ℓ), (y : 𝕋) ∈ F → y = y₀) : ∃ Φ : Wiener,
      (∀ x : ℝ, x ∈ Ico a (a + 2 * Real.pi) → x ∉ Icc a (a + ℓ) → ev Φ (x : 𝕋) = 0) ∧
      (∀ᶠ x in 𝓝ˢ F, ev Φ x = AddCircle.liftIco (2 * Real.pi) a φ x) ∧
      ‖Φ • S‖ ≤ B * M * ℓ := by
  classical
  have hB := hφ.height_nonneg
  rcases hB.eq_or_lt with hB0 | hB0
  · have φ0 : ∀ x, φ x = 0 := fun x => by
      have := hφ.bound₀ x; rw [← hB0] at this; exact norm_le_zero_iff.mp this
    refine ⟨0, fun x _ _ => ev_zero _, ?_, ?_⟩
    · exact glue F 0 φ (fun _ => 0) a ℓ hℓ1 hφ.eq_zero (fun _ _ => rfl) (fun x _ => ev_zero _)
        fun y _ _ => Eventually.of_forall fun x => (φ0 x).symm
    · rw [zero_smul, norm_zero, ← hB0]; simp
  · obtain ⟨CE, hCE, hE⟩ := exists_wiener_of_isWindow
    obtain ⟨β, Bβ, hBβ, hβ, hβ1⟩ := exists_bump (-2) 2 1 (by norm_num) one_pos
    set H := 4 * Bβ * (4 ^ 2 * B) with hH
    have hH0 : 0 < H := by positivity
    set δ := B * M * ℓ / (2 * (CE * H)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hfin : {m : ℤ | δ ≤ ‖S m‖}.Finite := by
      have := (Metric.tendsto_nhds.mp (tendsto_cofinite S)) δ hδ0
      rw [Filter.eventually_cofinite] at this
      refine this.subset fun n hn => ?_
      simp only [dist_zero_right, not_lt, Set.mem_ofPred_eq] at hn ⊢
      exact hn
    set Q := ∑ m ∈ hfin.toFinset, ‖S m‖ with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set ε := min ℓ (B * M * ℓ / (2 * (16 * H * (Q + 1)))) with hε
    have hε0 : 0 < ε := lt_min hℓ (by positivity)
    have hεℓ : ε ≤ ℓ := min_le_left _ _
    have w := cut_window hβ hφ (by norm_num) hℓ y₀ ε hε0 4 (by norm_num) (by linarith)
    set f : ℝ → ℂ := fun x => β ((x - y₀) / ε) * φ x with hf
    have hl5 : ε * (2 - -2) ≤ 5 := by linarith
    obtain ⟨Φ, g1, g2, g3⟩ := hE f _ _ H 0 (by linarith) hl5 w
    have f0 : ∀ x ∉ Icc a (a + ℓ), f x = 0 := fun x hx => by
      simp only [hf]; rw [hφ.eq_zero x hx, mul_zero]
    have g2' := rebase Φ f a ℓ _ _ (by linarith) hl5 f0 w.eq_zero (fun x hx => by
      rw [g2 x hx]; simp)
    refine ⟨Φ, fun x hx hx' => by rw [g2' x hx, f0 x hx'], ?_, ?_⟩
    · refine glue F Φ φ f a ℓ hℓ1 hφ.eq_zero f0 g2' fun y hy hyF => ?_
      rw [hF y hy hyF]
      have : Ioo (y₀ - ε) (y₀ + ε) ∈ 𝓝 y₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [this] with x hx
      simp only [hf]
      rw [hβ1, one_mul]
      · rw [le_div_iff₀ hε0]; linarith [hx.1]
      · rw [div_le_iff₀ hε0]; linarith [hx.2]
    · refine norm_le_of_apply (by positivity) fun n => ?_
      have hs := hasSum_smul_apply Φ S n
      have cb : ∀ k : ℤ, ‖coeff Φ k‖ ≤ 16 * H * ε := by
        intro k
        have h1 := IsWindow.norm_integral_le (by linarith) w (0 - k)
        rw [g3 k, norm_mul]
        have h2 : ‖((2 * Real.pi)⁻¹ : ℂ)‖ ≤ 1 := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos]
          exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
        have h3 : 4 * H * (ε * (2 - -2)) / (1 + ε * (2 - -2) * |(0 - k : ℝ)|) ^ 2 ≤
            16 * H * ε := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 ≤ (1 + ε * (2 - -2) * |(0 - k : ℝ)|) ^ 2 :=
            one_le_pow₀ (by
              have : 0 ≤ ε * (2 - -2) * |(0 - k : ℝ)| := by positivity
              linarith)
          calc 4 * H * (ε * (2 - -2)) = 16 * H * ε * 1 := by ring
            _ ≤ _ := by gcongr
        have h4 := h1.trans h3
        push_cast at h4 ⊢
        calc _ ≤ 1 * (16 * H * ε) := mul_le_mul h2 h4 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      -- split `S` into its large and its small coefficients
      have pt : ∀ k : ℤ, ‖coeff Φ k * S (n - k)‖ ≤ ‖coeff Φ k‖ * δ +
          ∑ m ∈ hfin.toFinset, (if k = n - m then 16 * H * ε * ‖S m‖ else 0) := by
        intro k
        have nn : ∀ m ∈ hfin.toFinset, 0 ≤ (if k = n - m then 16 * H * ε * ‖S m‖ else 0) := by
          intro m _; split_ifs <;> positivity
        rw [norm_mul]
        by_cases hk : δ ≤ ‖S (n - k)‖
        · have hmem : n - k ∈ hfin.toFinset := by simpa using hk
          have h1 := Finset.single_le_sum nn hmem
          rw [ite_eq_left (by ring)] at h1
          have h2 : ‖coeff Φ k‖ * ‖S (n - k)‖ ≤ 16 * H * ε * ‖S (n - k)‖ :=
            mul_le_mul_of_nonneg_right (cb k) (norm_nonneg _)
          have h3 : 0 ≤ ‖coeff Φ k‖ * δ := by positivity
          linarith
        · have h1 : ‖coeff Φ k‖ * ‖S (n - k)‖ ≤ ‖coeff Φ k‖ * δ :=
            mul_le_mul_of_nonneg_left (not_le.mp hk).le (norm_nonneg _)
          linarith [Finset.sum_nonneg nn]
      have hb : HasSum (fun k : ℤ => ‖coeff Φ k‖ * δ +
          ∑ m ∈ hfin.toFinset, (if k = n - m then 16 * H * ε * ‖S m‖ else 0))
          (wnorm Φ * δ + ∑ m ∈ hfin.toFinset, 16 * H * ε * ‖S m‖) :=
        ((summable_norm_coeff Φ).hasSum.mul_right δ).add
          (hasSum_sum fun m _ => hasSum_ite_eq (n - m) _)
      have h1 := hs.tsum_eq ▸ tsum_of_norm_bounded hb pt
      refine h1.trans ?_
      rw [← Finset.mul_sum, ← hQ]
      have h2 : wnorm Φ * δ ≤ B * M * ℓ / 2 := by
        calc wnorm Φ * δ ≤ CE * H * δ := mul_le_mul_of_nonneg_right g1 hδ0.le
          _ = B * M * ℓ / 2 := by rw [hδ]; field_simp
      have h3 : 16 * H * ε * Q ≤ B * M * ℓ / 2 := by
        have h4 : ε ≤ B * M * ℓ / (2 * (16 * H * (Q + 1))) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h4
        have h5 : 0 ≤ H * ε := by positivity
        nlinarith
      linarith

end Uniq
