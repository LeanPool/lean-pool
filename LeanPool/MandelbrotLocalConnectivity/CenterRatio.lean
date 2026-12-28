/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterHeights
public import LeanPool.MandelbrotLocalConnectivity.NearRatio
public import LeanPool.MandelbrotLocalConnectivity.Chart
public import LeanPool.MandelbrotLocalConnectivity.FirstStep

/-! # The neighbor at the center, [Jas26b, Lemma 15.2]

The paper compares hyperbolic distances in `ℂ \ {0,1}`; here Schottky's theorem is applied along
three paths: down the arm of
the neighbor, across between the two lifted arms, and down the arm of `D_i`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Center
open MLC.Pick MLC.Near

/--
The based disks as coverings of `X = ℂ \ W`, and the internal coordinates of the basins at the
center.
-/
structure Basins {C : ℝ} (D : Data C) where
  /-- The periodically indexed points of the critical orbit. -/
  w : ℤ → ℂ
  /-- The based disk covering maps of the complement of the critical orbit. -/
  p : ℤ → ℂ → ℂ
  /--
  the inverse of the internal coordinate of `D_i`, normalized so that the arm is the image of `[0,
  1)`
  -/
  B : ℤ → ℂ → ℂ
  w_ne : ∀ i j, ¬((D.k * D.nm : ℕ) : ℤ) ∣ j - i → w j ≠ w i
  p_diff : ∀ i, DifferentiableOn ℂ (p i) (ball 0 1)
  /-- the based disk covers `X` -/
  p_ne : ∀ i j, ∀ z : ℂ, ‖z‖ < 1 → p i z ≠ w j
  /-- `D_i` and `D_{i+h}` have a common vertex -/
  p_h : ∀ i, p (i + D.h) = p i
  B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1)
  B_inj : ∀ i, InjOn (B i) (ball 0 1)
  B_zero : ∀ i, B i 0 = w i
  /-- `D_i` contains no other point of `W` -/
  B_ne : ∀ i j, ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → B i z ≠ w j
  /-- `x i` is the point of the lifted arm over internal modulus `1/2` -/
  p_x : ∀ i, p i (D.x i) = B i (1 / 2)

/-- down an arm: a function on the disk that omits `0, 1` off the center -/
lemma arm (hS : Schottky) (K : ℝ) :
    ∃ S : ℝ,
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 1 \ {0}) →
          (∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → g z ≠ 0 ∧ g z ≠ 1) →
            (‖g (1 / 1000)‖ ≤ K → ‖g (1 / 2)‖ ≤ S) ∧
              (‖g (1 / 2)‖ ≤ K → ‖g (1 / 1000)‖ ≤ S) :=
  by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨S, h⟩ := hS.along K (Real.log 2) (Real.log 1000) hl2
  refine ⟨S, fun g hg hne => ?_⟩
  have h2 : exp ((-Real.log 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]; push_cast; norm_num
  have h3 : exp ((-Real.log 1000 : ℝ) : ℂ) = 1 / 1000 := by
    rw [← ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]; push_cast; norm_num
  have hle : Real.log 2 ≤ Real.log 1000 :=
    Real.log_le_log (by norm_num)
      (by norm_num)
        -- the balls lie in the left half-plane
  have hball :
    ∀ x : ℂ,
      x.re ≤ -Real.log 2 →
        DifferentiableOn ℂ (fun ζ => g (exp ζ)) (ball x (Real.log 2)) ∧
          ∀ z ∈ ball x (Real.log 2), g (exp z) ≠ 0 ∧ g (exp z) ≠ 1 :=
    by
    intro x hx
    have hz : ∀ z ∈ ball x (Real.log 2), ‖exp z‖ < 1 := fun z hz =>
      by
      rw [norm_exp, Real.exp_lt_one_iff]
      have h4 := (abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_re] at h4; linarith [(abs_lt.1 h4).2]
    exact
      ⟨hg.comp differentiable_exp.differentiableOn fun z hz' =>
          ⟨by simpa using hz z hz', exp_ne_zero z⟩,
        fun z hz' => hne _ (hz z hz') (exp_ne_zero z)⟩
  have hseg :
    ∀ a b : ℝ,
      a ≤ -Real.log 2 →
        b ≤ -Real.log 2 → ∀ x ∈ segment ℝ (a : ℂ) (b : ℂ), x.re ≤ -Real.log 2 :=
    fun a b ha hb x hx =>
    (convex_halfSpace_re_le (-Real.log 2)).segment_subset (by simpa using ha)
      (by simpa using hb) hx
  have hd : ∀ a b : ℝ, |b - a| ≤ Real.log 1000 → ‖(b : ℂ) - a‖ ≤ Real.log 1000 :=
    fun a b h => by rw [← ofReal_sub, norm_real]; exact h
  constructor
  · intro hK
    have :=
      h (fun ζ => g (exp ζ)) (-Real.log 1000 : ℝ) (-Real.log 2 : ℝ)
        (hd _ _ (by rw [abs_of_nonneg (by linarith)]; linarith))
        (fun x hx => hball x (hseg _ _ (by linarith) le_rfl x hx))
        (by simp only [h3]; exact hK)
    simpa only [h2] using this
  · intro hK
    have :=
      h (fun ζ => g (exp ζ)) (-Real.log 2 : ℝ) (-Real.log 1000 : ℝ)
        (hd _ _ (by rw [abs_of_nonpos (by linarith)]; linarith))
        (fun x hx => hball x (hseg _ _ le_rfl (by linarith) x hx))
        (by simp only [h2]; exact hK)
    simpa only [h3] using this

variable {C : ℝ}

lemma not_dvd_h (D : Data C) (i : ℤ) : ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ i + D.h - i := by
  rintro ⟨q, hq⟩
  obtain ⟨m, hm⟩ := D.inv
  have h1 : (D.nm : ℤ) ≠ 0 := by have := D.nm_pos; exact_mod_cast this.ne'
  have h2 : D.ν' = D.k * q := by
    refine mul_right_cancel₀ h1 ?_
    push_cast at hq; linear_combination hq
  have h3 : (D.k : ℤ) ∣ 1 := ⟨D.ν * q - m, by rw [h2] at hm; linear_combination -hm⟩
  have h4 := Int.le_of_dvd one_pos h3
  have := D.two_le
  omega

/-- the points of the arms at internal modulus `1/1000` are close to the centers -/
lemma close {D : Data C} (P : Basins D) (i j : ℤ) (hij : ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ j - i) :
    ‖P.B i (1 / 1000) - P.w i‖ ≤ 1 / 100 * ‖P.w j - P.w i‖ := by
  have h1 := MLC.Koebe.growth (P.B_diff i) (P.B_inj i) (z := 1 / 1000) (by norm_num)
  have h2 : ‖deriv (P.B i) 0‖ ≤ 4 * ‖P.w j - P.w i‖ := by
    have h3 := MLC.Chart.Koebe.quarter_unit MLC.koebe (P.B_diff i) (P.B_inj i)
    by_contra! h4
    obtain ⟨z, hz, hz1⟩ := h3 (show P.w j ∈ _ by rw [mem_ball_iff_norm, P.B_zero]; linarith)
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [P.B_zero] at hz1; exact P.w_ne i j hij hz1.symm
    · exact P.B_ne i j z (by simpa using hz) hz0 hz1
  have h3 : ‖(1 / 1000 : ℂ)‖ = 1 / 1000 := by norm_num
  rw [P.B_zero, h3] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [norm_nonneg (P.w j - P.w i)]

/-- across between the points over internal modulus `1/2` of two neighboring arms -/
lemma across (hS : Schottky) (hC : 1 ≤ C) (K : ℝ) :
    ∃ S : ℝ,
      ∀ (D : Data C) (i : ℤ) (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball 0 1) →
          (∀ z : ℂ, ‖z‖ < 1 → f z ≠ 0 ∧ f z ≠ 1) →
            ‖f (D.x (i + D.h))‖ ≤ K → ‖f (D.x i)‖ ≤ S :=
  by
  obtain ⟨C₉, hC₉, h69⟩ := Data.lemma_6_9a hC
  obtain ⟨C₃, hC₃, hgap⟩ := Data.gap hC
  obtain ⟨S₂, H₂⟩ := hS.along K (1 / C₉) (2 * C₉ + C₃) (by positivity)
  refine ⟨S₂, fun D i f hf hf1 hK => ?_⟩
  have hk0 := D.k_pos
  have hkc : (D.k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  set r := 1 - 1 / (C₉ * D.k) with hr
  have hx1 : ‖D.x (i + D.h)‖ ≤ r := by linarith [(h69 D (i + D.h)).1]
  have hx2 : ‖D.x i‖ ≤ r := by linarith [(h69 D i).1]
  have hlen : ‖D.x i - D.x (i + D.h)‖ ≤ (2 * C₉ + C₃) / D.k :=
    by
    have e :
      D.x i - D.x (i + D.h) =
        (D.x i - D.η i) + (D.η i - D.η (i + D.h)) - (D.x (i + D.h) - D.η (i + D.h)) :=
      by ring
    have h3 : ‖D.η i - D.η (i + D.h)‖ ≤ C₃ / D.k :=
      by
      have e0 : D.η i = D.η (i + 0 * D.h) := by simp
      have e1 : D.η (i + D.h) = D.η (i + 1 * D.h) := by simp
      rw [e0, e1, D.t_eq, D.t_eq]
      have h5 := Data.chord_le_arc (D.t i 0) (D.t i 1)
      rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at h5
      exact h5.trans (by simpa using hgap D i 0)
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h4 := norm_add_le (D.x i - D.η i) (D.η i - D.η (i + D.h))
    have h5 := (h69 D i).2.2.2
    have h6 := (h69 D (i + D.h)).2.2.2
    have : (2 * C₉ + C₃) / D.k = C₉ / D.k + C₃ / D.k + C₉ / D.k := by ring
    rw [this]; linarith
  have hin :
    ∀ v ∈ segment ℝ ((D.k : ℂ) * D.x (i + D.h)) (D.k * D.x i),
      ∀ z ∈ ball v (1 / C₉), ‖z / D.k‖ < 1 :=
    by
    intro v hv z hz
    have h3 : ‖v‖ ≤ D.k * r :=
      by
      have := (convex_closedBall (0 : ℂ) (D.k * r)).segment_subset
        (x := (D.k : ℂ) * D.x (i + D.h)) (y := D.k * D.x i) (by
          rw [mem_closedBall_zero_iff, norm_mul, norm_natCast];
            exact mul_le_mul_of_nonneg_left hx1 hk0.le)
          (by
            rw [mem_closedBall_zero_iff, norm_mul, norm_natCast]
            exact mul_le_mul_of_nonneg_left hx2 hk0.le)
          hv
      simpa using this
    have h4 := mem_ball_iff_norm.1 hz
    have h5 : ‖z‖ < D.k := by
      have h6 := norm_add_le (z - v) v
      rw [sub_add_cancel] at h6
      have h7 : (D.k : ℝ) * r + 1 / C₉ = D.k := by rw [hr]; field_simp; ring
      linarith
    rw [norm_div, norm_natCast, div_lt_one hk0]; exact h5
  have h3 :=
    H₂ (fun v => f (v / D.k)) ((D.k : ℂ) * D.x (i + D.h)) (D.k * D.x i)
      (by
        rw [← mul_sub, norm_mul, norm_natCast]
        calc
          _ ≤ (D.k : ℝ) * ((2 * C₉ + C₃) / D.k) := mul_le_mul_of_nonneg_left hlen hk0.le
          _ = _ := by field_simp)
      (fun v hv => ⟨fun z hz => ?_, fun z hz => hf1 _ (hin v hv z hz)⟩)
      (by simp only [mul_div_cancel_left₀ _ hkc]; exact hK)
  · simp only [mul_div_cancel_left₀ _ hkc] at h3; exact h3
  · have h5 : DifferentiableAt ℂ f (z / D.k) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (by simpa using hin v hv z hz))
    exact (h5.comp z (differentiableAt_id.div_const _)).differentiableWithinAt

/-- **[Jas26b, Lemma 15.2]** -/
theorem lemma_15_2 (hS : Schottky) (hC : 1 ≤ C) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (D : Data C) (P : Basins D)
    (i j : ℤ),
    ¬ ((D.k * D.nm : ℕ) : ℤ) ∣ j - i → ‖P.w (i + D.h) - P.w i‖ ≤ C₀ * ‖P.w j - P.w i‖ := by
  obtain ⟨S₁, H₁⟩ := arm hS 2
  obtain ⟨S₂, H₂⟩ := across hS hC S₁
  obtain ⟨S₃, H₃⟩ := arm hS S₂
  refine ⟨max 1 S₃, by positivity, fun D P i j hij => ?_⟩
  have hk0 := D.k_pos
  have hkc : (D.k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  set δ := P.w (i + D.h) - P.w i with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 (P.w_ne _ _ (not_dvd_h D i))
  have hδn : 0 < ‖δ‖ := norm_pos_iff.2 hδ0
  -- `g z = δ / (z - w_i)` omits `0, 1` on `X`
  set g : ℂ → ℂ := fun z => δ / (z - P.w i) with hg
  have hg01 : ∀ z, z ≠ P.w i → z ≠ P.w (i + D.h) → g z ≠ 0 ∧ g z ≠ 1 := fun z h1 h2 => by
    have h3 := sub_ne_zero.2 h1
    refine ⟨div_ne_zero hδ0 h3, fun h => h2 ?_⟩
    simp only [hg] at h
    rw [div_eq_one_iff_eq h3] at h
    linear_combination -h
  have hgd : ∀ z, z ≠ P.w i → DifferentiableAt ℂ g z := fun z h =>
    (differentiableAt_const δ).div (differentiableAt_id.sub_const _) (sub_ne_zero.2 h)
  have hBd : ∀ l, DifferentiableOn ℂ (fun z => g (P.B l z)) (ball 0 1 \ {0}) := fun l z hz =>
    ((hgd _ (P.B_ne l i z (by simpa using hz.1) hz.2)).comp_differentiableWithinAt z
      ((P.B_diff l z hz.1).mono sdiff_subset))
  -- first path
  have h1 : ‖g (P.B (i + D.h) (1 / 2))‖ ≤ S₁ := by
    refine (H₁ (fun z => g (P.B (i + D.h) z)) (hBd _) fun z hz hz0 => hg01 _ (P.B_ne _ _ z hz hz0)
        (P.B_ne _ _ z hz hz0)).1 ?_
    have h2 := close P (i + D.h) i (by
      intro h; exact not_dvd_h D i (by have := (dvd_neg (α := ℤ)).2 h; rwa [neg_sub] at this))
    have h3 : ‖P.w i - P.w (i + D.h)‖ = ‖δ‖ := by rw [hδ, norm_sub_rev]
    rw [h3] at h2
    have h4 : ‖δ‖ / 2 ≤ ‖P.B (i + D.h) (1 / 1000) - P.w i‖ := by
      have := norm_sub_le (P.B (i + D.h) (1 / 1000) - P.w i) (P.B (i + D.h) (1 / 1000)
          - P.w (i + D.h))
      rw [show P.B (i + D.h) (1 / 1000) - P.w i - (P.B (i + D.h) (1 / 1000) - P.w (i + D.h)) =
          δ by rw [hδ]; ring] at this
      linarith
    simp only [hg]
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  -- second path
  have h2 : ‖g (P.B i (1 / 2))‖ ≤ S₂ := by
    have h3 := H₂ D i (fun z => g (P.p i z)) (fun z hz => (hgd _ (P.p_ne i i z (by simpa using
        hz))).comp_differentiableWithinAt z
      (P.p_diff i z hz)) (fun z hz => hg01 _ (P.p_ne i i z hz) (P.p_ne i _ z hz)) (by
      rw [← P.p_h i, P.p_x]; exact h1)
    simp only [P.p_x] at h3; exact h3
  -- third path
  have h3 : ‖g (P.B i (1 / 1000))‖ ≤ S₃ :=
    (H₃ (fun z => g (P.B i z)) (hBd _) fun z hz hz0 => hg01 _ (P.B_ne _ _ z hz hz0)
        (P.B_ne _ _ z hz hz0)).2 h2
  have h4 := close P i j hij
  have h5 : 0 < ‖P.B i (1 / 1000) - P.w i‖ := norm_pos_iff.2 (sub_ne_zero.2 (P.B_ne i i _ (by
      norm_num) (by norm_num)))
  simp only [hg] at h3
  rw [norm_div, div_le_iff₀ h5] at h3
  have h6 : S₃ ≤ max 1 S₃ := le_max_right _ _
  have h7 : 0 < max 1 S₃ := by positivity
  calc ‖δ‖ ≤ S₃ * ‖P.B i (1 / 1000) - P.w i‖ := h3
    _ ≤ max 1 S₃ * ‖P.B i (1 / 1000) - P.w i‖ := mul_le_mul_of_nonneg_right h6 h5.le
    _ ≤ max 1 S₃ * ‖P.w j - P.w i‖ := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (P.w j -
        P.w i)]) h7.le

end MLC.Center
