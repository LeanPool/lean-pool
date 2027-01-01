/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Algebra.Order.Chebyshev
public import LeanPool.MandelbrotLocalConnectivity.CenterGain

/-! # Radial gain, heights and gaps at the center, [Jas26b, Lemmas 6.7 and 6.8]

Distances are expressed by `E u = (1 + |u|) / (1 - |u|) = exp (d(0,u))`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Center.Data
open MLC.Pick
variable {C : ℝ} (D : Data C)

/-- the return -/
abbrev R (i : ℤ) : ℂ → ℂ := D.I i (D.k * D.nm)

lemma dslope_facts (i : ℤ) :
    DifferentiableOn ℂ (dslope (D.R i) 0) (ball 0 1) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ‖dslope (D.R i) 0 z‖ ≤ 1) ∧
        ∀ u, D.R i u = u * dslope (D.R i) 0 u :=
  by
  refine
    ⟨(Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 (D.diff _ _), fun z hz =>
      ?_, fun u => ?_⟩
  · have :=
      norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) (D.diff i (D.k * D.nm))
        (fun z hz => by
          rw [D.zero, mem_closedBall_zero_iff]
          exact (D.maps _ _ z (by simpa using hz)).le)
        (z := z) (by simpa using hz)
    simpa using this
  · have := sub_smul_dslope (D.R i) 0 u
    rw [show D.R i 0 = 0 from D.zero _ _, sub_zero, sub_zero, smul_eq_mul] at this;
    exact this.symm

/-- the defect on the whole circle `|u| = 1 - a/k` -/
theorem defect_circle (hC : 1 ≤ C) {a : ℝ} (ha : 1 ≤ a) : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧ ∀ (D : Data
    C) (i : ℤ), 2 * a ≤ D.k →
    ∀ u : ℂ, ‖u‖ = 1 - a / D.k → ‖dslope (D.R i) 0 u‖ ≤ 1 - c₂ / D.k := by
  obtain ⟨C₃, hC₃, hgap⟩ := gap hC
  obtain ⟨c₁, hc₁, hc₁', hd⟩ := defect_end hC ha
  set T := C₃ ^ 2 / a ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨c₁ / (2 + 4 * T), by positivity, by rw [div_le_one (by positivity)]; linarith,
      fun D i hak u hu => ?_⟩
  have hk0 := D.k_pos
  have hak1 : a / D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hak0 : 0 < a / D.k := by positivity
  set r := 1 - a / (D.k : ℝ) with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  obtain ⟨hG, hG1, hRG⟩ := D.dslope_facts i
  set G := dslope (D.R i) 0 with hGdef
  obtain ⟨s, hs⟩ := D.exists_end (hgap D) i (w := u / r) (by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, hu, div_self hr0.ne'])
  set u₀ : ℂ := (r : ℂ) * D.η (i + s * D.h) with hu₀
  have hu₀n : ‖u₀‖ = r := ray (D.norm_η _) hr0
  have h1 : ‖G u₀‖ ≤ 1 - c₁ / D.k := by
    have h2 := hd D (i + s * D.h) hak
    rw [D.I_h] at h2
    change ‖D.R i u₀‖ ≤ _ at h2
    rw [hRG, norm_mul, hu₀n, mul_comm] at h2
    exact le_of_mul_le_mul_right h2 hr0
  have hck : 0 < c₁ / D.k := by positivity
  have h1' : ‖G u₀‖ < 1 := by linarith
  have hul : ‖u‖ < 1 := by rw [hu]; exact hr1
  have hu₀l : ‖u₀‖ < 1 := by rw [hu₀n]; exact hr1
  have h3 : ‖G u‖ < 1 := lt_of_le hG hG1 hu₀l h1' hul
  have h4 : ‖u₀ - u‖ ≤ C₃ / D.k := by
    have e1 : u₀ - u = -((r : ℂ) * (u / r - D.η (i + s * D.h))) := by rw [hu₀]; field_simp; ring
    rw [e1, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1.le).trans hs
  have hp : a / D.k ≤ 1 - r ^ 2 := by nlinarith
  have h5 := pick' hG hG1 hu₀l hul
  rw [hu₀n, hu] at h5
  have hP := mul_nonneg (pos h1').le (pos h3).le
  have h6 : ‖G u₀ - G u‖ ^ 2 ≤ T * ((1 - ‖G u₀‖ ^ 2) * (1 - ‖G u‖ ^ 2)) := by
    have h7 : ‖G u₀ - G u‖ ^ 2 * (a / D.k * (a / D.k)) ≤
        T * ((1 - ‖G u₀‖ ^ 2) * (1 - ‖G u‖ ^ 2)) * (a / D.k * (a / D.k)) := by
      calc _ ≤ ‖G u₀ - G u‖ ^ 2 * ((1 - r ^ 2) * (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hp hp hak0.le (hak0.le.trans hp)) (sq_nonneg _)
        _ ≤ ‖u₀ - u‖ ^ 2 * ((1 - ‖G u₀‖ ^ 2) * (1 - ‖G u‖ ^ 2)) := h5
        _ ≤ (C₃ / D.k) ^ 2 * ((1 - ‖G u₀‖ ^ 2) * (1 - ‖G u‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h4 2) hP
        _ = _ := by rw [hT]; field_simp
    exact le_of_mul_le_mul_right h7 (by positivity)
  have h8 := defect_le h1' h3 hT0 h6
  have h9 : c₁ / (2 + 4 * T) / D.k ≤ 1 - ‖G u‖ := by
    rw [div_right_comm, div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **[Jas26b, Lemma 6.7(a)]**, with `q = exp (-ϖ_a)` -/
theorem lemma_6_7a (hC : 1 ≤ C) {a : ℝ} (ha : 1 ≤ a) :
    ∃ q : ℝ,
      0 < q ∧
        q < 1 ∧
          ∀ (D : Data C) (i : ℤ),
            2 * a ≤ D.k → ∀ u : ℂ, ‖u‖ < 1 → 1 - a / D.k ≤ ‖u‖ → E (D.R i u) ≤ q * E u :=
  by
  obtain ⟨c, hc, hc1, hd⟩ := defect_circle hC ha
  refine
    ⟨a / (a + c / 2), by positivity, by rw [div_lt_one (by positivity)]; linarith,
      fun D i hak u hu hur => ?_⟩
  have hk0 := D.k_pos
  have hak1 : a / D.k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hak0 : 0 < a / D.k := by positivity
  set r := 1 - a / (D.k : ℝ) with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hu0 : 0 < ‖u‖ := hr0.trans_le hur
  obtain ⟨-, -, hRG⟩ := D.dslope_facts i
  set t := r / ‖u‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hu0]; exact hur
  have hv : ‖(t : ℂ) * u‖ = r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hu0.ne']
  have hvl : ‖(t : ℂ) * u‖ < 1 := by rw [hv]; exact hr1
  have h1 : ‖D.R i (t * u)‖ ≤ (1 - c / D.k) * r :=
    by
    rw [hRG, norm_mul, hv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd D i hak _ hv) hr0.le
  have hck : 0 < c / D.k := by positivity
  have hs1 : (1 - c / D.k) * r < 1 := by nlinarith
  have h2 := (E_le_iff (D.maps i _ _ hvl) hs1).2 h1
  have h3 : E (D.R i (t * u)) ≤ a / (a + c / 2) * E (t * u) :=
    by
    refine h2.trans ?_
    have h4 : (a + c / 2) / D.k ≤ 1 - (1 - c / D.k) * r :=
      by
      have : (a + c / 2) / D.k = a / D.k + c / D.k / 2 := by ring
      rw [this]; nlinarith
    have h5 : 1 + (1 - c / D.k) * r ≤ 1 + r := by nlinarith
    calc
      (1 + (1 - c / D.k) * r) / (1 - (1 - c / D.k) * r) ≤ (1 + r) / ((a + c / 2) / D.k) :=
        div_le_div₀ (by linarith) h5 (by positivity) h4
      _ = a / (a + c / 2) * ((1 + r) / (a / D.k)) := by field_simp
      _ = _ := by rw [E, hv, hr]; ring_nf
  have h6 := E_ratio (f := D.R i) (D.diff i (D.k * D.nm)) (D.maps i (D.k * D.nm)) hu ht0 ht1
  have h7 := E_pos hvl
  have h8 := E_pos hu
  refine le_of_mul_le_mul_right (h6.trans ?_) h7
  calc
    _ ≤ a / (a + c / 2) * E (t * u) * E u := mul_le_mul_of_nonneg_right h3 h8.le
    _ = _ := by ring

/-- **[Jas26b, Lemma 6.7(b)]** -/
theorem lemma_6_7b (hC : 1 ≤ C) :
    ∃ c₇ : ℝ,
      0 < c₇ ∧
        c₇ ≤ 1 ∧
          ∀ (D : Data C) (i : ℤ) (u : ℂ),
            ‖u‖ ≤ 1 - 1 / D.k → ‖D.R i u‖ ≤ (1 - c₇ / D.k) * ‖u‖ :=
  by
  obtain ⟨c, hc, hc1, hd⟩ := defect_circle hC le_rfl
  refine ⟨c, hc, hc1, fun D i u hu => ?_⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (D.k : ℝ) := by positivity
  obtain ⟨hG, -, hRG⟩ := D.dslope_facts i
  set r := 1 - 1 / (D.k : ℝ) with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  rw [hRG, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine
    norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball ?_ ?_
      (by rw [closure_ball _ hr0.ne']; simpa using hu)
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr0.ne']; exact hG.mono (closedBall_subset_ball hr1)
  · intro w hw
    rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hw
    exact hd D i (by linarith) w hw

/-! ### Lemma 6.8 -/

lemma one_le_E {u : ℂ} (hu : ‖u‖ < 1) : 1 ≤ E u := by
  rw [E, le_div_iff₀ (by linarith)]; linarith [norm_nonneg u]

lemma iter_lt (i : ℤ) (j : ℕ) : ‖(D.R i)^[j] (D.x i)‖ < 1 := by
  induction j with
  | zero => exact D.norm_x i
  | succ j ih => rw [Function.iterate_succ_apply']; exact D.maps _ _ _ ih

lemma E_iter (i : ℤ) (N : ℕ) :
    E (D.x i) ≤ E ((D.R i)^[N] (D.x i)) * Real.exp (∑ j ∈ Finset.range N, D.ℓ i j) := by
  induction N with
  | zero => simp
  | succ N
    ih =>
    refine
      ih.trans
        ((mul_le_mul_of_nonneg_right (D.step i N)
              (Real.exp_pos (∑ j ∈ Finset.range N, D.ℓ i j)).le).trans_eq
          ?_)
    rw [Finset.sum_range_succ, Real.exp_add]; ring

/-- the number of steps until the disk `D₁`, and the bound that Cauchy-Schwarz gives -/
lemma steps {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h67 : ∀ i, ∀ u : ℂ, ‖u‖ < 1 → 1 - 1 / D.k ≤ ‖u‖ → E (D.R i u) ≤ q * E u) (i : ℤ) :
    ∃ N : ℕ,
      ∀ A : ℝ,
        0 ≤ A →
          ∑ j ∈ Finset.range N, D.ℓ i j ^ 2 ≤ A →
            E (D.x i) ≤ 2 * D.k * Real.exp (A / -Real.log q + A + 1) :=
  by
  classical
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  set w := -Real.log q with hw
  have hw0 : 0 < w := neg_pos.2 (Real.log_neg hq0 hq1)
  have hlow :
    ∀ N : ℕ,
      (∀ j < N, 1 - 1 / D.k ≤ ‖(D.R i)^[j] (D.x i)‖) →
        E ((D.R i)^[N] (D.x i)) ≤ q ^ N * E (D.x i) :=
    by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro h
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact
        (h67 i _ (D.iter_lt i N) (h N (Nat.lt_succ_self _))).trans
          (mul_le_mul_of_nonneg_left (ih fun j hj => h j (by omega)) hq0.le)
  have hex : ∃ N : ℕ, ‖(D.R i)^[N] (D.x i)‖ < 1 - 1 / D.k :=
    by
    by_contra! h
    have h1 : Tendsto (fun N : ℕ => q ^ N * E (D.x i)) atTop (𝓝 (0 * E (D.x i))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
    rw [zero_mul] at h1
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds one_pos)).exists
    linarith [one_le_E (D.iter_lt i N), hlow N fun j _ => h j]
  refine ⟨Nat.find hex, fun A hA hsum => ?_⟩
  set N := Nat.find hex with hN
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (D.k : ℝ) := by positivity
  have hr1 : 1 - 1 / (D.k : ℝ) < 1 := by linarith
  have hval : (1 + (1 - 1 / (D.k : ℝ))) / (1 - (1 - 1 / (D.k : ℝ))) = 2 * D.k - 1 := by
    field_simp; ring
  have hEN : E ((D.R i)^[N] (D.x i)) ≤ 2 * D.k - 1 := by
    rw [← hval]; exact (E_le_iff (D.iter_lt i N) hr1).2 (Nat.find_spec hex).le
  have hQ := D.E_iter i N
  set S := ∑ j ∈ Finset.range N, D.ℓ i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => D.ℓ_nonneg i j
  have hk1 : 0 < 2 * (D.k : ℝ) - 1 := by linarith
  have hE0 := E_pos (D.norm_x i)
  have hE1 : E (D.x i) ≤ (2 * D.k - 1) * Real.exp S :=
    hQ.trans (mul_le_mul_of_nonneg_right hEN (Real.exp_pos _).le)
  set s := Real.log (E (D.x i) / (2 * D.k - 1)) with hs
  have hsE : E (D.x i) = (2 * D.k - 1) * Real.exp s := by
    rw [hs, Real.exp_log (by positivity)]; field_simp
  have hsS : s ≤ S := by
    rw [hsE] at hE1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_left hE1 hk1)
  have hmain : s ≤ A / w + A + 1 :=
    by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have : S = 0 := by rw [hS, h0]; simp
      have : 0 ≤ A / w := by positivity
      linarith
    · -- the number of steps
      have h2 : 2 * (D.k : ℝ) - 1 ≤ E ((D.R i)^[N - 1] (D.x i)) :=
        by
        have h3 : 1 - 1 / (D.k : ℝ) ≤ ‖(D.R i)^[N - 1] (D.x i)‖ :=
          not_lt.1 (Nat.find_min hex (m := N - 1) (by omega))
        have h4 := D.iter_lt i (N - 1)
        rw [← hval, E]
        exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
      have h3 := h2.trans (hlow (N - 1) fun j hj => not_lt.1 (Nat.find_min hex (by omega)))
      have h4 : (N - 1 : ℝ) * w ≤ s := by
        rw [hsE] at h3
        have h5 : 1 ≤ q ^ (N - 1) * Real.exp s :=
          by
          refine le_of_mul_le_mul_left (a := 2 * (D.k : ℝ) - 1) ?_ hk1
          rw [mul_one]; exact h3.trans_eq (by ring)
        have h6 := Real.log_le_log one_pos h5
        rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
          Real.log_exp, Nat.cast_sub h0, Nat.cast_one] at h6
        rw [hw]; linarith
      have hs0 : 0 ≤ s :=
        le_trans
          (mul_nonneg
            (by
              have : (1 : ℝ) ≤ N := by exact_mod_cast h0
              linarith)
            hw0.le)
          h4
      have h5 : (N : ℝ) ≤ s / w + 1 :=
        by
        have : (N : ℝ) - 1 ≤ s / w := by rw [le_div_iff₀ hw0]; exact h4
        linarith
      have h6 : S ^ 2 ≤ N * A :=
        by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j => D.ℓ i j)
        rw [Finset.card_range] at this
        exact this.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
      have h7 : s ^ 2 ≤ (s / w + 1) * A :=
        (pow_le_pow_left₀ hs0 hsS 2).trans (h6.trans (mul_le_mul_of_nonneg_right h5 hA))
      by_contra! h8
      have h9 : s * (A + 1) < s * (s - A / w) :=
        by
        have : 0 ≤ A / w := by positivity
        exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have h10 : (s / w + 1) * A = s * (A / w) + A := by ring
      have h11 : 1 ≤ s := by
        have : 0 ≤ A / w := by positivity
        linarith
      nlinarith
  rw [hsE]
  exact
    mul_le_mul (by linarith) (Real.exp_le_exp.2 hmain) (Real.exp_pos _).le (by positivity)

/-- **[Jas26b, Lemma 6.8]**: gaps, distances of ends and heights are comparable to `1/k` -/
theorem lemma_6_8 (hC : 1 ≤ C) : ∃ C₈ : ℝ, 1 ≤ C₈ ∧ ∀ D : Data C,
    (∀ i r : ℤ, 1 / (C₈ * D.k) ≤ D.t i (r + 1) - D.t i r ∧ D.t i (r + 1) - D.t i r ≤ C₈ / D.k) ∧
    (∀ i r : ℤ, 0 < r → r < D.k → 1 / (C₈ * D.k) ≤ ‖D.η i - D.η (i + r * D.h)‖) ∧
    ∀ i, 1 / (C₈ * D.k) ≤ D.y i ∧ D.y i ≤ C₈ / D.k := by
  classical
  obtain ⟨C₃, hC₃, hgap⟩ := gap hC
  obtain ⟨q, hq0, hq1, h67⟩ := lemma_6_7a hC le_rfl
  have hC0 : 0 < C := by linarith
  set M := Real.exp (C / -Real.log q + C + 1) with hM
  have hw0 : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set B := 80 * C * M with hB
  have hB1 : 1 ≤ B := by nlinarith
  refine ⟨C * B + 2 * C * C₃, by nlinarith, fun D => ?_⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have hn := D.n_pos
  choose N hN using D.steps hq0 hq1 (fun i => h67 D i (by linarith))
  -- a good arm
  obtain ⟨i₀, hi₀⟩ : ∃ i : ℤ, ∑ j ∈ Finset.range (N i), D.ℓ i j ^ 2 ≤ C := by
    set J := (Finset.range (D.k * D.nm)).sup fun i => N i with hJ
    by_contra! h
    have h1 : ∑ _i ∈ Finset.range (D.k * D.nm), C <
        ∑ i ∈ Finset.range (D.k * D.nm), ∑ j ∈ Finset.range J, D.ℓ i j ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hn⟩ fun i hi => (h i).trans_le ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ => sq_nonneg _
      exact Finset.le_sup (f := fun i : ℕ => N i) hi
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith [D.area J]
  have hy0 : 2 / (B * D.k) ≤ D.y i₀ := by
    refine le_trans ?_ (D.height i₀)
    have h1 := hN i₀ C hC0.le hi₀
    have h2 := E_pos (D.norm_x i₀)
    calc 2 / (B * D.k) = 1 / (C * (20 * (2 * D.k * M))) := by rw [hB]; field_simp; norm_num
      _ ≤ 1 / (20 * (2 * D.k * M)) :=
        one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hC)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hy1 : ∀ i, 1 / (B * D.k) ≤ D.y i := fun i => by
    have h1 := D.y_le i i₀
    have : 2 / (B * D.k) = 2 * (1 / (B * D.k)) := by ring
    linarith
  have hchord : ∀ i r : ℤ, 0 < r → r < D.k → 1 / (C * B * D.k) ≤ ‖D.η i - D.η (i + r * D.h)‖ := by
    intro i r h0 h1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h2 := D.horo i r h0 h1
    have h3 : 1 / (B * D.k) * (1 / (B * D.k)) ≤ D.y i * D.y (i + r * D.h) :=
      mul_le_mul (hy1 _) (hy1 _) (by positivity) (D.y_pos _).le
    have h4 : 1 / (B * D.k) * (1 / (B * D.k)) ≤ C * ‖D.η i - D.η (i + r * D.h)‖ ^ 2 := h3.trans h2
    have h5 : (1 / (C * B * D.k)) ^ 2 = 1 / (B * D.k) * (1 / (B * D.k)) / C ^ 2 := by field_simp
    rw [h5, div_le_iff₀ (by positivity)]
    have h6 : C ≤ C ^ 2 := by nlinarith
    calc _ ≤ _ := h4
      _ ≤ C ^ 2 * ‖D.η i - D.η (i + r * D.h)‖ ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ = _ := mul_comm _ _
  set K := C * B + 2 * C * C₃ with hK
  have hKB : C * B ≤ K := by rw [hK]; linarith [show 0 ≤ 2 * C * C₃ by positivity]
  have hK0 : 0 < K := by positivity
  have hlow : 1 / (K * D.k) ≤ 1 / (C * B * D.k) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hKB hk0.le)
  have h1k : (1 : ℤ) < D.k := by exact_mod_cast D.two_le
  refine ⟨fun i r => ⟨?_, ?_⟩, fun i r h0 h1 => hlow.trans (hchord i r h0 h1), fun i => ⟨?_, ?_⟩⟩
  · have h1 := hchord (i + r * D.h) 1 one_pos h1k
    rw [show i + r * D.h + 1 * D.h = i + (r + 1) * D.h by ring, D.t_eq, D.t_eq] at h1
    have h2 := chord_le_arc (D.t i r) (D.t i (r + 1))
    rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at h2
    exact hlow.trans (h1.trans h2)
  · refine (hgap D i r).trans (div_le_div_of_nonneg_right ?_ hk0.le)
    have : 0 ≤ C * B := by positivity
    nlinarith
  · refine le_trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right ?_ hk0.le)) (hy1 i)
    nlinarith [show 0 ≤ 2 * C * C₃ by positivity]
  · have h1 := D.horo i 1 one_pos h1k
    have h2 := D.y_le (i + 1 * D.h) i
    have h3 := D.y_pos i
    have h4 : ‖D.η i - D.η (i + 1 * D.h)‖ ≤ C₃ / D.k := by
      have e0 : D.η i = D.η (i + 0 * D.h) := by simp
      rw [e0, D.t_eq, D.t_eq]
      have h5 := chord_le_arc (D.t i 0) (D.t i 1)
      rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at h5
      exact h5.trans (by simpa using hgap D i 0)
    have h5 : D.y i ^ 2 ≤ (2 * C * (C₃ / D.k)) ^ 2 := by
      have h6 : D.y i * D.y i ≤ 2 * (D.y i * D.y (i + 1 * D.h)) := by nlinarith
      have h7 : C * ‖D.η i - D.η (i + 1 * D.h)‖ ^ 2 ≤ C * (C₃ / D.k) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) hC0.le
      have h8 : 2 * C ≤ (2 * C) ^ 2 := by nlinarith
      calc D.y i ^ 2 = D.y i * D.y i := sq _
        _ ≤ 2 * (C * (C₃ / D.k) ^ 2) := by linarith
        _ = 2 * C * (C₃ / D.k) ^ 2 := by ring
        _ ≤ (2 * C) ^ 2 * (C₃ / D.k) ^ 2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
        _ = _ := by ring
    refine (le_of_sq_le_sq h5 (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [hK]; linarith [show 0 ≤ C * B by positivity]) hk0.le

/--
**[Jas26b, Lemma 6.9(a)]**: the point over internal modulus `1/2` has deficit of the order `1/k`
and lies within `C/k` of
its end. -/
theorem lemma_6_9a (hC : 1 ≤ C) :
    ∃ C₉ : ℝ,
      1 ≤ C₉ ∧
        ∀ (D : Data C) (i : ℤ),
          1 / (C₉ * D.k) ≤ 1 - ‖D.x i‖ ∧
            1 - ‖D.x i‖ ≤ C₉ / D.k ∧
              1 / (C₉ * D.k) ≤ ‖D.x i - D.η i‖ ∧ ‖D.x i - D.η i‖ ≤ C₉ / D.k :=
  by
  obtain ⟨C₈, hC₈, h68⟩ := lemma_6_8 hC
  set Q := 110 * (1 + C₈) + C₈ with hQ
  have hQ1 : 1 ≤ Q := by linarith
  refine
    ⟨5 * C₈ * Q ^ 2 + 20 * C₈, by nlinarith [show 0 ≤ C₈ * Q ^ 2 by positivity], fun D i =>
      ?_⟩
  set K := 5 * C₈ * Q ^ 2 + 20 * C₈ with hK
  have hk0 := D.k_pos
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast (by have := D.two_le; omega : 1 ≤ D.k)
  obtain ⟨-, -, h1⟩ := h68 D
  obtain ⟨hy1, hy2⟩ := h1 i
  have hy := D.y_pos i
  have hY : D.y i ≤ C₈ := hy2.trans (div_le_self (by linarith) hk1)
  have hd := D.dist_x i
  have he := D.deficit_x i
  have hz1 := D.Zy_im i
  have hz2 : ‖D.Z i + Complex.I * D.y i‖ ≤ Q :=
    by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]
    linarith [D.Z_bound i hY]
  set A := ‖D.Z i + Complex.I * D.y i‖ with hA
  have hx := D.norm_x i
  have hx0 := norm_nonneg (D.x i)
  have hK0 : 0 < K := by positivity
  have hmono : 1 / (K * D.k) ≤ 1 / (5 * Q ^ 2) * (1 / (C₈ * D.k)) :=
    by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc
      5 * Q ^ 2 * (C₈ * D.k) = 5 * C₈ * Q ^ 2 * D.k := by ring
      _ ≤ K * D.k := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hk0.le
  have hlow : 1 / (K * D.k) ≤ 1 - ‖D.x i‖ :=
    by
    have h2 : 4 * D.y i * (1 / 10) ≤ (1 - ‖D.x i‖ ^ 2) * Q ^ 2 :=
      by
      have h3 : 0 ≤ 1 - ‖D.x i‖ ^ 2 := by nlinarith
      calc
        _ ≤ 4 * D.y i * (D.Z i).im := mul_le_mul_of_nonneg_left (D.Z_im i) (by positivity)
        _ = _ := he.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz2 2) h3
    have h3 : 1 / (5 * Q ^ 2) * D.y i ≤ 1 - ‖D.x i‖ :=
      by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h4 : 1 - ‖D.x i‖ ^ 2 ≤ 2 * (1 - ‖D.x i‖) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg Q)]
    exact hmono.trans ((mul_le_mul_of_nonneg_left hy1 (by positivity)).trans h3)
  have hdef : 1 - ‖D.x i‖ ≤ ‖D.x i - D.η i‖ := by
    have := norm_sub_norm_le (D.η i) (D.x i); rwa [D.norm_η, norm_sub_rev] at this
  have hup : ‖D.x i - D.η i‖ ≤ K / D.k :=
    by
    rw [norm_sub_rev]
    have h2 : ‖D.η i - D.x i‖ ≤ 20 * D.y i := by nlinarith [norm_nonneg (D.η i - D.x i)]
    calc
      _ ≤ 20 * D.y i := h2
      _ ≤ 20 * (C₈ / D.k) := by linarith
      _ = 20 * C₈ / D.k := by ring
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (by rw [hK]; linarith [show 0 ≤ 5 * C₈ * Q ^ 2 by positivity]) hk0.le
  exact ⟨hlow, hdef.trans hup, hlow.trans hdef, hup⟩

end MLC.Center.Data
