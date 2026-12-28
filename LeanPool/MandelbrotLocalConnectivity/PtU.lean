/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtT
public import LeanPool.MandelbrotLocalConnectivity.PtS

/-! # Bushes in the normal form: sizes of the next level, relative to the bush

Package B6 of `notes-review/PartB-blueprint.md`, 7.6 without the hypothesis `big`: `diam (Y j) ≥ c
· diam X`, with `c = c(b, s)`; `s` is a lower bound for the height of the ring of `X`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

/-- a hole at `0` with a ring in the unit disk is in a smaller disk -/
lemma far_rad {K : Set ℂ} {E : ℂ → ℂ} {H t : ℝ} (C : Collar K E H)
    (hd : DifferentiableOn ℂ E (S H)) (hm : MapsTo E (S H) (ball 0 1)) (hK : K ⊆ ball 0 1)
    (h0 : (0 : ℂ) ∈ K) (t0 : 0 < t) (ht : t ≤ H) {x : ℂ} (hx : x ∈ K) : ‖x‖ ≤ rad t :=
  by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (rad_mem t).1
  have n0 := norm_pos_iff.2 hx0
  have n1 := mem_ball1.1 (hK hx)
  set y : ℂ := x / ‖x‖ with hy
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have ny : ‖y‖ = 1 := by rw [hy, norm_div, norm_real, norm_norm, div_self n0.ne']
  have hyD : y ∉ D K E (t / 2) := fun h =>
    by
    have h2 : D K E (t / 2) ⊆ ball 0 1 :=
      union_subset hK (by rintro _ ⟨z, hz, rfl⟩; exact hm (S_mono (by linarith) hz))
    exact absurd (mem_ball1.1 (h2 h)) (by rw [ny]; exact lt_irrefl _)
  have h9 := collar_dist C hd (t := t / 2) (by linarith) (by linarith) hx hyD
  have h10 : ‖y - x‖ = 1 - ‖x‖ :=
    by
    have e : y - x = ((1 - ‖x‖ : ℝ) : ℂ) * y := by rw [hy]; push_cast; field_simp
    rw [e, norm_mul, ny, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  have h11 : ‖x‖ ≤ diam K := by
    have := Metric.dist_le_diam_of_mem C.compact.isBounded hx h0;
    rwa [dist_zero_right] at this
  have e0 := Real.exp_pos (-(2 * π / (t / 2)))
  rw [h10] at h9
  rw [rad, le_div_iff₀ (by positivity)]
  have :
    1 / 2 * Real.exp (-(2 * π / (t / 2))) * ‖x‖ ≤
      1 / 2 * Real.exp (-(2 * π / (t / 2))) * diam K :=
    by gcongr
  nlinarith

/-- **[Blueprint, 7.6], relative form** -/
theorem sizes_rel (b : ℕ) (s : ℝ) (s0 : 0 < s) : ∃ δ > 0, ∀ (q : ℕ) [NeZero q] (F : ℂ → ℂ)
    (X K : Set ℂ) (ρ E : ℂ → ℂ) (H : ℝ) (v a : ℂ) (ι e : ℂ → ℂ) (Y : ZMod q → Set ℂ) (k : ZMod q),
    q ≤ b → e '' S s ⊆ ball 0 1 →
    Dbl F X X K K ρ ρ v a ι → Cont K → K ⊆ ball 0 1 → (0 : ℂ) ∈ K → Collar K E H →
        DifferentiableOn ℂ E (S H) → MapsTo E (S H) (ball 0 1) → s ≤ H →
    Collar (Xt v K) e s → DifferentiableOn ℂ e (S s) → InjOn ι (Xt v K ∪ e '' S s) →
    (∀ j, Cont (Y j)) → (∀ j, Y j ⊆ K) → (∀ j, gg v '' Yt ι (Y j) = Y (j + 1)) → ι 0 ∈ Y k → ∀ j,
        δ * diam K ≤ diam (Y j) := by
  obtain ⟨L, L1, hL⟩ := distort (s / 2) (by linarith)
  obtain ⟨r0, r1⟩ := rad_mem s
  set r := rad s with hr
  set M := 1 / (1 - r) ^ 2 with hM
  have M0 : 0 < M := by have : 0 < 1 - r := by linarith
                        positivity
  have L0 : 0 < L := by linarith
  set A := 1 + 8 * L * M ^ 2 + 32 * L ^ 2 * M ^ 2 with hA
  have A1 : 1 ≤ A := by have : 0 < 8 * L * M ^ 2 + 32 * L ^ 2 * M ^ 2 := by positivity
                        linarith
  refine ⟨(A ^ (2 * b))⁻¹, by positivity, fun q _ F X K ρ E H v a ι e Y k hqb he T cK hK h0 CE Ed
      Em hsH Ce ed ιi cY hY st hk j => ?_⟩
  have δ0 : 0 < diam K := Metric.diam_pos cK.ntr cK.cpt.isBounded
  set δ := diam K with hδ
  have sq0 : 0 < √δ := Real.sqrt_pos.2 δ0
  have sqM : 0 < √M := Real.sqrt_pos.2 M0
  have e1 : √δ ^ 2 = δ := Real.sq_sqrt δ0.le
  have e2 : √M ^ 2 = M := Real.sq_sqrt M0.le
  have hv : ‖v‖ ≤ r := far_rad CE Ed Em hK h0 s0 hsH T.v_mem
  -- the preimage of `K` has diameter `≲ √δ`
  have small : ∀ x ∈ Xt v K, ‖x‖ ≤ √M * √δ := fun x hx => by
    have h1 : ‖x ^ 2‖ ≤ M * δ := by
      have h2 : x ^ 2 = mob (-v) (gg v x) - mob (-v) v :=
        by rw [mob_self, sub_zero]; exact (ggr T.v_lt hx.1 (ggl T.v_lt hx.1)).1 rfl
      rw [h2]
      refine (mob_lip (by rwa [norm_neg]) r1 (ggl T.v_lt hx.1) T.v_lt).trans ?_
      gcongr; rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem cK.cpt.isBounded hx.2 T.v_mem
    rw [norm_pow] at h1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, e1, e2]; exact h1
  have DN : D (Xt v K) e (s / 2) ⊆ Xt v K ∪ e '' S s := union_subset_union_right _ (image_mono
      (S_mono (by linarith)))
  have hNb : Xt v K ∪ e '' S s ⊆ ball 0 1 := union_subset (fun x hx => mem_ball1.2 hx.1) he
  obtain ⟨w, hw, w', hw', hww⟩ := exists_far_pair δ0 le_rfl
  obtain ⟨x₀, hx₀, hx₀K, rfl⟩ := T.onto w hw
  obtain ⟨y₀, hy₀, hy₀K, rfl⟩ := T.onto w' hw'
  have x0y0 : ‖x₀ - y₀‖ ≤ 2 * (√M * √δ) := (norm_sub_le _ _).trans (by
      linarith [small x₀ ⟨hx₀, hx₀K⟩, small y₀ ⟨hy₀, hy₀K⟩])
  set B := 4 * L * √M / √δ with hB
  have B0 : 0 < B := by positivity
  have lip : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → ι x ∈ K → ι y ∈ K → ‖x - y‖ ≤ B * ‖ι x - ι y‖ :=
      fun x y hx hy hxK hyK => by
    have h1 := hL (Xt v K) e s Ce ed (by linarith) ι (T.self.1.mono (DN.trans hNb)) (ιi.mono DN)
        x₀ ⟨hx₀, hx₀K⟩ y₀ ⟨hy₀, hy₀K⟩ x ⟨hx, T.maps x hx hxK⟩ y ⟨hy, T.maps y hy hyK⟩
    have h2 : δ / 2 * ‖x - y‖ ≤ L * (2 * (√M * √δ) * ‖ι x - ι y‖) := by
      calc _ ≤ ‖ι x₀ - ι y₀‖ * ‖x - y‖ := by gcongr
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    have h3 : B * √δ = 4 * L * √M := by rw [hB, div_mul_cancel₀ _ sq0.ne']
    have h4 : δ / 2 * (B * ‖ι x - ι y‖) = L * (2 * (√M * √δ) * ‖ι x - ι y‖) := by
      calc _ = √δ ^ 2 / 2 * (B * ‖ι x - ι y‖) := by rw [e1]
        _ = (B * √δ) * √δ / 2 * ‖ι x - ι y‖ := by ring
        _ = _ := by rw [h3]; ring
    exact le_of_mul_le_mul_left (h2.trans h4.ge) (by positivity)
  have hb : ∀ j, Bornology.IsBounded (Y j) := fun j => (cY j).cpt.isBounded
  have d0 : ∀ j, 0 < diam (Y j) := fun j => Metric.diam_pos (cY j).ntr (hb j)
  have m1 : ∀ {j x y}, x ∈ Yt ι (Y j) → y ∈ Yt ι (Y j) → ‖x - y‖ ≤ B * diam (Y j) := fun {j x y}
      hx hy =>
    (lip x y hx.1 hy.1 (hY j hx.2) (hY j hy.2)).trans (mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem (hb j) hx.2 hy.2) B0.le)
  have inX : ∀ {j x}, x ∈ Yt ι (Y j) → x ∈ Xt v K := fun {j x} hx => ⟨hx.1, T.maps x hx.1 (hY j
      hx.2)⟩
  have c1 : ∀ j, diam (Y (j + 1)) / δ ≤ A * (diam (Y j) / δ) := fun j => by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ δ0.le
    refine Metric.diam_le_of_forall_dist_le (by have := d0 j; positivity) fun w hw w' hw' => ?_
    rw [← st j] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw; obtain ⟨y, hy, rfl⟩ := hw'
    rw [dist_eq_norm]
    have h2 : ‖x ^ 2 - y ^ 2‖ ≤ 2 * (√M * √δ) * ‖x - y‖ := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]; gcongr; exact (norm_add_le _
          _).trans (by linarith [small x (inX hx), small y (inX hy)])
    calc _ ≤ M * ‖x ^ 2 - y ^ 2‖ := mob_lip hv r1 (sq_lt' hx.1) (sq_lt' hy.1)
      _ ≤ M * (2 * (√M * √δ) * (B * diam (Y j))) := by gcongr; exact h2.trans (by
          gcongr; exact m1 hx hy)
      _ = 8 * L * M * √M ^ 2 * diam (Y j) := by rw [hB]; field_simp; ring
      _ = 8 * L * M ^ 2 * diam (Y j) := by rw [e2]; ring
      _ ≤ _ := by have := d0 j; gcongr; have : 0 < 32 * L ^ 2 * M ^ 2 := by positivity
                  linarith
  have c2 : diam (Y (k + 1)) / δ ≤ A * (diam (Y k) / δ) ^ 2 := by
    rw [div_le_iff₀ δ0]
    refine Metric.diam_le_of_forall_dist_le (by have := d0 k; positivity) fun w hw w' hw' => ?_
    rw [← st k] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw; obtain ⟨y, hy, rfl⟩ := hw'
    rw [dist_eq_norm]
    have h3 : ∀ {x}, x ∈ Yt ι (Y k) → ‖x ^ 2‖ ≤ (B * diam (Y k)) ^ 2 := fun {x} hx => by
      have := m1 hx (⟨by simp, hk⟩ : (0 : ℂ) ∈ Yt ι (Y k)); rw [sub_zero] at this; rw [norm_pow];
          gcongr
    calc _ ≤ M * ‖x ^ 2 - y ^ 2‖ := mob_lip hv r1 (sq_lt' hx.1) (sq_lt' hy.1)
      _ ≤ M * ((B * diam (Y k)) ^ 2 + (B * diam (Y k)) ^ 2) :=
          by gcongr; exact (norm_sub_le _ _).trans (add_le_add (h3 hx) (h3 hy))
      _ = 32 * L ^ 2 * M * √M ^ 2 * (diam (Y k) ^ 2 / √δ ^ 2) := by rw [hB]; field_simp; ring
      _ = 32 * L ^ 2 * M ^ 2 * ((diam (Y k) / δ) ^ 2 * δ) := by rw [e1, e2]; field_simp
      _ ≤ A * ((diam (Y k) / δ) ^ 2 * δ) := by
        have := d0 k
        gcongr
        have : 0 < 8 * L * M ^ 2 := by positivity
        linarith
      _ = _ := by ring
  have h5 := cyc_ineq A1 (fun j => div_pos (d0 j) δ0) c1 c2 j
  rw [inv_mul_le_iff₀ (by positivity)]
  rw [← mul_div_assoc, one_le_div δ0] at h5
  calc δ ≤ A ^ (2 * q) * diam (Y j) := h5
    _ ≤ A ^ (2 * b) * diam (Y j) := by have := d0 j; gcongr

end MLC.Pt
