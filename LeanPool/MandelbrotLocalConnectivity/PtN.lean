/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtG

/-! # Bushes in the normal form: lifts through the polynomial

Package B6 of `notes-review/PartB-blueprint.md`. A function `W₀` on the disk is lifted through
`f^m`, `f(z) = z² + c`, by `m` square roots. No covering theory is used.

* `lift_free`: `W₀` takes none of the critical values `f^i(c)`, `i < m`;
* `lift_crit`: it takes one of them, at `0` only, and there with multiplicity two. Then the lift
  separates `x` and `-x`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt

private lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
private lemma bneg {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) : -x ∈ ball (0 : ℂ) 1 := by simpa using hx

/-- an even function that is not zero has even roots -/
lemma even_root {s F : ℂ → ℂ} (hs : ContinuousOn s (ball 0 1))
    (h2 : ∀ x ∈ ball (0 : ℂ) 1, s x ^ 2 = F x) (h0 : ∀ x ∈ ball (0 : ℂ) 1, F x ≠ 0)
    (hF : ∀ x ∈ ball (0 : ℂ) 1, F (-x) = F x) : ∀ x ∈ ball (0 : ℂ) 1, s (-x) = s x :=
  by
  have hs0 : ∀ x ∈ ball (0 : ℂ) 1, s x ≠ 0 := fun x hx h =>
    h0 x hx (by rw [← h2 x hx, h]; ring)
  rcases
    root_eq (convex_ball (0 : ℂ) 1).isPreconnected (f := fun x => s (-x)) (g := s)
      (hs.comp continuousOn_neg fun x hx => bneg hx) hs (fun x hx => hs0 _ (bneg hx))
      fun x hx => by rw [h2 _ (bneg hx), hF x hx, h2 x hx] with
    h | h
  · exact h
  · have h3 := h 0 b0
    simp only [neg_zero] at h3
    exact absurd (show s 0 = 0 by linear_combination h3 / 2) (hs0 0 b0)

/-- one square root, with a given value at one point -/
lemma lift_one {c : ℂ} {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (ball 0 1))
    (h0 : ∀ x ∈ ball (0 : ℂ) 1, W x ≠ c) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hb : f c b = W a) :
    ∃ s : ℂ → ℂ,
      DifferentiableOn ℂ s (ball 0 1) ∧ (∀ x ∈ ball (0 : ℂ) 1, f c (s x) = W x) ∧ s a = b :=
  by
  obtain ⟨s, s1, s2⟩ := exists_root (hW.sub_const c) fun x hx => sub_ne_zero.2 (h0 x hx)
  have h1 : s a ^ 2 = b ^ 2 := by rw [s2 a ha, ← hb]; simp [f]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact ⟨s, s1, fun x hx => by simp only [f]; rw [s2 x hx]; ring, h⟩
  · exact
      ⟨fun x => -s x, s1.neg, fun x hx => by simp only [f]; rw [neg_sq, s2 x hx]; ring, by
        simp only [h, neg_neg]⟩

/-- **the lift through `f^m`, without critical values** -/
theorem lift_free {c : ℂ} {W₀ : ℂ → ℂ} (hW : DifferentiableOn ℂ W₀ (ball 0 1)) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (m : ℕ) :
    ∀ {b : ℂ},
      (f c)^[m] b = W₀ a →
        (∀ i < m, ∀ x ∈ ball (0 : ℂ) 1, W₀ x ≠ (f c)^[i] c) →
          ∃ W : ℂ → ℂ,
            DifferentiableOn ℂ W (ball 0 1) ∧
              (∀ x ∈ ball (0 : ℂ) 1, (f c)^[m] (W x) = W₀ x) ∧
                W a = b ∧
                  ((∀ x ∈ ball (0 : ℂ) 1, W₀ (-x) = W₀ x) →
                    ∀ x ∈ ball (0 : ℂ) 1, W (-x) = W x) :=
  by
  induction m with
  | zero => exact fun hb _ => ⟨W₀, hW, fun x _ => rfl, hb.symm, fun h => h⟩
  | succ m ih =>
    intro b hb h0
    obtain ⟨W₁, w1, w2, w3, w4⟩ :=
      ih (b := f c b) (by rw [← Function.iterate_succ_apply]; exact hb) fun i hi =>
        h0 i (by omega)
    have w5 : ∀ x ∈ ball (0 : ℂ) 1, W₁ x ≠ c := fun x hx h =>
      h0 m (by omega) x hx (by rw [← w2 x hx, h])
    obtain ⟨s, s1, s2, s3⟩ := lift_one w1 w5 ha w3.symm
    refine
      ⟨s, s1, fun x hx => by rw [Function.iterate_succ_apply, s2 x hx, w2 x hx], s3,
        fun he => ?_⟩
    exact
      even_root (F := fun x => W₁ x - c) s1.continuousOn
        (fun x hx => by rw [← s2 x hx]; simp [f]) (fun x hx => sub_ne_zero.2 (w5 x hx))
        fun x hx => by simp only [w4 he x hx]

/--
an open map onto a connected part of the preimage: `W` is a lift of `W₀` through `F`, and `Z` is a
connected set over `X`. If `W` meets `Z` over `X`, it covers `Z`.
-/
lemma lift_onto {W₀ W F : ℂ → ℂ} {X Z : Set ℂ} (hW : ContinuousOn W (ball 0 1))
    (ho : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (W '' O))
    (he : ∀ x ∈ ball (0 : ℂ) 1, F (W x) = W₀ x) (hc : IsCompact {x | ‖x‖ < 1 ∧ W₀ x ∈ X})
    (hZ : IsPreconnected Z) (hZX : MapsTo F Z X) {a : ℂ} (ha : ‖a‖ < 1) (haZ : W a ∈ Z) :
    ∀ z ∈ Z, ∃ x, ‖x‖ < 1 ∧ W₀ x ∈ X ∧ W x = z :=
  by
  set T := {x : ℂ | ‖x‖ < 1 ∧ W₀ x ∈ X} with hT
  have hTb : T ⊆ ball 0 1 := fun x hx => mem_ball_zero_iff.2 hx.1
  have h1 : IsClosed (W '' T) := (hc.image_of_continuousOn (hW.mono hTb)).isClosed
  have key : ∀ x, ‖x‖ < 1 → W x ∈ Z → x ∈ T := fun x hx h =>
    ⟨hx, by rw [← he x (mem_ball_zero_iff.2 hx)]; exact hZX h⟩
  have h2 : Z ⊆ W '' T := by
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := not_subset.1 hn
    obtain ⟨y, hy, hy1, hy2⟩ :=
      hZ (W '' ball 0 1) (W '' T)ᶜ (ho _ Subset.rfl isOpen_ball) h1.isOpen_compl
        (fun y _ => by
          by_cases h : y ∈ W '' T
          · exact .inl (image_mono hTb h)
          · exact .inr h)
        ⟨_, haZ, mem_image_of_mem W (mem_ball_zero_iff.2 ha)⟩ ⟨z, hz, hz'⟩
    obtain ⟨x, hx, rfl⟩ := hy1
    exact hy2 (mem_image_of_mem W (key x (mem_ball_zero_iff.1 hx) hy))
  intro z hz
  obtain ⟨x, hx, e⟩ := h2 hz
  exact ⟨x, hx.1, hx.2, e⟩

/-- a holomorphic function on the disk with two values is open -/
lemma open_of_ne {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (ball 0 1)) {x y : ℂ} (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (h : W x ≠ W y) : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (W '' O) :=
  by
  rcases
    (hW.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball _ _).isPreconnected with
    ⟨w, hw⟩ | h1
  · exact
      absurd ((hw x (mem_ball_zero_iff.2 hx)).trans (hw y (mem_ball_zero_iff.2 hy)).symm) h
  · exact h1

/-- **the lift through `f^m` with one critical value**, `f^{i₀}(c)`, taken at `0` with
multiplicity two. `Z` is a connected set that contains `c` and the point `f^{m-i₀}(b)` over
`W₀(a)`. -/
theorem lift_crit {c : ℂ} {W₀ : ℂ → ℂ} (hW : DifferentiableOn ℂ W₀ (ball 0 1)) {a b l : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {m i₀ : ℕ} (hi₀ : i₀ < m) (hb : (f c)^[m] b = W₀ a)
    (hev : ∀ x ∈ ball (0 : ℂ) 1, W₀ (-x) = W₀ x)
    (h1 : ∀ i < m, ∀ x ∈ ball (0 : ℂ) 1, W₀ x = (f c)^[i] c → i = i₀ ∧ x = 0) (h2 : W₀ a ≠ W₀ 0)
    (hl : Tendsto (fun x => (W₀ x - W₀ 0) / x ^ 2) (𝓝[≠] 0) (𝓝 l)) (hl0 : l ≠ 0) {X Z : Set ℂ}
        (hc : IsCompact {x | ‖x‖ < 1 ∧ W₀ x ∈ X}) (hZ : IsPreconnected Z) (hZX : MapsTo (f c)^[i₀]
        Z X) (hcZ : c ∈ Z) (hbZ : (f c)^[m - i₀] b ∈ Z) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (ball 0 1) ∧ (∀ x ∈ ball (0 : ℂ) 1, (f c)^[m] (W x) = W₀ x)
        ∧ W a = b ∧ ∀ x ∈ ball (0 : ℂ) 1, W (-x) = W x → x = 0 := by
  obtain ⟨W₁, w1, w2, w3, w4⟩ := lift_free (c := c) hW ha i₀ (b := (f c)^[m - i₀] b)
      (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hi₀.le, hb]) fun i hi x hx h =>
      absurd (h1 i (by omega) x hx h).1 (by omega)
  have w4 := w4 hev
  have a1 := mem_ball_zero_iff.1 ha
  have w5 : ∀ x ∈ ball (0 : ℂ) 1, W₁ x = c → x = 0 := fun x hx h => (h1 i₀ hi₀ x hx (by rw [← w2 x
      hx, h])).2
  have w0 : W₁ 0 = c := by
    obtain ⟨x, x1, x2, x3⟩ := lift_onto w1.continuousOn (open_of_ne w1 a1 (y := 0) (by simp)
        fun h => h2 (by rw [← w2 a ha, h, w2 0 b0])) w2 hc hZ hZX a1 (w3 ▸ hbZ) c hcZ
    rwa [w5 x (mem_ball_zero_iff.2 x1) x3] at x3
  -- the quotient by `x²`
  have hd0 : deriv W₁ 0 = 0 := by
    have k1 : HasDerivAt W₁ (deriv W₁ 0) 0 := (w1.differentiableAt (isOpen_ball.mem_nhds
        b0)).hasDerivAt
    have k2 : HasDerivAt (fun x => W₁ (-x)) (-deriv W₁ 0) 0 := by
      have := HasDerivAt.comp (0 : ℂ) (h := fun x : ℂ => -x) (h₂ := W₁) (h₂' := deriv W₁ 0)
          (by simpa using k1) (hasDerivAt_neg 0)
      rw [mul_neg_one] at this; exact this
    have k3 : HasDerivAt W₁ (-deriv W₁ 0) 0 := k2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds b0] with x hx using (w4 x hx).symm)
    have := k1.unique k3
    linear_combination this / 2
  set d₁ := dslope W₁ 0 with hd₁
  have d1 : DifferentiableOn ℂ d₁ (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
      b0)).2 w1
  set r := dslope d₁ 0 with hr
  have r1 : DifferentiableOn ℂ r (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds
      b0)).2 d1
  have d0 : d₁ 0 = 0 := by rw [hd₁, dslope_same, hd0]
  have r2 : ∀ x, W₁ x - c = x ^ 2 * r x := fun x => by
    have k1 := sub_smul_dslope W₁ 0 x
    have k2 := sub_smul_dslope d₁ 0 x
    rw [sub_zero, smul_eq_mul, w0] at k1; rw [sub_zero, smul_eq_mul, d0, sub_zero] at k2
    rw [← k1, ← hd₁, ← k2]; ring
  have w00 : W₀ 0 = (f c)^[i₀] c := by rw [← w2 0 b0, w0]
  have r0 : r 0 ≠ 0 := fun h0 => by
    refine hl0 (tendsto_nhds_unique hl ?_)
    have k1 : Tendsto (fun x => dslope (f c)^[i₀] c (W₁ x) * r x) (𝓝[≠] 0) (𝓝 0) := by
      have k2 : ContinuousAt (dslope (f c)^[i₀] c) c := continuousAt_dslope_same.2
          (Pseudo.f_iter_diff c i₀).differentiableAt
      have k3 : ContinuousAt W₁ 0 := (w1.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt
      have k4 : ContinuousAt r 0 := (r1.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt
      have k5 := (ContinuousAt.comp (g := dslope (f c)^[i₀] c) (f := W₁) (x := 0) (by rwa [w0])
          k3).mul k4
      have k6 := k5.tendsto
      simp only [Function.comp_apply, Pi.mul_apply, h0, mul_zero] at k6
      exact k6.mono_left nhdsWithin_le_nhds
    refine k1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds b0)] with x hx hx1
    have hx : x ≠ 0 := hx
    have k2 := sub_smul_dslope (f c)^[i₀] c (W₁ x)
    rw [smul_eq_mul, r2 x, w2 x hx1, ← w00] at k2
    rw [← k2]; field_simp
  have r3 : ∀ x ∈ ball (0 : ℂ) 1, r x ≠ 0 := fun x hx h => by
    have := w5 x hx (sub_eq_zero.1 (by rw [r2 x, h, mul_zero])); subst this; exact r0 h
  have r4 : ∀ x ∈ ball (0 : ℂ) 1, r (-x) = r x := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h
    · rw [neg_zero]
    · have k1 := r2 x; have k2 := r2 (-x)
      rw [w4 x hx, k1] at k2
      exact (mul_left_cancel₀ (pow_ne_zero 2 h) (by linear_combination k2)).symm
  -- the odd root
  obtain ⟨s, s1, s2⟩ := exists_root r1 r3
  have s3 := even_root s1.continuousOn s2 r3 r4
  have hba : f c ((f c)^[m - i₀ - 1] b) = W₁ a := by
    rw [w3, ← Function.iterate_succ_apply' (f c)]
    congr 2
    omega
  obtain ⟨W₂, v1, v2, v3, v4⟩ : ∃ W₂ : ℂ → ℂ, DifferentiableOn ℂ W₂ (ball 0 1) ∧ (∀ x ∈ ball (0 :
      ℂ) 1, f c (W₂ x) = W₁ x) ∧ W₂ a = (f c)^[m - i₀ - 1] b ∧ ∀ x ∈ ball (0 : ℂ) 1, W₂ (-x) =
      W₂ x → x = 0 := by
    have q1 : ∀ x ∈ ball (0 : ℂ) 1, (x * s x) ^ 2 = W₁ x - c := fun x hx => by rw [mul_pow,
        s2 x hx, r2]
    have q0 : ∀ x ∈ ball (0 : ℂ) 1, -(x * s x) = x * s x → x = 0 := fun x hx h => by
      have h' : x * s x = 0 := by linear_combination -h / 2
      exact (mul_eq_zero.1 h').resolve_right fun h => r3 x hx (by rw [← s2 x hx, h]; ring)
    have q2 : (a * s a) ^ 2 = ((f c)^[m - i₀ - 1] b) ^ 2 := by rw [q1 a ha, ← hba]; simp [f]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q2 with h | h
    · exact ⟨fun x => x * s x, differentiableOn_id.mul s1,
      fun x hx => by simp only [f]; rw [q1 x hx]; ring, h,
      fun x hx e => q0 x hx (by simp only [s3 x hx] at e; linear_combination e)⟩
    · exact ⟨fun x => -(x * s x), (differentiableOn_id.mul s1).neg,
        fun x hx => by simp only [f]; rw [neg_sq, q1 x hx]; ring, by simp only [h,
        neg_neg], fun x hx e => q0 x hx (by simp only [s3 x hx] at e; linear_combination -e)⟩
  have w6 : ∀ x ∈ ball (0 : ℂ) 1, (f c)^[i₀ + 1] (W₂ x) = W₀ x := fun x hx => by rw
      [Function.iterate_succ_apply, v2 x hx, w2 x hx]
  obtain ⟨W, u1, u2, u3, -⟩ := lift_free (c := c) v1 ha (m - i₀ - 1) v3.symm fun i hi x hx h => by
    have := (h1 (i₀ + 1 + i) (by omega) x hx (by rw [← w6 x hx, h, ← Function.iterate_add_apply])).1
    omega
  refine ⟨W, u1, fun x hx => ?_, u3, fun x hx e => v4 x hx (by rw [← u2 _ (bneg hx), e, u2 x hx])⟩
  rw [← w6 x hx, ← u2 x hx, ← Function.iterate_add_apply]; congr 2; omega

end MLC.Pt
