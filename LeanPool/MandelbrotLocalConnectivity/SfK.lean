/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfJ

/-!
# Two disjoint lines in the plane, part 2: the homotopy

**`between`**: let `V` be a domain bounded by two disjoint closed lines `a`, `b`. Then there is a
proper homotopy from `a` to `b` in the closure of `V`, up to the orientation of `b`.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sf

lemma exists_cut {b : ℝ → ℂ} {V : Set ℂ} (emb : IsClosedEmbedding b) (pos : ∀ x, b x ∈ Hp)
    (op : IsOpen V) (sub : V ⊆ Hp) (dis : ∀ x, b x ∉ V)
    (absorb :
      ∀ S,
        IsPreconnected S →
          (∀ x : ℝ, (x : ℂ) ∉ S) → (∀ x, b x ∉ S) → (S ∩ V).Nonempty → S ⊆ V)
    (adj : ∀ x : ℝ, (x : ℂ) ∈ closure V) : ∃ x₀ y₀ h, Cut b V x₀ y₀ h :=
  by
  let x₀ := (b 0).re
  let Y : Set ℝ := {y | 0 ≤ y ∧ (x₀ + y * I : ℂ) ∈ range b}
  have hYc : IsClosed Y := isClosed_Ici.inter (emb.isClosed_range.preimage (by fun_prop))
  have hYn : Y.Nonempty :=
    ⟨(b 0).im, (show 0 < (b 0).im from pos 0).le, 0, by simp [x₀, re_add_im]⟩
  have hYb : BddBelow Y := ⟨0, fun y hy => hy.1⟩
  obtain ⟨h0, y₀, hy₀⟩ := hYc.csInf_mem hYn hYb
  set h := sInf Y
  have hpos : 0 < h := by
    have h1 : 0 < (b y₀).im := pos y₀
    rw [hy₀] at h1; simpa using h1
  refine ⟨x₀, y₀, h, emb, pos, op, sub, dis, absorb, hpos, hy₀, ?_⟩
  have h1 : (x₀ : ℂ) ∈ (range b)ᶜ := by
    rintro ⟨y, hy⟩
    have : 0 < (b y).im := pos y
    rw [hy] at this
    simp at this
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 emb.isClosed_range.isOpen_compl _ h1
  have h2 : ball (x₀ : ℂ) r ∩ Hp ⊆ V :=
    by
    refine
      absorb _ ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
        (fun x hx => ?_) (fun x hx => hrb hx.1 ⟨x, rfl⟩) ?_
    · have : 0 < (x : ℂ).im := hx.2
      simp at this
    · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (adj x₀) _ isOpen_ball (mem_ball_self hr)
      exact ⟨q, ⟨hq, sub hq'⟩, hq'⟩
  have h3 : (fun y : ℝ => (x₀ + y * I : ℂ)) '' Ioo 0 h ⊆ V :=
    by
    refine absorb _ (isPreconnected_Ioo.image _ (by fun_prop)) ?_ ?_ ?_
    · rintro x ⟨y, hy, e⟩
      have he : y = 0 := by simpa using congrArg Complex.im e
      exact hy.1.ne' he
    · rintro x ⟨y, hy, e⟩
      exact not_le.2 hy.2 (csInf_le hYb ⟨hy.1.le, x, e.symm⟩)
    · have h4 : 0 < min (r / 2) (h / 2) := lt_min (by linarith) (by linarith)
      refine
        ⟨_, ⟨min (r / 2) (h / 2), ⟨h4, (min_le_right _ _).trans_lt (by linarith)⟩, rfl⟩,
          h2 ⟨?_, ?_⟩⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_of_nonneg h4.le]
        exact (min_le_left _ _).trans_lt (by linarith)
      · change 0 < (x₀ + ((min (r / 2) (h / 2) : ℝ) : ℂ) * I : ℂ).im
        rw [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re]; exact h4
  intro c hc hc'
  refine h3 ⟨c * h, ⟨by positivity, by nlinarith⟩, ?_⟩
  push_cast; rfl

/-- **The homotopy.** -/
theorem Cut.homotopy {b : ℝ → ℂ} {V : Set ℂ} {x₀ y₀ h : ℝ} (Z : Cut b V x₀ y₀ h) : ∃ (ε : ℝ)
  (G : unitInterval × ℝ → ℂ), (ε = 1 ∨ ε = -1) ∧ IsProperMap G ∧ (∀ x, G (0, x) = ((x₀ + x : ℝ)
  : ℂ)) ∧ (∀ x, G (1, x) = b (y₀ + ε * x)) ∧
    ∀ z, G z ∈ V ∨ (∃ x : ℝ, G z = x) ∨ ∃ x, G z = b x := by
  obtain ⟨ε, hε, ⟨k₁, K₁, h₁⟩, k₂, K₂, h₂⟩ := Z.halves
  -- the rotation
  let R : unitInterval → ℝ → ℂ := fun s u => ((2 * s - 1 : ℝ) : ℂ) + u * exp ((π * (1 - s) : ℝ) * I)
  have hRc : Continuous fun z : unitInterval × ℝ => R z.1 z.2 := by fun_prop
  have hRi : ∀ s u, 0 ≤ u → 0 ≤ (R s u).im := fun s u hu => by
    have h1 : (R s u).im = u * Real.sin (π * (1 - s)) := by
      simp only [R, add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [h1]
    exact mul_nonneg hu (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith
      [s.property.2])) (by nlinarith [Real.pi_pos, s.property.1]))
  have hRn : ∀ s u, |u| - 1 ≤ ‖R s u‖ := fun s u => by
    have h1 : ‖(u : ℂ) * exp ((π * (1 - s) : ℝ) * I)‖ = |u| := by rw [norm_mul,
      norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
    have h2 : ‖((2 * s - 1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [s.property.1, s.property.2]
    have h3 := norm_sub_norm_le ((u : ℂ) * exp ((π * (1 - s) : ℝ) * I)) (-((2 * s - 1 : ℝ) : ℂ))
    rw [norm_neg, sub_neg_eq_add, add_comm _ ((2 * s - 1 : ℝ) : ℂ), h1] at h3
    exact (by linarith : |u| - 1 ≤ _)
  have R0 : ∀ u, R 0 u = ((-1 - u : ℝ) : ℂ) := fun u => by
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [R, h0, sub_zero, mul_one, exp_pi_mul_I]; push_cast; ring
  have R1 : ∀ u, R 1 u = ((1 + u : ℝ) : ℂ) := fun u => by
    have h0 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [R, h0, sub_self, mul_zero, ofReal_zero, zero_mul, exp_zero]; push_cast; ring
  have R00 : ∀ s, R s 0 = ((2 * s - 1 : ℝ) : ℂ) := fun s => by simp only [R, ofReal_zero, zero_mul,
    add_zero]
  let G : unitInterval × ℝ → ℂ := fun z => if 0 ≤ z.2 then k₁ (R z.1 z.2) else k₂ (R z.1 (-z.2))
  have hGc : Continuous G := by
    refine Continuous.if_le (k₁.continuous.comp hRc) (k₂.continuous.comp (hRc.comp (by fun_prop :
      Continuous fun z : unitInterval × ℝ => (z.1, -z.2)))) continuous_const continuous_snd fun z hz
      => ?_
    rw [← hz, neg_zero, R00, K₁.m _ z.1.property.1 z.1.property.2,
        K₂.m _ z.1.property.1 z.1.property.2]
  refine ⟨ε, G, hε, proper_growth hGc fun M => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · have hb : ∀ k : ℂ ≃ₜ ℂ, ∃ M', ∀ w, ‖k w‖ ≤ M → ‖w‖ ≤ M' := fun k => by
      obtain ⟨M', hM'⟩ := ((k.isCompact_preimage).2 (isCompact_closedBall (0 : ℂ)
        M)).isBounded.exists_norm_le
      exact ⟨M', fun w hw => hM' w (mem_closedBall_zero_iff.2 hw)⟩
    obtain ⟨M₁, hM₁⟩ := hb k₁
    obtain ⟨M₂, hM₂⟩ := hb k₂
    refine ⟨max M₁ M₂ + 1, fun s x hx => ?_⟩
    by_cases h0 : 0 ≤ x
    · rw [show G (s, x) = k₁ (R s x) from ite_eq_left h0] at hx
      linarith [hRn s x, hM₁ _ hx, le_max_left M₁ M₂]
    · rw [show G (s, x) = k₂ (R s (-x)) from ite_eq_right h0] at hx
      have := hRn s (-x)
      rw [abs_neg] at this
      linarith [hM₂ _ hx, le_max_right M₁ M₂]
  · by_cases h0 : 0 ≤ x
    · rw [show G (0, x) = k₁ (R 0 x) from ite_eq_left h0, R0, K₁.l x h0, one_mul]
    · rw [show G (0, x) = k₂ (R 0 (-x)) from ite_eq_right h0, R0, K₂.l (-x) (by linarith)]; congr 1;
      ring
  · by_cases h0 : 0 ≤ x
    · rw [show G (1, x) = k₁ (R 1 x) from ite_eq_left h0, R1, K₁.r x h0]
    · rw [show G (1, x) = k₂ (R 1 (-x)) from ite_eq_right h0, R1, K₂.r (-x) (by linarith)]; congr 1;
      ring
  · have hk : ∀ {δ ε : ℝ} {k : ℂ ≃ₜ ℂ}, Cut.Str b x₀ y₀ h δ ε k → k '' Hp ⊆ V → ∀ w : ℂ,
    0 ≤ w.im → k w ∈ V ∨ (∃ x : ℝ, k w = x) ∨ ∃ x, k w = b x := fun {δ ε k} K hk w hw => by
      rcases hw.eq_or_lt with h1 | h1
      · have h2 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1.symm)
        rw [h2]
        rcases Z.ran K w.re with ⟨u, -, h3⟩ | h3 | ⟨u, -, h3⟩
        exacts [.inr (.inl ⟨_, h3⟩), .inl h3, .inr (.inr ⟨_, h3⟩)]
      · exact .inl (hk ⟨w, h1, rfl⟩)
    rintro ⟨s, x⟩
    by_cases h0 : 0 ≤ x
    · rw [show G (s, x) = k₁ (R s x) from ite_eq_left h0]; exact hk K₁ h₁ _ (hRi s x h0)
    · rw [show G (s, x) = k₂ (R s (-x)) from ite_eq_right h0]; exact hk K₂ h₂ _ (hRi s _ (by
      linarith))

/-- **The region between two disjoint closed lines.** -/
theorem between {a b : ℝ → ℂ} (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hab : Disjoint (range a) (range b)) {V : Set ℂ} (hV : IsOpen V) (hVc : IsConnected V)
    (hVa : ∀ x, a x ∉ V) (hVb : ∀ x, b x ∉ V) (hcl : IsClosed (V ∪ (range a ∪ range b)))
    (ha' : ∀ x, a x ∈ closure V) (hb' : ∀ x, b x ∈ closure V) :
    ∃ (x₀ y₀ ε : ℝ) (G : unitInterval × ℝ → ℂ),
      (ε = 1 ∨ ε = -1) ∧
        IsProperMap G ∧
          (∀ x, G (0, x) = a (x₀ + x)) ∧
            (∀ x, G (1, x) = b (y₀ + ε * x)) ∧ ∀ z, G z ∈ V ∪ (range a ∪ range b) :=
  by
  -- connected sets off the lines that meet `V`
  have habs :
    ∀ S, IsPreconnected S → (∀ x, a x ∉ S) → (∀ x, b x ∉ S) → (S ∩ V).Nonempty → S ⊆ V :=
    fun S hS h1 h2 hm =>
    by
    refine
      sub_side hS hV hcl.isOpen_compl
        (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_union_left))
        (fun z hz => ?_) hm
    by_cases hzV : z ∈ V
    · exact .inl hzV
    · exact
        .inr
          (by rintro (h | ⟨x, rfl⟩ | ⟨x, rfl⟩); exacts [hzV h, h1 x hz, h2 x hz])
            -- `a` becomes the real line
  obtain ⟨k, hk, hkV⟩ : ∃ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = a x) ∧ V ⊆ k '' Hp :=
    by
    obtain ⟨k₀, hk₀⟩ := line_std ha
    have hk : ∀ x : ℝ, k₀.symm x = a x := fun x => by rw [← hk₀, k₀.symm_apply_apply]
    have key : ∀ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = a x) → (V ∩ k '' Hp).Nonempty → V ⊆ k '' Hp :=
      fun k hk hn =>
      by
      refine
        sub_side hVc.isPreconnected (k.isOpenMap _ Hp_open) (k.isOpenMap _ Hm_open)
          (disjoint_left.2 fun q h1 h2 => Cut.pm_dis k h1 h2) (fun q hq => ?_) hn
      obtain ⟨w, rfl⟩ := k.surjective q
      rcases real_or w with h1 | h1 | h1
      exacts [.inl ⟨w, h1, rfl⟩, .inr ⟨w, h1, rfl⟩, absurd (hk _ ▸ h1 ▸ hq) (hVa w.re)]
    obtain ⟨z, hz⟩ := hVc.nonempty
    rcases real_or (k₀ z) with h | h | h
    · exact ⟨k₀.symm, hk, key _ hk ⟨z, hz, k₀ z, h, k₀.symm_apply_apply z⟩⟩
    · have hk' : ∀ x : ℝ, (cj.trans k₀.symm) x = a x := fun x => by
        rw [Homeomorph.trans_apply, cj_real, hk]
      refine ⟨cj.trans k₀.symm, hk', key _ hk' ⟨z, hz, cj (k₀ z), cj_p.2 h, ?_⟩⟩
      change k₀.symm (conj (conj (k₀ z))) = z
      rw [conj_conj, k₀.symm_apply_apply]
    · refine absurd hz ?_
      rw [← k₀.symm_apply_apply z, h, hk]; exact hVa _
  let V' := k ⁻¹' V
  let b' := k.symm ∘ b
  have hkb : ∀ x, k (b' x) = b x := fun x => k.apply_symm_apply _
  have hclV : closure V' = k ⁻¹' closure V := (k.preimage_closure V).symm
  obtain ⟨x₀, y₀, h, Z⟩ :=
    exists_cut (b := b') (V := V') (k.symm.isClosedEmbedding.comp hb)
      (fun x =>
        by
        have h1 : b' x ∈ closure V' := by rw [hclV, mem_preimage, hkb]; exact hb' x
        have h2 : closure Hp = {z | 0 ≤ z.im} := closure_setOfPred_lt_im 0
        have h3 : V' ⊆ Hp := fun w hw => k.injective.mem_set_image.1 (hkV hw)
        have h4 := h2 ▸ closure_mono h3 h1
        refine show 0 < (b' x).im from lt_of_le_of_ne h4 fun h5 => ?_
        have h6 : b' x = ((b' x).re : ℂ) := Complex.ext rfl (by simpa using h5.symm)
        exact disjoint_left.1 hab ⟨_, rfl⟩ ⟨x, by rw [← hkb x, h6, hk]⟩)
      (hV.preimage k.continuous) (fun w hw => k.injective.mem_set_image.1 (hkV hw))
      (fun x hx => hVb x (hkb x ▸ hx))
      (fun S hS h1 h2 ⟨w, hw, hw'⟩ =>
        image_subset_iff.1
          (habs (k '' S) (hS.image _ k.continuous.continuousOn)
            (fun x hx => h1 x (k.injective.mem_set_image.1 (hk x ▸ hx)))
            (fun x hx => h2 x (k.injective.mem_set_image.1 (hkb x ▸ hx)))
            ⟨k w, ⟨w, hw, rfl⟩, hw'⟩))
      (fun x => by rw [hclV, mem_preimage, hk]; exact ha' x)
  obtain ⟨ε, G, hε, h1, h2, h3, h4⟩ := Z.homotopy
  refine
    ⟨x₀, y₀, ε, k ∘ G, hε, k.isClosedEmbedding.isProperMap.comp h1, fun x => by
      rw [comp_apply, h2, hk], fun x => by rw [comp_apply, h3, hkb], fun z => ?_⟩
  rcases h4 z with h | ⟨x, h⟩ | ⟨x, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨x, by rw [comp_apply, h, hk]⟩)
  · exact .inr (.inr ⟨x, by rw [comp_apply, h, hkb]⟩)

end MLC.Sf
