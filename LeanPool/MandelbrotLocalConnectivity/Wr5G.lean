/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5E

/-!
# Waves, E5, part G: an arc is at most one turn wide

`arc_le`: a curve `k` in the upper half plane from the real point `x` to the real point `y`, that
does not meet its translate `k + 1`, has `y ≤ x + 1` (`notes-review/WaveBd-blueprint.md`, section
5: the arcs of `Ar`).

*Proof.* If not, `F (s, t) = k s - k t - 1` has no zero in the triangle `t ≤ s`. It is `-1` on the
diagonal, and on the other two sides together its argument changes by `-2π`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5

/-- the argument stays in a half turn -/
lemma stay {g : ℝ → ℝ} {a b e : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, 0 ≤ Real.cos (g t - e)) (h0 : |g a - e| ≤ π / 2) :
    |g b - e| ≤ π / 2 := by
  have hπ := Real.pi_pos
  rw [abs_le] at h0 ⊢
  constructor
  · by_contra! h
    obtain ⟨t, ht, e1⟩ :=
      intermediate_value_Icc' hab hg
        (show max (g b) (e - π) ∈ Icc _ _ from
          ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩)
    have h1 := hc t ht
    rw [e1, ← Real.cos_neg] at h1
    have h2 : max (g b) (e - π) < e - π / 2 := max_lt (by linarith) (by linarith)
    exact
      absurd h1
        (not_le.2
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
            (by linarith [le_max_right (g b) (e - π)])))
  · by_contra! h
    obtain ⟨t, ht, e1⟩ :=
      intermediate_value_Icc hab hg
        (show min (g b) (e + π) ∈ Icc _ _ from
          ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩)
    have h1 := hc t ht
    rw [e1] at h1
    have h2 : e + π / 2 < min (g b) (e + π) := lt_min (by linarith) (by linarith)
    exact
      absurd h1
        (not_le.2
          (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
            (by linarith [min_le_right (g b) (e + π)])))

/-- the triangle -/
def Trg (p q : ℝ) : Set ℂ := {ζ | p ≤ ζ.im} ∩ {ζ | (ζ.im - ζ.re) ≤ 0} ∩ {ζ | ζ.re ≤ q}

/-- the logarithm of `K s - K t - 1` in the triangle -/
lemma trg_log {K : ℝ → ℂ} {p q x y : ℝ} (hpq : p < q) (K1 : ContinuousOn K (Icc p q))
    (K2 : K p = x) (K3 : K q = y) (K4 : ∀ t ∈ Ioo p q, 0 < (K t).im)
    (hi : ∀ s ∈ Ioo p q, ∀ t ∈ Ioo p q, K s ≠ K t + 1) (hxy : x + 1 < y) :
    (∀ s t : ℝ, p ≤ t → t ≤ s → s ≤ q → (⟨s, t⟩ : ℂ) ∈ Trg p q) ∧
      ∃ L : ℂ → ℂ,
        ContinuousOn L (Trg p q) ∧
          (∀ ζ ∈ Trg p q, exp (L ζ) = K ζ.re - K ζ.im - 1) ∧ L ⟨p, p⟩ = π * I :=
  by
  have mC : ∀ s t : ℝ, p ≤ t → t ≤ s → s ≤ q → (⟨s, t⟩ : ℂ) ∈ Trg p q := fun s t h1 h2 h3 =>
    ⟨⟨h1, by change t - s ≤ 0; linarith⟩, h3⟩
  have cC : Convex ℝ (Trg p q) :=
    by
    refine ((convex_halfSpace_im_ge p).inter ?_).inter (convex_halfSpace_re_le q)
    exact
      convex_halfSpace_le (f := fun ζ : ℂ => ζ.im - ζ.re)
        ⟨fun a b => by simp only [add_im, add_re]; ring, fun a b => by
          simp only [real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]; ring⟩
        0
  have rC : ∀ ζ ∈ Trg p q, ζ.re ∈ Icc p q ∧ ζ.im ∈ Icc p q ∧ ζ.im ≤ ζ.re :=
    fun ζ ⟨⟨h1, h2⟩, h3⟩ => by
    have h1 : p ≤ ζ.im := h1
    have h2 : ζ.im - ζ.re ≤ 0 := h2
    have h3 : ζ.re ≤ q := h3
    exact ⟨⟨by linarith, h3⟩, ⟨h1, by linarith⟩, by linarith⟩
  have Fc : ContinuousOn (fun ζ : ℂ => K ζ.re - K ζ.im - 1) (Trg p q) :=
    ((K1.comp continuous_re.continuousOn fun ζ hζ => (rC ζ hζ).1).sub
          (K1.comp continuous_im.continuousOn fun ζ hζ => (rC ζ hζ).2.1)).sub
      continuousOn_const
  have F0 : ∀ ζ ∈ Trg p q, (fun ζ : ℂ => K ζ.re - K ζ.im - 1) ζ ≠ 0 := fun ζ hζ e =>
    by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h3⟩ := rC ζ hζ
    have e : K ζ.re - K ζ.im - 1 = 0 := e
    have e1 := congrArg im e
    have e2 := congrArg re e
    simp only [sub_im, sub_re, one_im, one_re, zero_im, zero_re] at e1 e2
    rcases b1.eq_or_lt with h | h
    · rw [← h, K2, ofReal_re] at e2; rw [← h, K2, ofReal_im] at e1
      rcases a1.eq_or_lt with h' | h'
      · rw [← h', K2, ofReal_re] at e2; linarith
      rcases a2.eq_or_lt with h'' | h''
      · rw [h'', K3, ofReal_re] at e2; linarith
      · linarith [K4 _ ⟨h', h''⟩]
    rcases a2.eq_or_lt with h' | h'
    · rw [h', K3, ofReal_re] at e2; rw [h', K3, ofReal_im] at e1
      rcases b2.eq_or_lt with h'' | h''
      · rw [h'', K3, ofReal_re] at e2; linarith
      · linarith [K4 _ ⟨h, h''⟩]
    have i1 : ζ.re ∈ Ioo p q := ⟨h.trans_le h3, h'⟩
    have i2 : ζ.im ∈ Ioo p q := ⟨h, h3.trans_lt h'⟩
    refine hi _ i1 _ i2 ?_
    linear_combination e
  exact
    ⟨mC,
      exp_lift cC Fc F0 (mC p p le_rfl le_rfl hpq.le) (a := π * I)
        (by rw [exp_pi_mul_I]; simp)⟩

lemma trg_no {K : ℝ → ℂ} {p q x y : ℝ} (hpq : p < q) (K1 : ContinuousOn K (Icc p q)) (K2 : K p =
    x) (K3 : K q = y) (K4 : ∀ t ∈ Ioo p q, 0 < (K t).im) (hi : ∀ s ∈ Ioo p q, ∀ t ∈ Ioo p q,
    K s ≠ K t + 1) (hxy : x + 1 < y) : False := by
  have hπ := Real.pi_pos
  obtain ⟨mC, L, L1, L2, L3⟩ := trg_log hpq K1 K2 K3 K4 hi hxy
  set F : ℂ → ℂ := fun ζ => K ζ.re - K ζ.im - 1 with hF
  have Fd : ∀ t : ℝ, F ⟨t, t⟩ = -1 := fun t => by simp [hF]
  have K0 : ∀ t ∈ Icc p q, 0 ≤ (K t).im := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [K2, ofReal_im]
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [K3, ofReal_im]
    exact (K4 t ⟨h1, h2⟩).le
  have Ls : ∀ ζ ∈ Trg p q, (F ζ).im = Real.exp (L ζ).re * Real.sin (L ζ).im ∧ (F ζ).re =
      Real.exp (L ζ).re * Real.cos (L ζ).im := fun ζ hζ => by
    rw [show F ζ = exp (L ζ) from (L2 ζ hζ).symm, exp_im, exp_re]; exact ⟨rfl, rfl⟩
  have Lp : ∀ ζ : ℂ, 0 < Real.exp (L ζ).re := fun ζ => Real.exp_pos _
  have Lc : ∀ α β : ℝ → ℝ, Continuous α → Continuous β → (∀ s ∈ Icc p q, (⟨α s, β s⟩ : ℂ)
      ∈ Trg p q) → ContinuousOn (fun s => (L ⟨α s, β s⟩).im) (Icc p q) := fun α β h1 h2 h3 => by
    have h4 : Continuous fun s => (⟨α s, β s⟩ : ℂ) := by
      rw [show (fun s => (⟨α s, β s⟩ : ℂ)) = fun s => (α s : ℂ) + β s * I from funext fun s =>
          mk_eq_add_mul_I _ _]; fun_prop
    exact continuous_im.comp_continuousOn (L1.comp h4.continuousOn h3)
  -- first side
  have s1 := stay (g := fun s => (L ⟨s, p⟩).im) (e := π / 2) hpq.le
    (Lc (id) (fun _ => p) continuous_id continuous_const fun s hs => mC s p le_rfl hs.1 hs.2)
    (fun s hs => by
      rw [Real.cos_sub_pi_div_two]
      have h1 := (Ls _ (mC s p le_rfl hs.1 hs.2)).1
      have h2 : (F ⟨s, p⟩).im = (K s).im := by simp [hF, K2]
      rw [h2] at h1
      exact nonneg_of_mul_nonneg_right (h1 ▸ K0 s hs) (Lp _))
    (by simp only [L3]; rw [show ((π : ℂ) * I).im = π by simp, abs_of_nonneg] <;> linarith)
  have e1 : (L ⟨q, p⟩).im = 0 := by
    obtain ⟨h1, h2⟩ := Ls _ (mC q p le_rfl hpq.le le_rfl)
    have h3 : F ⟨q, p⟩ = ((y - x - 1 : ℝ) : ℂ) := by simp [hF, K2, K3]
    rw [h3, ofReal_im] at h1; rw [h3, ofReal_re] at h2
    have h4 : Real.sin (L ⟨q, p⟩).im = 0 := (mul_eq_zero.1 h1.symm).resolve_left (Lp _).ne'
    have h5 : 0 < Real.cos (L ⟨q, p⟩).im := pos_of_mul_pos_right (h2 ▸ (by linarith : 0 < y - x -
        1)) (Lp _).le
    rw [abs_le] at s1
    by_contra hne
    have h6 : 0 < (L ⟨q, p⟩).im := lt_of_le_of_ne (by linarith [s1.1]) (Ne.symm hne)
    rcases (show (L ⟨q, p⟩).im ≤ π by linarith [s1.2]).eq_or_lt with h7 | h7
    · rw [h7, Real.cos_pi] at h5; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi h6 h7).ne' h4
  -- second side
  have s2 := stay (g := fun s => (L ⟨q, s⟩).im) (e := -(π / 2)) hpq.le
    (Lc (fun _ => q) (id) continuous_const continuous_id fun s hs => mC q s hs.1 hs.2 le_rfl)
    (fun s hs => by
      rw [sub_neg_eq_add, Real.cos_add_pi_div_two]
      have h1 := (Ls _ (mC q s hs.1 hs.2 le_rfl)).1
      have h2 : (F ⟨q, s⟩).im = -(K s).im := by simp [hF, K3]
      rw [h2] at h1
      refine nonneg_of_mul_nonneg_right (a := Real.exp (L ⟨q, s⟩).re) ?_ (Lp _)
      rw [mul_neg, ← h1, neg_neg]; exact K0 s hs)
    (by simp only [e1]; rw [abs_of_nonneg] <;> linarith)
  have e2 : (L ⟨q, q⟩).im < 0 := by
    obtain ⟨h1, h2⟩ := Ls _ (mC q q hpq.le le_rfl le_rfl)
    rw [Fd] at h2
    rw [abs_le] at s2
    refine lt_of_le_of_ne (by linarith [s2.2]) fun h => ?_
    rw [h, Real.cos_zero] at h2; simp at h2; linarith [Lp ⟨q, q⟩]
  -- the diagonal
  have s3 := stay (g := fun s => (L ⟨s, s⟩).im) (e := π / 2) hpq.le
    (Lc (id) (id) continuous_id continuous_id fun s hs => mC s s hs.1 le_rfl hs.2)
    (fun s hs => by
      rw [Real.cos_sub_pi_div_two]
      have h1 := (Ls _ (mC s s hs.1 le_rfl hs.2)).1
      rw [Fd] at h1
      simp only [neg_im, one_im, neg_zero] at h1
      exact ((mul_eq_zero.1 h1.symm).resolve_left (Lp _).ne').ge)
    (by simp only [L3]; rw [show ((π : ℂ) * I).im = π by simp, abs_of_nonneg] <;> linarith)
  rw [abs_le] at s3
  linarith [s3.1]

theorem arc_le {k : ℝ → ℂ} {p q x y : ℝ} (hpq : p < q) (kc : ContinuousOn k (Ioo p q))
    (km : ∀ t ∈ Ioo p q, 0 < (k t).im) (kx : Tendsto k (𝓝[>] p) (𝓝 (x : ℂ))) (ky : Tendsto k (𝓝[<]
    q) (𝓝 (y : ℂ)))
    (hi : ∀ s ∈ Ioo p q, ∀ t ∈ Ioo p q, k s ≠ k t + 1) : y ≤ x + 1 := by
  by_contra! hxy
  -- the closed curve
  obtain ⟨K, K1, K2, K3, K4⟩ : ∃ K : ℝ → ℂ, ContinuousOn K (Icc p q) ∧ K p = x ∧ K q =
      y ∧ ∀ t ∈ Ioo p q, 0 < (K t).im ∧ K t = k t := by
    have e : ∀ t ∈ Ioo p q, extendFrom (Ioo p q) k t = k t := fun t ht => extendFrom_eq (by
        rw [closure_Ioo hpq.ne]; exact Ioo_subset_Icc_self ht) ((kc.continuousAt
        (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds)
    exact ⟨extendFrom (Ioo p q) k, continuousOn_Icc_extendFrom_Ioo kc kx ky,
        eq_lim_at_left_extendFrom_Ioo hpq kx, eq_lim_at_right_extendFrom_Ioo hpq ky,
        fun t ht => ⟨by rw [e t ht]; exact km t ht, e t ht⟩⟩
  exact trg_no hpq K1 K2 K3 (fun t ht => (K4 t ht).1)
    (fun s hs t ht => by rw [(K4 s hs).2, (K4 t ht).2]; exact hi s hs t ht) hxy

/-- the same in both directions -/
theorem arc_le' {k : ℝ → ℂ} {p q x y : ℝ} (hpq : p < q) (kc : ContinuousOn k (Ioo p q))
    (km : ∀ t ∈ Ioo p q, 0 < (k t).im) (kx : Tendsto k (𝓝[>] p) (𝓝 (x : ℂ)))
    (ky : Tendsto k (𝓝[<] q) (𝓝 (y : ℂ)))
    (hi : ∀ s ∈ Ioo p q, ∀ t ∈ Ioo p q, k s ≠ k t + 1) : |y - x| ≤ 1 :=
  by
  have n1 : ∀ t ∈ Ioo (-q) (-p), -t ∈ Ioo p q := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := arc_le hpq kc km kx ky hi
  have h2 :=
    arc_le (k := fun t => k (-t)) (neg_lt_neg hpq) (kc.comp continuousOn_neg n1)
      (fun t ht => km _ (n1 t ht)) (ky.comp tendsto_neg_nhdsGT_neg)
      (kx.comp tendsto_neg_nhdsLT_neg) fun s hs t ht => hi _ (n1 s hs) _ (n1 t ht)
  rw [abs_le]; constructor <;> linarith

end MLC.Wr5
