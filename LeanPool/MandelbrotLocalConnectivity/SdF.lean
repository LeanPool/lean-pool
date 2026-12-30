/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Order.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.CanonB

/-!
# How far apart disjoint curves of one arc can be

`notes-review/AL-blueprint-A.md`, section 3 (c), package B2. For the number of side classes. (This
replaces `CrossLe`.)

* `turn`: **a path in the closed upper half plane between two real points at distance more than 1
  meets its translate by 1.**
* `order`: two curves in the strip that belong to one arc, and are disjoint and simple in the
  surface, start at distance at most 1.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel

theorem turn {F : Set ℂ} (hF : ∀ z ∈ F, 0 ≤ z.im) {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0)
    (hab : a.re + 1 < b.re) (hj : JoinedIn F a b) : ∃ z ∈ F, ∃ w ∈ F, z = w + 1 :=
  by
  obtain ⟨γ, hγ⟩ := hj
  let D : ℝ → ℂ := γ.extend
  have hD : Continuous D := γ.continuous_extend
  have hDF : ∀ u, D u ∈ F := fun u =>
    by
    have : D u ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self u
    obtain ⟨v, hv⟩ := this
    rw [← hv]; exact hγ v
  have D0 : D 0 = a := γ.extend_zero
  have D1 : D 1 = b := γ.extend_one
  let G : ℝ × ℝ → ℂ := fun x => D (x.1 + x.2 - x.1 * x.2) - D (x.2 - x.1 * x.2) - 1
  have hG : Continuous G := by fun_prop
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMinOn
      ⟨(0, 0), by simp⟩ hG.norm.continuousOn
  suffices h0 : ‖G x‖ = 0
    by
    refine ⟨_, hDF (x.1 + x.2 - x.1 * x.2), _, hDF (x.2 - x.1 * x.2), ?_⟩
    have := norm_eq_zero.1 h0
    simp only [G] at this; linear_combination this
  by_contra hne
  have hpos : 0 < ‖G x‖ := (norm_nonneg _).lt_of_ne' hne
  set η := ‖G x‖ / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨s, hs, t, ht, h1⟩ :=
    MLC.RootMap.miranda (F := fun x => G x + ((η * (1 - 2 * x.2) : ℝ) : ℂ) * I)
      (by fun_prop) (fun t _ => by simp [G]) (fun t _ => by simp [G, D0, D1]; linarith)
      (fun s _ => by have := hF _ (hDF s); simp [G, D0, ha]; linarith)
      (fun s _ => by have := hF _ (hDF (1 - s)); simp [G, D1, hb]; linarith)
  have h2 : ‖G x‖ ≤ ‖G (s, t)‖ :=
    hmin (show (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨hs, ht⟩)
  have h3 : ‖G (s, t)‖ ≤ η :=
    by
    rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hη0]
    have : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    nlinarith
  linarith

/-- a curve from its limit to one of its points -/
lemma joined_start {l : ℝ → ℂ} (hl : ContinuousOn l (Ioo 0 1)) {s : ℂ}
    (h0 : Tendsto l (𝓝[>] 0) (𝓝 s)) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    JoinedIn (insert s (l '' Ioo 0 1)) s (l y) :=
  by
  have h1 : Tendsto l (𝓝[<] y) (𝓝 (l y)) :=
    (hl.continuousAt (Ioo_mem_nhds hy.1 hy.2)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ContinuousOn l (Ioo 0 y) := hl.mono (Ioo_subset_Ioo_right hy.2.le)
  set g := extendFrom (Ioo 0 y) l with hg
  have g1 : ContinuousOn g (Icc 0 y) := continuousOn_Icc_extendFrom_Ioo h2 h0 h1
  have g2 : g 0 = s := eq_lim_at_left_extendFrom_Ioo hy.1 h0
  have g3 : g y = l y := eq_lim_at_right_extendFrom_Ioo hy.1 h1
  have g4 : ∀ t ∈ Ioo 0 y, g t = l t := fun t ht =>
    extendFrom_eq (subset_closure ht) (h2 t ht).tendsto
  refine
    JoinedIn.ofLine (f := fun u => g (u * y))
      (g1.comp (by fun_prop) fun u hu =>
        ⟨mul_nonneg hu.1 hy.1.le, mul_le_of_le_one_left hy.1.le hu.2⟩)
      (by simp [g2]) (by simp [g3]) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rcases hu.1.eq_or_lt with rfl | h3
  · rw [zero_mul, g2]; exact mem_insert _ _
  rcases hu.2.eq_or_lt with rfl | h4
  · rw [one_mul, g3]; exact .inr (mem_image_of_mem _ hy)
  · have h5 : u * y ∈ Ioo 0 y := ⟨mul_pos h3 hy.1, mul_lt_of_lt_one_left hy.1 h4⟩
    rw [g4 _ h5]; exact .inr (mem_image_of_mem _ ⟨h5.1, h5.2.trans hy.2⟩)

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

theorem order (Sy : Sys Y F P h) (a : Arc P h) {l : Bool → ℝ → ℂ} (hl : ∀ i, ContinuousOn (l i)
    (Ioo 0 1)) (hm : ∀ i, MapsTo (l i) (Ioo 0 1) (S (h a.e))) {s : Bool → ℝ}
    (h0 : ∀ i, Tendsto (l i) (𝓝[>] 0) (𝓝 (s i : ℂ))) (h1 : ∀ i, Tendsto (fun y => (a.T (l i
        y)).im) (𝓝[<] 1) (𝓝 0))
    (hP : ∀ i j, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ y' ∈ Ioo (0 : ℝ) 1, P a.e (l i y) = P a.e (l j y') → i =
        j ∧ y = y') : s true ≤ s false + 1 := by
  by_contra! hlt
  have he := Sy.pos a.e
  have hf := Sy.pos a.f
  have hTc : ContinuousOn a.T (S (h a.e)) := a.L.d.continuousOn
  have add1 : ∀ {z : ℂ}, z ∈ S (h a.e) → ∀ n : ℤ, z + n ∈ S (h a.e) := fun hz n => add_mem hz n
  -- the points with image in the lower half
  have hJ : ∀ z ∈ S (h a.e), ∀ n : ℤ, n ≠ 0 → a.T z ∈ S (h a.f / 2) → a.T (z + n) ∉ S (h a.f / 2)
      := fun z hz n hn h2 h3 =>
    hn (Sy.trans_disj a.L a.N (x := z.re) (n := n) ⟨z, hz, h2, rfl⟩ ⟨z + n, add1 hz n, h3, by simp⟩)
  -- for each curve a bound
  have key : ∀ i, ∃ ε > 0, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ n : ℤ, n = 1 ∨ n = -1 → a.T (l i y + n)
      ∈ S (h a.f / 2) → ε ≤ (a.T (l i y + n)).im := fun i => by
    have h2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), (l i y).im < h a.e / 2 := ((continuous_im.tendsto _).comp (h0
        i)).eventually_lt_const (by simpa using half_pos he)
    have h3 : ∀ᶠ y in 𝓝[<] (1 : ℝ), (a.T (l i y)).im < h a.f / 2 := (h1 i).eventually_lt_const
        (half_pos hf)
    obtain ⟨α, a1, a2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    obtain ⟨β, b1, b2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h3
    have a1 : 0 < α := a1
    have b1 : β < 1 := b1
    have hsub : Icc (α / 2) ((β + 1) / 2) ∩ Icc 0 1 ⊆ Ioo 0 1 := fun y hy => ⟨by linarith
        [hy.1.1], by linarith [hy.1.2]⟩
    have hcont : ∀ n : ℤ, ContinuousOn (fun y => (a.T (l i y + n)).im) (Icc (α / 2) ((β + 1) / 2)
        ∩ Icc 0 1) := fun n =>
      continuous_im.comp_continuousOn (hTc.comp (((hl i).mono hsub).add continuousOn_const)
          fun y hy => add1 (hm i (hsub hy)) n)
    have hb : ∀ n : ℤ, ∃ ε > 0, ∀ y ∈ Icc (α / 2) ((β + 1) / 2) ∩ Icc 0 1, ε ≤ (a.T (l i y +
        n)).im := fun n => by
      rcases (Icc (α / 2) ((β + 1) / 2) ∩ Icc 0 1).eq_empty_or_nonempty with h4 | h4
      · exact ⟨1, one_pos, fun y hy => by rw [h4] at hy; exact absurd hy (notMem_empty y)⟩
      · obtain ⟨y, hy, h5⟩ := (isCompact_Icc.inter isCompact_Icc).exists_isMinOn h4 (hcont n)
        exact ⟨_, (a.L.m (add1 (hm i (hsub hy)) n)).1, fun y' hy' => h5 hy'⟩
    obtain ⟨ε₁, c1, c2⟩ := hb 1
    obtain ⟨ε₂, d1, d2⟩ := hb (-1)
    refine ⟨min ε₁ ε₂, lt_min c1 d1, fun y hy n hn h4 => ?_⟩
    rcases lt_or_ge y (α / 2) with h5 | h5
    · have h6 : l i y ∈ S (h a.e / 2) := ⟨(hm i hy).1, a2 ⟨hy.1, by linarith⟩⟩
      exact absurd h4 (a.N _ (add_mem h6 n))
    rcases lt_or_ge ((β + 1) / 2) y with h6 | h6
    · have h7 : a.T (l i y) ∈ S (h a.f / 2) := ⟨(a.L.m (hm i hy)).1, b2 ⟨by linarith, hy.2⟩⟩
      exact absurd h4 (hJ _ (hm i hy) n (by rcases hn with rfl | rfl <;> norm_num) h7)
    · rcases hn with rfl | rfl
      · exact (min_le_left _ _).trans (c2 y ⟨⟨h5, h6⟩, hy.1.le, hy.2.le⟩)
      · exact (min_le_right _ _).trans (d2 y ⟨⟨h5, h6⟩, hy.1.le, hy.2.le⟩)
  choose ε e1 e2 using key
  set ε₀ := min (min (ε true) (ε false)) (h a.f / 2) with hε₀
  have hε : 0 < ε₀ := lt_min (lt_min (e1 _) (e1 _)) (half_pos hf)
  have hεi : ∀ i, ε₀ ≤ ε i := fun i => (min_le_left _ _).trans (by cases i <;> simp)
  -- the path
  let G : Set ℂ := {z | z ∈ S (h a.e) ∧ (a.T z).im < ε₀}
  have hG : ∀ z ∈ G, a.T z ∈ S (h a.f / 2) := fun z hz => ⟨(a.L.m hz.1).1, hz.2.trans_le
      (min_le_right _ _)⟩
  have hGl : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ n : ℤ, n = 1 ∨ n = -1 → l i y + n ∉ G :=
      fun i y hy n hn h2 => absurd ((e2 i y hy n hn (hG _ h2)).trans_lt h2.2) (not_lt.2 (hεi i))
  obtain ⟨y, hy1, hy2, hy3⟩ := (((h1 true).eventually_lt_const hε).and (((h1
      false).eventually_lt_const hε).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ)))).exists
  let E : Set ℂ := insert (s false : ℂ) (l false '' Ioo 0 1) ∪ G ∪ insert (s true : ℂ)
      (l true '' Ioo 0 1)
  have hE : ∀ z, z ∈ E ↔ (∃ i, z = s i) ∨ (∃ i, ∃ y ∈ Ioo (0 : ℝ) 1, z = l i y) ∨ z ∈ G :=
      fun z => by
    simp only [E, mem_union, mem_insert_iff, mem_image, Bool.exists_bool]
    constructor
    · rintro (((h2 | ⟨y, hy, h2⟩) | h2) | (h2 | ⟨y, hy, h2⟩))
      exacts [.inl (.inl h2), .inr (.inl (.inl ⟨y, hy, h2.symm⟩)), .inr (.inr h2), .inl (.inr h2),
          .inr (.inl (.inr ⟨y, hy, h2.symm⟩))]
    · rintro ((h2 | h2) | ((⟨y, hy, h2⟩ | ⟨y, hy, h2⟩) | h2))
      exacts [.inl (.inl (.inl h2)), .inr (.inl h2), .inl (.inl (.inr ⟨y, hy, h2.symm⟩)),
          .inr (.inr ⟨y, hy, h2.symm⟩), .inl (.inr h2)]
  have hj : JoinedIn E (s false : ℂ) (s true : ℂ) := by
    have j1 := joined_start (hl false) (h0 false) hy3
    have j2 := joined_start (hl true) (h0 true) hy3
    have j3 : JoinedIn G (l false y) (l true y) := by
      have h2 : ∀ u ∈ unitInterval, a.T (l false y) + (u : ℂ) * (a.T (l true y) - a.T (l false y))
          ∈ S (h a.f) ∧ (a.T (l false y) + (u : ℂ) * (a.T (l true y) - a.T (l false y))).im < ε₀
          := fun u hu => by
        have k1 := (a.L.m (hm false hy3)).1
        have k2 := (a.L.m (hm true hy3)).1
        have k3 : (a.T (l false y) + (u : ℂ) * (a.T (l true y) - a.T (l false y))).im = (1 - u)
            * (a.T (l false y)).im + u * (a.T (l true y)).im := by simp; ring
        have k4 : ε₀ ≤ h a.f / 2 := min_le_right _ _
        have k5 : (a.T (l false y) + (u : ℂ) * (a.T (l true y) - a.T (l false y))).im < ε₀ := by
          rw [k3]
          rcases le_total (a.T (l false y)).im (a.T (l true y)).im with k6 | k6
          · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 k6)]
          · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 k6)]
        refine ⟨⟨?_, by linarith⟩, k5⟩
        rw [k3]
        rcases hu.1.eq_or_lt with rfl | h3
        · simpa using k1
        · nlinarith [hu.2]
      refine JoinedIn.ofLine (f := fun u => a.T' (a.T (l false y) + (u : ℂ) * (a.T (l true y)
          - a.T (l false y)))) (a.L.d'.continuousOn.comp (by fun_prop) fun u hu => (h2 u hu).1)
        (by simp [a.L.l _ (hm false hy3)]) (by simp [a.L.l _ (hm true hy3)]) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨a.L.m' (h2 u hu).1, by rw [a.L.r _ (h2 u hu).1]; exact (h2 u hu).2⟩
    exact ((j1.mono (subset_union_left.trans subset_union_left)).trans (j3.mono
        (subset_union_right.trans subset_union_left))).trans (j2.mono subset_union_right).symm
  have im0 : ∀ i, ∀ y ∈ Ioo (0 : ℝ) 1, 0 < (l i y).im := fun i y hy => (hm i hy).1
  obtain ⟨z, hz, w, hw, hzw⟩ := turn (F := E) (fun z hz => by
    rcases (hE z).1 hz with ⟨i, rfl⟩ | ⟨i, y, hy, rfl⟩ | h2
    · simp
    · exact (im0 i y hy).le
    · exact h2.1.1.le) (by simp) (by simp) (by simpa using hlt) hj
  have hP1 : ∀ i j, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ y' ∈ Ioo (0 : ℝ) 1, l i y ≠ l j y' + 1 :=
      fun i j y hy y' hy' e => by
    obtain ⟨rfl, rfl⟩ := hP i j y hy y' hy' (by rw [e, (Sy.af a.e).period _ (hm j hy')])
    simp at e
  have him : z.im = w.im := by rw [hzw]; simp
  rcases (hE z).1 hz with ⟨i, rfl⟩ | ⟨i, y, hy, rfl⟩ | h2 <;> rcases (hE w).1 hw with ⟨j, rfl⟩
      | ⟨j, y', hy', rfl⟩ | h3
  · have h4 : s i = s j + 1 := by exact_mod_cast hzw
    cases i <;> cases j <;> linarith
  · have := im0 j y' hy'; rw [← him] at this; simp at this
  · have := h3.1.1; rw [← him] at this; simp at this
  · have := im0 i y hy; rw [him] at this; simp at this
  · exact hP1 i j y hy y' hy' hzw
  · exact hGl i y hy (-1) (.inr rfl) (by rw [hzw]; push_cast; rwa [add_neg_cancel_right])
  · have := h2.1.1; rw [him] at this; simp at this
  · exact hGl j y' hy' 1 (.inl rfl) (by push_cast; rwa [← hzw])
  · exact hJ w h3.1 1 one_ne_zero (hG w h3) (by push_cast; rw [← hzw]; exact hG z h2)

end MLC.Sd
