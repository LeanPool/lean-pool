/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.CenterConfig
public import LeanPool.MandelbrotLocalConnectivity.Crossing
public import LeanPool.MandelbrotLocalConnectivity.DiskModel

/-! # The cyclic order of the arms at a vertex and of the ends of their lifts

[Jas26b, Lemma 5.2(a), (b) and Lemma 6.2].

The main theorem `order` proves the field `order` of `FinOrb.Config` from other fields, the
uniformization theorem and the external rays at the
vertices (`Boettcher`, `VertexRays`, ACCEPTED). The paper says that `f^{n₋}`, a local
homeomorphism that preserves orientation, acts on the arms and
rays at the vertex as a rotation, and that "the cyclic order is preserved by the lift" (Lemma
6.2). Both are proved here, without the Jordan curve theorem.

* An arc to the vertex `v` is a path `g : ℝ → ℂ` in the coordinate `log (z - v)`, with `Re g → -∞`
  at `-∞` (`Arc`). `Below g d` compares the
  imaginary parts at the first times at which the two arcs reach a common level of `Re`. For arcs
  without common point this does not depend on the level (`sign`,
  `Below.good`): the difference `g s - d t` has a continuous logarithm on the plane.
* A holomorphic map with nonzero derivative is close to a translation in these coordinates
  (`LogForm`), so it preserves the order (`Below.map`).
* The order at the other ends is that of the angles (`Below.le_end`), both for the rays, at `∞`,
  and for the lifted arms, on the unit circle.
* `Fan.alternate`: `f^{n₋}` shifts the lifts of the rays by a fixed number of places, `ν` modulo
  `k`, so it moves the arms between the rays by the same number;
  as `ν` is prime to `k`, there is one arm between any two neighbouring rays, and the next arm is
  that of index `+ν' n₋`.
* `ends_ne`: the ends of lifted arms over different punctures are different. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.ArcOrder

/-! ## Order of disjoint arcs that go to `Re = -∞` -/

/-- a path in the logarithmic coordinate that goes to `Re = -∞`, that is, to the vertex, at `-∞` -/
structure Arc (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  bot : Tendsto (fun s => (g s).re) atBot atBot

/-- `g` reaches the level `Re (g s)` at the time `s` for the first time -/
def Good (g : ℝ → ℂ) (s : ℝ) : Prop := ∀ u < s, (g u).re < (g s).re

/-- the arcs have no common point -/
def Dis (g d : ℝ → ℂ) : Prop := ∀ s t, g s ≠ d t

/-- `d` lies above `g`: at some level, reached for the first time by both, `d` is above `g`
-/
def Below (g d : ℝ → ℂ) : Prop :=
  ∃ s t, Good g s ∧ Good d t ∧ (g s).re = (d t).re ∧ (g s).im < (d t).im

lemma Dis.symm {g d : ℝ → ℂ} (h : Dis g d) : Dis d g := fun s t e => h t s e.symm

lemma exists_log1 {H : ℝ → ℂ} (hH : Continuous H) (h0 : ∀ x, H x ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ x, exp (L x) = H x :=
  by
  obtain ⟨L, h1, h2⟩ := Sides.exists_log2 (H := fun x => H x.1) (by fun_prop) fun x => h0 _
  exact ⟨fun x => L (x, 0), by fun_prop, fun x => h2 _⟩

/-- far to the left an arc lies left of a compact piece of another one -/
lemma Arc.left {g d : ℝ → ℂ} (hg : Continuous g) (hd : Arc d) (a b : ℝ) :
    ∀ᶠ t in atBot, ∀ s ∈ uIcc a b, (d t).re < (g s).re :=
  by
  obtain ⟨s₀, -, h1⟩ :=
    (isCompact_uIcc (a := a) (b := b)).exists_isMinOn ⟨a, left_mem_uIcc⟩
      ((continuous_re.comp hg).continuousOn)
  filter_upwards [hd.bot.eventually_lt_atBot (g s₀).re] with t ht s hs
  exact ht.trans_le (h1 hs)

lemma log_mul_near {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : log (b / a) = log b - log a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have e : b / a = exp (log b - log a) := by rw [exp_sub, exp_log ha0, exp_log hb0]
  rw [e, log_exp]
  · simp [log_im]; linarith
  · simp [log_im]; linarith

/--
The main topological lemma. `g, d` are arcs without common point, and `g' - d'` is close to `g -
d`. Then the order at any pair of
first times is the same for `(g, d)` and for `(g', d')`. (The difference `g s - d t` has a
continuous logarithm on the plane.)
-/
lemma sign {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g') (hd' : Arc d')
    (h : Dis g d) (hc : ∀ s t, ‖(g' s - d' t) - (g s - d t)‖ ≤ 1 / 2 * ‖g s - d t‖)
    {s₀ t₀ s₁ t₁ : ℝ} (a1 : Good g s₀) (a2 : Good d t₀) (a3 : (g s₀).re = (d t₀).re)
    (b1 : Good g' s₁) (b2 : Good d' t₁) (b3 : (g' s₁).re = (d' t₁).re)
    (hlt : (g s₀).im < (d t₀).im) : (g' s₁).im < (d' t₁).im :=
  by
  set H : ℝ × ℝ → ℂ := fun x => g x.1 - d x.2 with hH
  set H' : ℝ × ℝ → ℂ := fun x => g' x.1 - d' x.2 with hH'
  have gc := hg.cont
  have dc := hd.cont
  have gc' := hg'.cont
  have dc' := hd'.cont
  have h0 : ∀ x, H x ≠ 0 := fun x => sub_ne_zero.2 (h _ _)
  have hq : ∀ x, ‖H' x / H x - 1‖ ≤ 1 / 2 := fun x =>
    by
    have : H' x / H x - 1 = (H' x - H x) / H x := by rw [sub_div (H' x), div_self (h0 x)]
    rw [this, norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 x))]; exact hc _ _
  have hqs : ∀ x, H' x / H x ∈ slitPlane := fun x =>
    by
    refine Or.inl ?_
    have h1 := (abs_re_le_norm (H' x / H x - 1)).trans (hq x)
    rw [sub_re, one_re] at h1
    linarith [(abs_le.1 h1).1]
  have h0' : ∀ x, H' x ≠ 0 := fun x hx => by
    have := slitPlane_ne_zero (hqs x); rw [hx, zero_div] at this; exact this rfl
  have cH : Continuous H := by fun_prop
  have cH' : Continuous H' := by fun_prop
  obtain ⟨L, cL, hL⟩ := Sides.exists_log2 cH h0
  set L' : ℝ × ℝ → ℂ := fun x => L x + log (H' x / H x) with hL'
  have cL' : Continuous L' := cL.add ((cH'.div cH h0).clog hqs)
  have eL' : ∀ x, exp (L' x) = H' x := fun x => by
    rw [hL', exp_add, hL, exp_log (slitPlane_ne_zero (hqs x)), mul_div_cancel₀ _ (h0 x)]
      -- far left times
  obtain ⟨T, T1, T2, T3, T4⟩ :
    ∃ T,
      T ≤ t₀ ∧
        T ≤ t₁ ∧
          (∀ s ∈ uIcc s₀ s₁, 0 < (H (s, T)).re) ∧ ∀ s ∈ uIcc s₀ s₁, 0 < (H' (s, T)).re :=
    by
    obtain ⟨T, h1, h2, h3, h4⟩ :=
      ((eventually_le_atBot t₀).and
          ((eventually_le_atBot t₁).and
            ((Arc.left gc hd s₀ s₁).and (Arc.left gc' hd' s₀ s₁)))).exists
    exact
      ⟨T, h1, h2, fun s hs => by simpa [hH] using h3 s hs, fun s hs => by
        simpa [hH'] using h4 s hs⟩
  obtain ⟨S, S1, S2, S3, S4⟩ :
    ∃ S,
      S ≤ s₀ ∧
        S ≤ s₁ ∧
          (∀ t ∈ uIcc t₀ t₁, (H (S, t)).re < 0) ∧ ∀ t ∈ uIcc t₀ t₁, (H' (S, t)).re < 0 :=
    by
    obtain ⟨T, h1, h2, h3, h4⟩ :=
      ((eventually_le_atBot s₀).and
          ((eventually_le_atBot s₁).and
            ((Arc.left dc hg t₀ t₁).and (Arc.left dc' hg' t₀ t₁)))).exists
    exact
      ⟨T, h1, h2, fun s hs => by simpa [hH] using h3 s hs, fun s hs => by
        simpa [hH'] using h4 s hs⟩
        -- generic pieces
  have slit : ∀ {z : ℂ}, z ≠ 0 → 0 ≤ z.re → z ∈ slitPlane := fun {z} hz hr =>
    by
    rcases hr.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun h2 => hz (Complex.ext h1.symm h2)
  have pieceT :
    ∀ (K : ℝ × ℝ → ℂ) (M : ℝ × ℝ → ℂ),
      Continuous K →
        Continuous M →
          (∀ x, exp (M x) = K x) →
            (∀ x, K x ≠ 0) →
              ∀ s t,
                T ≤ t →
                  (∀ u ∈ Icc T t, 0 ≤ (K (s, u)).re) →
                    M (s, t) - log (K (s, t)) = M (s, T) - log (K (s, T)) :=
    by
    intro K M cK cM e K0 s t ht hr
    have :=
      Lin.lift_sub_log (S := Icc T t) isPreconnected_Icc (L := fun u => M (s, u)) (v :=
        fun u => K (s, u)) (κ := 1) (by fun_prop) (by fun_prop)
        (fun u hu => slit (K0 _) (hr u hu)) (fun u hu => by rw [e, one_mul])
        (right_mem_Icc.2 ht) (left_mem_Icc.2 ht)
    exact this
  have pieceS :
    ∀ (K : ℝ × ℝ → ℂ) (M : ℝ × ℝ → ℂ),
      Continuous K →
        Continuous M →
          (∀ x, exp (M x) = K x) →
            (∀ x, K x ≠ 0) →
              ∀ s t,
                S ≤ s →
                  (∀ u ∈ Icc S s, (K (u, t)).re ≤ 0) →
                    M (s, t) - log (-K (s, t)) = M (S, t) - log (-K (S, t)) :=
    by
    intro K M cK cM e K0 s t hs hr
    have :=
      Lin.lift_sub_log (S := Icc S s) isPreconnected_Icc (L := fun u => M (u, t)) (v :=
        fun u => -K (u, t)) (κ := -1) (by fun_prop) (by fun_prop)
        (fun u hu => slit (neg_ne_zero.2 (K0 _)) (by rw [neg_re]; linarith [hr u hu]))
        (fun u hu => by rw [e]; ring) (right_mem_Icc.2 hs) (left_mem_Icc.2 hs)
    exact this
  have wk : ∀ {k : ℝ → ℂ} {a : ℝ}, Good k a → ∀ u ≤ a, (k u).re ≤ (k a).re :=
    fun {k a} hk u hu => by
    rcases hu.lt_or_eq with h1 | rfl
    · exact (hk u h1).le
    · exact le_rfl
  have p1 :=
    pieceT H L cH cL hL h0 s₀ t₀ T1 fun u hu => by
      simp only [hH, sub_re]
      linarith only [wk a2 u hu.2, a3]
  have p2 :=
    pieceS H L cH cL hL h0 s₀ t₀ S1 fun u hu => by
      simp only [hH, sub_re]
      linarith only [wk a1 u hu.2, a3]
  have p3 :=
    pieceT H' L' cH' cL' eL' h0' s₁ t₁ T2 fun u hu => by
      simp only [hH', sub_re]
      linarith only [wk b2 u hu.2, b3]
  have p4 :=
    pieceS H' L' cH' cL' eL' h0' s₁ t₁ S2 fun u hu => by
      simp only [hH', sub_re]
      linarith only [wk b1 u hu.2, b3]
        -- along the far left
  have p5 : L (s₀, T) - log (H (s₀, T)) = L (s₁, T) - log (H (s₁, T)) :=
    Lin.lift_sub_log (S := uIcc s₀ s₁) isPreconnected_uIcc (L := fun u => L (u, T)) (v :=
      fun u => H (u, T)) (κ := 1) (by fun_prop) (by fun_prop) (fun u hu => Or.inl (T3 u hu))
      (fun u hu => by rw [hL, one_mul]) left_mem_uIcc right_mem_uIcc
  have p6 : L (S, t₀) - log (-H (S, t₀)) = L (S, t₁) - log (-H (S, t₁)) :=
    Lin.lift_sub_log (S := uIcc t₀ t₁) isPreconnected_uIcc (L := fun u => L (S, u)) (v :=
      fun u => -H (S, u)) (κ := -1) (by fun_prop) (by fun_prop)
      (fun u hu => Or.inl (by rw [neg_re]; linarith [S3 u hu]))
      (fun u hu => by rw [hL]; ring) left_mem_uIcc right_mem_uIcc
  have p7 : L' (s₁, T) - log (H' (s₁, T)) = L (s₁, T) - log (H (s₁, T)) := by
    simp only [hL']; rw [log_mul_near (T3 _ right_mem_uIcc) (T4 _ right_mem_uIcc)]; ring
  have p8 : L' (S, t₁) - log (-H' (S, t₁)) = L (S, t₁) - log (-H (S, t₁)) := by
    simp only [hL'];
    rw [← neg_div_neg_eq,
      log_mul_near (by rw [neg_re]; linarith [S3 _ right_mem_uIcc])
        (by rw [neg_re]; linarith [S4 _ right_mem_uIcc])];
    ring
  have key :
    log (H (s₀, t₀)) - log (-H (s₀, t₀)) = log (H' (s₁, t₁)) - log (-H' (s₁, t₁)) := by
    linear_combination -p1 + p2 + p3 - p4 - p5 + p6 + p7 - p8
  have r1 : (H (s₀, t₀)).re = 0 := by simp only [hH, sub_re]; linarith
  have r2 : (H' (s₁, t₁)).re = 0 := by simp only [hH', sub_re]; linarith
  have i1 : (H (s₀, t₀)).im < 0 := by simp only [hH, sub_im]; linarith
  by_contra hcon
  have i2 : 0 < (H' (s₁, t₁)).im :=
    by
    have h1 : 0 ≤ (H' (s₁, t₁)).im := by simp only [hH', sub_im]; linarith
    exact lt_of_le_of_ne h1 fun h2 => h0' _ (Complex.ext r2 h2.symm)
  have k1 := congrArg Complex.im key
  simp only [sub_im, log_im] at k1
  rw [arg_eq_neg_pi_div_two_iff.2 ⟨r1, i1⟩,
    arg_eq_pi_div_two_iff.2 ⟨by simp [r1], by simpa using i1⟩,
    arg_eq_pi_div_two_iff.2 ⟨r2, i2⟩,
    arg_eq_neg_pi_div_two_iff.2 ⟨by simp [r2], by simpa using i2⟩] at k1
  linarith [Real.pi_pos]

/-- the order does not depend on the level -/
lemma Below.good {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (hb : Below g d)
    {s t : ℝ} (a1 : Good g s) (a2 : Good d t) (a3 : (g s).re = (d t).re) :
    (g s).im < (d t).im := by
  obtain ⟨s₀, t₀, b1, b2, b3, b4⟩ := hb
  exact sign hg hd hg hd h (fun s t => by simp) b1 b2 b3 a1 a2 a3 b4

/-- every level between is reached, for the first time -/
lemma Arc.exists_good {g : ℝ → ℂ} (hg : Arc g) {b x : ℝ} (hx : x ≤ (g b).re) :
    ∃ s ≤ b, Good g s ∧ (g s).re = x :=
  by
  have hc : Continuous fun s => (g s).re := continuous_re.comp hg.cont
  set A : Set ℝ := {s | x ≤ (g s).re} with hA
  have hAc : IsClosed A := isClosed_le continuous_const hc
  obtain ⟨m, hm⟩ := eventually_atBot.1 (hg.bot.eventually_lt_atBot x)
  have hbd : BddBelow A :=
    ⟨m, fun s hs => by by_contra hlt; exact absurd (hm s (not_le.1 hlt).le) (not_lt.2 hs)⟩
  have hmem : sInf A ∈ A := hAc.csInf_mem ⟨b, hx⟩ hbd
  have hlt : ∀ u < sInf A, (g u).re < x := fun u hu => by
    by_contra h
    exact absurd (csInf_le hbd (not_lt.1 h : u ∈ A)) (not_le.2 hu)
  have hle : (g (sInf A)).re ≤ x :=
    by
    have h1 : Tendsto (fun s => (g s).re) (𝓝[<] sInf A) (𝓝 (g (sInf A)).re) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact
      le_of_tendsto h1
        (by filter_upwards [self_mem_nhdsWithin] with u hu using (hlt u hu).le)
  have e : (g (sInf A)).re = x := le_antisymm hle hmem
  exact ⟨sInf A, csInf_le hbd hx, fun u hu => by rw [e]; exact hlt u hu, e⟩

/-- a common low level -/
lemma exists_good2 {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (a : ℝ) :
    ∃ s ≤ a, ∃ t ≤ a, Good g s ∧ Good d t ∧ (g s).re = (d t).re :=
  by
  obtain ⟨s, h1, h2, h3⟩ := hg.exists_good (min_le_left (g a).re (d a).re)
  obtain ⟨t, h4, h5, h6⟩ := hd.exists_good (min_le_right (g a).re (d a).re)
  exact ⟨s, h1, t, h4, h2, h5, h3.trans h6.symm⟩

lemma Below.trans {g d e : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (he : Arc e) (h : Dis g d)
    (h' : Dis d e) (h1 : Below g d) (h2 : Below d e) : Below g e :=
  by
  obtain ⟨s, a1, a2, a3⟩ := hg.exists_good ((min_le_left (g 0).re (min (d 0).re (e 0).re)))
  obtain ⟨t, b1, b2, b3⟩ :=
    hd.exists_good ((min_le_right (g 0).re (min (d 0).re (e 0).re)).trans (min_le_left _ _))
  obtain ⟨u, c1, c2, c3⟩ :=
    he.exists_good
      ((min_le_right (g 0).re (min (d 0).re (e 0).re)).trans (min_le_right _ _))
  exact
    ⟨s, u, a2, c2, a3.trans c3.symm,
      (h1.good hg hd h a2 b2 (a3.trans b3.symm)).trans
        (h2.good hd he h' b2 c2 (b3.trans c3.symm))⟩

lemma Below.not {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (h1 : Below g d) :
    ¬Below d g := fun h2 => by
  obtain ⟨s, t, b1, b2, b3, b4⟩ := h2
  exact absurd (h1.good hg hd h b2 b1 b3.symm) (not_lt.2 b4.le)

lemma below_or {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) : Below g d ∨ Below d g := by
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 hg hd 0
  rcases lt_trichotomy (g s).im (d t).im with h4 | h4 | h4
  · exact Or.inl ⟨s, t, h1, h2, h3, h4⟩
  · exact absurd (Complex.ext h3 h4) (h s t)
  · exact Or.inr ⟨t, s, h2, h1, h3.symm, h4⟩

/-- change of the parameter by a translation -/
lemma Arc.shift {g : ℝ → ℂ} (hg : Arc g) (a : ℝ) : Arc fun s => g (s + a) :=
  ⟨by have := hg.cont; fun_prop, hg.bot.comp (tendsto_atBot_add_const_right _ a tendsto_id)⟩

lemma Good.shift {g : ℝ → ℂ} {a s : ℝ} (h : Good (fun s => g (s + a)) s) : Good g (s + a) :=
  fun u hu => by
  have := h (u - a) (by linarith)
  simpa using this

lemma below_shift {g d : ℝ → ℂ} {a b : ℝ}
    (h : Below (fun s => g (s + a)) fun s => d (s + b)) : Below g d :=
  by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s + a, t + b, h1.shift, h2.shift, h3, h4⟩

/-- vertical translations -/
lemma Arc.add {g : ℝ → ℂ} (hg : Arc g) (y : ℝ) : Arc fun s => g s + y * I :=
  ⟨by have := hg.cont; fun_prop, by simpa using hg.bot⟩

lemma good_add {g : ℝ → ℂ} {y s : ℝ} : Good (fun s => g s + y * I) s ↔ Good g s := by simp [Good]

lemma Below.add {g d : ℝ → ℂ} (h : Below g d) (y : ℝ) :
    Below (fun s => g s + y * I) fun s => d s + y * I :=
  by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, good_add.2 h1, good_add.2 h2, by simpa using h3, by simpa using h4⟩

/-- a map of a left half-plane that is close to a translation preserves the order -/
lemma Below.map {g d g' d' : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (hg' : Arc g') (hd' : Arc d')
    (h : Dis g d) {G : ℂ → ℂ} {R : ℝ}
    (hG : ∀ z w : ℂ, z.re < R → w.re < R → ‖(G z - G w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖)
    (e1 : ∀ᶠ s in atBot, g' s = G (g s)) (e2 : ∀ᶠ s in atBot, d' s = G (d s))
    (hb : Below g d) : Below g' d' :=
  by
  obtain ⟨a, ha⟩ :=
    eventually_atBot.1
      (e1.and (e2.and ((hg.bot.eventually_lt_atBot R).and (hd.bot.eventually_lt_atBot R))))
  have hT : ∀ {g : ℝ → ℂ}, Arc g → Arc fun s => g (min s a) := fun {g} hg =>
    ⟨hg.cont.comp (by fun_prop),
      hg.bot.congr'
        (by filter_upwards [eventually_le_atBot a] with s hs; rw [min_eq_left hs])⟩
  have hTg : ∀ {g : ℝ → ℂ} {s : ℝ}, s ≤ a → Good g s → Good (fun s => g (min s a)) s :=
    fun {g s} hs h u hu => by
      simp only [min_eq_left hs, min_eq_left (hu.le.trans hs)]
      exact h u hu
  obtain ⟨s₀, a1, t₀, a2, a3, a4, a5⟩ := exists_good2 hg hd a
  obtain ⟨s₁, b1, t₁, b2, b3, b4, b5⟩ := exists_good2 hg' hd' a
  refine ⟨s₁, t₁, b3, b4, b5, ?_⟩
  have :=
    sign (hT hg) (hT hd) (hT hg') (hT hd') (fun s t => h _ _)
      (fun s t => by
        obtain ⟨c1, -, c3, -⟩ := ha (min s a) (min_le_right _ _)
        obtain ⟨-, c2, -, c4⟩ := ha (min t a) (min_le_right _ _)
        rw [c1, c2]; exact hG _ _ c3 c4)
      (hTg a1 a3) (hTg a2 a4) (by simpa only [min_eq_left a1, min_eq_left a2] using a5)
      (hTg b1 b3) (hTg b2 b4) (by simpa only [min_eq_left b1, min_eq_left b2] using b5)
      (by simpa only [min_eq_left a1, min_eq_left a2] using hb.good hg hd h a3 a4 a5)
  simpa only [min_eq_left b1, min_eq_left b2] using this

/-- the order at the other ends of the arcs -/
lemma Below.le_end {g d : ℝ → ℂ} (hg : Arc g) (hd : Arc d) (h : Dis g d) (hb : Below g d)
    (H :
      ∀ s,
        ∀ᶠ t in atTop,
          (g s).re < (g t).re ∧
            (d s).re < (g t).re ∧ (g s).re < (d t).re ∧ (d s).re < (d t).re)
    {a b : ℝ} (ha : Tendsto (fun s => (g s).im) atTop (𝓝 a))
    (hb' : Tendsto (fun s => (d s).im) atTop (𝓝 b)) : a ≤ b :=
  by
  by_contra hlt
  have h1 := ha.eventually_const_lt (show (a + b) / 2 < a by linarith)
  have h2 := hb'.eventually_lt_const (show b < (a + b) / 2 by linarith)
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1
      (h1.and h2)
        -- maxima up to the time `T`
  have hmax : ∀ {k : ℝ → ℂ}, Arc k → ∃ m, ∀ s ≤ T, (k s).re ≤ (k m).re := fun {k} hk =>
    by
    obtain ⟨m, hm⟩ := eventually_atBot.1 (hk.bot.eventually_le_atBot (k T).re)
    obtain ⟨x, -, hx⟩ :=
      (isCompact_uIcc (a := m) (b := T)).exists_isMaxOn ⟨T, right_mem_uIcc⟩
        ((continuous_re.comp hk.cont).continuousOn)
    refine ⟨x, fun s hs => ?_⟩
    rcases le_total s m with h3 | h3
    · exact (hm s h3).trans (hx right_mem_uIcc)
    · exact hx (Icc_subset_uIcc ⟨h3, hs⟩)
  obtain ⟨m, hm⟩ := hmax hg
  obtain ⟨m', hm'⟩ := hmax hd
  obtain ⟨t, ⟨c1, c2, c3, c4⟩, c5, c6, c7, c8⟩ := ((H m).and (H m')).exists
  obtain ⟨s₁, -, a2, a3⟩ := hg.exists_good (min_le_left (g t).re (d t).re)
  obtain ⟨t₁, -, b2, b3⟩ := hd.exists_good (min_le_right (g t).re (d t).re)
  have hs : T ≤ s₁ := by
    by_contra h5
    have := hm s₁ (not_le.1 h5).le
    rw [a3] at this
    exact absurd this (not_le.2 (lt_min c1 c3))
  have ht : T ≤ t₁ := by
    by_contra h5
    have := hm' t₁ (not_le.1 h5).le
    rw [b3] at this
    exact absurd this (not_le.2 (lt_min c6 c8))
  have := hb.good hg hd h a2 b2 (a3.trans b3.symm)
  linarith [(hT s₁ hs).1, (hT t₁ ht).2]

/-! ## Continuous logarithms, and the local form of a map in the logarithmic coordinate -/

/--
continuous logarithms of the same function on a connected set differ by a multiple of `2πi`
-/
lemma log_unique {S : Set ℝ} (hS : IsPreconnected S) (hne : S.Nonempty) {L M : ℝ → ℂ}
    (hL : ContinuousOn L S) (hM : ContinuousOn M S) (h : ∀ s ∈ S, exp (L s) = exp (M s)) :
    ∃ n : ℤ, ∀ s ∈ S, L s = M s + (2 * π * n : ℝ) * I :=
  by
  obtain ⟨a, ha⟩ := hne
  have e : ∀ s ∈ S, exp (L s - M s) = 1 := fun s hs => by
    rw [exp_sub, h s hs, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (e a ha)
  refine ⟨n, fun s hs => ?_⟩
  have :=
    Lin.lift_sub_log hS (L := fun s => L s - M s) (v := fun _ => 1) (κ := 1) (hL.sub hM)
      continuousOn_const (fun _ _ => one_mem_slitPlane)
      (fun s hs => by rw [e s hs, one_mul]) hs ha
  simp only [log_one, sub_zero] at this
  rw [hn] at this
  push_cast; linear_combination this

/-- a continuous logarithm of a convergent function converges -/
lemma log_tendsto {M : ℝ → ℂ} (hM : Continuous M) {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : Tendsto (fun s => exp (M s)) atTop (𝓝 ζ)) :
    ∃ l : ℂ, exp l = ζ ∧ Tendsto M atTop (𝓝 l) :=
  by
  have h1 : Tendsto (fun s => exp (M s) / ζ) atTop (𝓝 1) := by
    simpa [div_self hζ] using h.div_const ζ
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1 (h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  have h2 : ∀ s ∈ Ici T, M s - log (exp (M s) / ζ) = M T - log (exp (M T) / ζ) :=
    fun s hs =>
    Lin.lift_sub_log (S := Ici T) isPreconnected_Ici (L := M) (v := fun s => exp (M s) / ζ)
      (κ := ζ) hM.continuousOn (by fun_prop) (fun s hs => hT s hs)
      (fun s hs => by field_simp) hs self_mem_Ici
  have h3 : Tendsto M atTop (𝓝 (M T - log (exp (M T) / ζ))) :=
    by
    have := (h1.clog one_mem_slitPlane).const_add (M T - log (exp (M T) / ζ))
    rw [log_one, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop T] with s hs
    linear_combination -(h2 s hs)
  exact ⟨_, tendsto_nhds_unique ((continuous_exp.tendsto _).comp h3) h, h3⟩

/-- the logarithmic coordinate of a path to the vertex `a` -/
lemma arc_of {g p : ℝ → ℂ} {a : ℂ} (hg : Continuous g) (he : ∀ s, exp (g s) = p s - a)
    (hp : Tendsto p atBot (𝓝 a)) : Arc g :=
  by
  refine ⟨hg, ?_⟩
  have h1 : Tendsto (fun s => ‖p s - a‖) atBot (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (hp.sub_const a).norm, Eventually.of_forall fun s => ?_⟩
    rw [← he, mem_Ioi, norm_exp]; exact Real.exp_pos _
  refine (Real.tendsto_log_nhdsGT_zero.comp h1).congr fun s => ?_
  rw [Function.comp_apply, ← he, norm_exp, Real.log_exp]

/-- the local form of a holomorphic map with nonzero derivative in the logarithmic coordinates -/
structure LogForm (F : ℂ → ℂ) (a b : ℂ) (R : ℝ) (G : ℂ → ℂ) : Prop where
  eq : ∀ z : ℂ, z.re < R → exp (G z) = F (a + exp z) - b
  add : ∀ (z : ℂ) (n : ℤ), G (z + (2 * π * n : ℝ) * I) = G z + (2 * π * n : ℝ) * I
  near : ∀ z w : ℂ, z.re < R → w.re < R → ‖(G z - G w) - (z - w)‖ ≤ 1 / 2 * ‖z - w‖
  cont : ContinuousOn G {z | z.re < R}

lemma exists_logForm {F : ℂ → ℂ} {a b μ : ℂ} (hF : AnalyticAt ℂ F a) (hb : F a = b)
    (hd : HasDerivAt F μ a) (hμ : μ ≠ 0) : ∃ R G, LogForm F a b R G :=
  by
  set q : ℂ → ℂ := dslope F a with hq
  have hqa : AnalyticAt ℂ q a := by obtain ⟨p, hp⟩ := hF; exact ⟨_, hp.dslope_fslope⟩
  have hq0 : q a = μ := by rw [hq, dslope_same, hd.deriv]
  have hqe : ∀ x, F x - b = (x - a) * q x := fun x => by
    rw [← hb]
    exact (sub_smul_dslope F a x).symm
  set ψ : ℂ → ℂ := fun h => log (q (a + h) / μ) with hψ
  have hψa : AnalyticAt ℂ ψ 0 :=
    by
    have h1 : AnalyticAt ℂ (fun h : ℂ => q (a + h)) 0 :=
      AnalyticAt.comp_of_eq (g := q) (f := fun h => a + h) hqa (by fun_prop) (by simp)
    refine AnalyticAt.clog (h1.div_const) ?_
    simp only [add_zero, hq0, div_self hμ]; exact one_mem_slitPlane
  have hqc : ∀ᶠ h in 𝓝 (0 : ℂ), q (a + h) ≠ 0 :=
    by
    have : ContinuousAt (fun h => q (a + h)) 0 :=
      ContinuousAt.comp_of_eq (g := q) (f := fun h => a + h) hqa.continuousAt (by fun_prop)
        (by simp)
    refine this.eventually_ne ?_
    simpa [hq0] using hμ
  set K := ‖deriv ψ 0‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  have hdb : ∀ᶠ h in 𝓝 (0 : ℂ), ‖deriv ψ h‖ < K :=
    hψa.deriv.continuousAt.norm.eventually_lt_const (by rw [hK]; linarith)
  obtain ⟨ρ, hρ, hall⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hqc.and (hdb.and hψa.eventually_analyticAt))
  set r := min ρ (1 / (2 * K)) with hr
  have hr0 : 0 < r := lt_min hρ (by positivity)
  have hmem : ∀ z : ℂ, z.re < Real.log r → ‖exp z‖ < r := fun z hz => by
    rw [norm_exp]
    exact (Real.lt_log_iff_exp_lt hr0).1 hz
  have hmem' : ∀ z : ℂ, z.re < Real.log r → exp z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff]; exact (hmem z hz).trans_le (min_le_left _ _)
  have hder :
    ∀ z : ℂ,
      z.re < Real.log r → HasDerivAt (fun z => ψ (exp z)) (deriv ψ (exp z) * exp z) z :=
    fun z hz =>
    HasDerivAt.comp (h₂ := ψ) (h := exp) z
      (hall _ (hmem' z hz)).2.2.differentiableAt.hasDerivAt (hasDerivAt_exp z)
  refine
    ⟨Real.log r, fun z => z + log μ + ψ (exp z), fun z hz => ?_, fun z n => ?_,
      fun z w hz hw => ?_, ?_⟩
  · have h1 := (hall _ (hmem' z hz)).1
    rw [exp_add, exp_add, exp_log hμ, hψ, exp_log (div_ne_zero h1 hμ), hqe]
    field_simp; ring
  · have : exp (z + (2 * π * n : ℝ) * I) = exp z := by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    simp only [this]; ring
  · have hconv : Convex ℝ {z : ℂ | z.re < Real.log r} := convex_halfSpace_re_lt _
    have :=
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun z => ψ (exp z))
        (C := 1 / 2) (fun x hx => (hder x hx).hasDerivWithinAt)
        (fun x hx => by
          rw [norm_mul]
          have h1 := (hall _ (hmem' x hx)).2.1
          have h2 := (hmem x hx).trans_le (min_le_right _ _)
          calc
            _ ≤ K * (1 / (2 * K)) := by gcongr
            _ = 1 / 2 := by field_simp)
        hw hz
    convert this using 2; ring
  · exact
      (continuousOn_id.add continuousOn_const).add fun z hz =>
        (hder z hz).continuousAt.continuousWithinAt

/--
a logarithmic lift of an arc `p` to the vertex `a`, and one of its image under `F`, differ near
the vertex by `G` and a constant
translation, which can be removed -/
lemma LogForm.adjust {F G : ℂ → ℂ} {a b : ℂ} {R : ℝ} (hG : LogForm F a b R G) {g g' : ℝ → ℂ}
    (hg : Arc g) (hg' : Continuous g') (he : ∀ s, exp (g' s) = F (a + exp (g s)) - b) :
    ∃ n : ℤ, ∀ᶠ s in atBot, G (g s) = g' s + (2 * π * n : ℝ) * I :=
  by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hg.bot.eventually_lt_atBot R)
  obtain ⟨n, hn⟩ :=
    log_unique (S := Iic T) isPreconnected_Iic ⟨T, self_mem_Iic⟩ (L := fun s => G (g s))
      (M := g') (hG.cont.comp hg.cont.continuousOn fun s hs => hT s hs) hg'.continuousOn
      fun s hs => by rw [hG.eq _ (hT s hs), he]
  exact ⟨n, eventually_atBot.2 ⟨T, fun s hs => hn s hs⟩⟩

/-! ## The ends of lifts of arcs to different punctures are different -/

section ends
open MLC.FinOrb

lemma cov_locInj {Y : Set ℂ} {Q : ℂ → ℂ} {v : ℂ} (hQ : DiskCov Y Q v) :
    IsLocallyInjective ((ball (0 : ℂ) 1).domRestrict Q) :=
  by
  rw [isLocallyInjective_iff_nhds]
  intro z
  obtain ⟨e, he, heq⟩ := hQ.cov.isLocalHomeomorphOn z (hQ.maps z (mem_ball_zero_iff.1 z.property))
  exact ⟨e.source, e.open_source.mem_nhds he, heq ▸ e.injOn⟩

/-- uniqueness of lifts of paths to the based disk -/
lemma cov_unique {Y : Set ℂ} {Q : ℂ → ℂ} {v : ℂ} (hQ : DiskCov Y Q v) {S : Set ℝ}
    (hS : IsPreconnected S) {g d : ℝ → ℂ} (hg : ContinuousOn g S) (hd : ContinuousOn d S)
    (hg1 : ∀ s ∈ S, ‖g s‖ < 1) (hd1 : ∀ s ∈ S, ‖d s‖ < 1) (h : ∀ s ∈ S, Q (g s) = Q (d s))
    {a : ℝ} (ha : a ∈ S) (e : g a = d a) : ∀ s ∈ S, g s = d s :=
  by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have h1 :=
    (T2Space.isSeparatedMap ((ball (0 : ℂ) 1).domRestrict Q)).eq_of_comp_eq (cov_locInj hQ)
      (g₁ := fun s : S => (⟨g s, by simpa using hg1 s s.property⟩ : ball (0 : ℂ) 1)) (g₂ :=
      fun s : S => (⟨d s, by simpa using hd1 s s.property⟩ : ball (0 : ℂ) 1))
      (Continuous.subtype_mk hg.domRestrict fun s => by simpa using hg1 s s.property)
      (Continuous.subtype_mk hd.domRestrict fun s => by simpa using hd1 s s.property)
      (funext fun s => h s s.property) ⟨a, ha⟩ (Subtype.ext e)
  exact fun s hs => congrArg Subtype.val (congrFun h1 ⟨s, hs⟩)

lemma ycay_sub_one (a z : ℍ) : ycay a z - 1 = (conj (a : ℂ) - a) / (z - conj (a : ℂ)) := by
  have := conj_sub_ne z a
  rw [ycay]; field_simp; ring

lemma ycay_tendsto (a : ℍ) {u : ℝ → ℍ} {l : Filter ℝ}
    (hu : Tendsto (fun s => (u s).im) l atTop) : Tendsto (fun s => ycay a (u s)) l (𝓝 1) :=
  by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s => ‖conj (a : ℂ) - a‖ * ((u s).im)⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hu).const_mul ‖conj (a : ℂ) - a‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h1
  rw [ycay_sub_one, norm_div, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (u s).im_pos ?_) (norm_nonneg _)
  refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
  have := a.im_pos
  simp only [sub_im, conj_im, UpperHalfPlane.coe_im]; linarith

/-- the covering of the based disk on the half-plane -/
lemma toCov {Y : Set ℂ} {Q : ℂ → ℂ} {v : ℂ} (hQ : DiskCov Y Q v) {p : ℍ → ℂ} (hp : Cov Y p)
    (o : ℍ) : Cov Y fun z => Q (ycay o z) :=
  by
  have hyd : ∀ z : ℍ, DifferentiableAt ℂ (fun w : ℂ => (w - o) / (w - conj (o : ℂ))) z :=
    fun z => (hd_ycay o z).differentiableAt
  have hyc : Continuous (ycay o) := by
    unfold ycay
    exact
      (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (UpperHalfPlane.continuous_coe.sub continuous_const) fun z => conj_sub_ne z o
  let e : ℍ ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun z => ⟨ycay o z, by simpa using norm_ycay_lt o z⟩
      invFun := fun u => ⟨cay o u, cay_im o (mem_ball_zero_iff.1 u.property)⟩
      left_inv := fun z => UpperHalfPlane.ext (cay_ycay o z)
      right_inv := fun u =>
        Subtype.ext
          (by
            obtain ⟨z, hz⟩ := ycay_surj o (mem_ball_zero_iff.1 u.property)
            have : (⟨cay o u, cay_im o (mem_ball_zero_iff.1 u.property)⟩ : ℍ) = z :=
              UpperHalfPlane.ext (by change cay o u = z; rw [← hz, cay_ycay])
            simp only [this]; exact hz)
      continuous_toFun := Continuous.subtype_mk hyc fun z => by simpa using norm_ycay_lt o z
      continuous_invFun :=
        by
        rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
        have h : ContinuousOn (cay o) (ball 0 1) := fun u hu =>
          (diff_cay o (by simpa using hu)).continuousAt.continuousWithinAt
        exact h.domRestrict }
  refine
    ⟨fun z => ?_, hQ.cov.comp_homeomorph e, fun z => hQ.maps _ (norm_ycay_lt o z),
      fun y hy => ?_⟩
  · have h1 : Hol fun z : ℍ => Q (ycay o z) :=
      hol_of (g := fun w => Q ((w - o) / (w - conj (o : ℂ))))
        (fun z =>
          DifferentiableAt.comp (g := Q) (f := fun w : ℂ => (w - o) / (w - conj (o : ℂ)))
            (z : ℂ)
            (hQ.diff.differentiableAt
              (isOpen_ball.mem_nhds (by simpa [ycay] using norm_ycay_lt o z)))
            (hyd z))
        fun z => rfl
    exact h1 z
  · obtain ⟨a₀, ha₀⟩ := hp.surj v (hQ.zero ▸ hQ.maps 0 (by simp))
    obtain ⟨F, ⟨-, h2⟩, -⟩ :=
      hQ.cov.existsUnique_continuousMap_lifts (⟨p, hp.hol.continuous⟩ : C(ℍ, ℂ)) (a₀ := a₀)
        (e₀ := ⟨0, by simp⟩) (by rw [ContinuousMap.coe_mk, ha₀]; exact hQ.zero) hp.maps
    obtain ⟨z, hz⟩ := hp.surj y hy
    refine ⟨e.symm (F z), ?_⟩
    have e1 : ycay o (e.symm (F z)) = F z := congrArg Subtype.val (e.apply_symm_apply (F z))
    rw [e1, ← hz]; exact congrFun h2 z

/-- the lift of an arm in the coordinate at the puncture -/
lemma arm_coord {Y : Set ℂ} {Q : ℂ → ℂ} {v : ℂ} (hQ : DiskCov Y Q v) {w : ℂ} {p : ℍ → ℂ}
    (hp : Cusp Y w p) {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (hB' : deriv B 0 ≠ 0) (h0 : B 0 = w) (hY : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B t ∈ Y) {η : ℂ}
    (hA : ArmLift Q B η) (o : ℍ) :
    ∃ (g k : ℍ → ℍ) (a : ℍ),
      (∀ z, Q (ycay o (g z)) = p z) ∧
        (∀ z, p (k z) = Q (ycay o z)) ∧
          (∀ z, g (k z) = z) ∧ ∀ z, ycay o (g z) = η * ycay a z :=
  by
  obtain ⟨γ, c1, c2, -, c4⟩ := hA
  obtain ⟨L, τ, l1, l2, -, l4, l5⟩ := hp.exists_L hB hB' h0 hY
  have hpi := Real.pi_pos
  set t : ℝ → ℝ := fun s => Real.exp (-(2 * π * s)) with ht
  have ht1 : ∀ s, 0 < s → t s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by have := mul_pos hpi hs; linarith)⟩
  have htc : Continuous t := by fun_prop
  obtain ⟨b, hb⟩ := ycay_surj o (c2 _ (ht1 1 one_pos)).1
  have hq := toCov hQ hp.toCov o
  obtain ⟨g, k, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ :=
    hp.toCov.exists_iso hq (a := L (ii 1)) (b := b)
      (by rw [hb, (c2 _ (ht1 1 one_pos)).2, l2, ee_ii one_pos])
  obtain ⟨ζ, hζ, b2⟩ := FinOrb.rot a1 a8 (k o)
  rw [a7] at b2
  have hyc : Continuous (ycay o) := by
    unfold ycay
    exact
      (UpperHalfPlane.continuous_coe.sub continuous_const).div
        (UpperHalfPlane.continuous_coe.sub continuous_const) fun z => conj_sub_ne z o
  have heq :=
    cov_unique hQ (S := Ioi (0 : ℝ)) isPreconnected_Ioi (g := fun s =>
      ycay o (g (L (ii s)))) (d := fun s => γ (t s))
      ((hyc.comp (a1.upc.comp l1.upc)).comp_continuousOn continuousOn_ii)
      (c1.comp htc.continuousOn ht1) (fun s _ => norm_ycay_lt _ _)
      (fun s hs => (c2 _ (ht1 s hs)).1)
      (fun s hs => by rw [a3, l2, ee_ii hs, (c2 _ (ht1 s hs)).2]) (a := 1)
      (mem_Ioi.2 one_pos) (by rw [a5, hb])
  have him : Tendsto (fun s => (L (ii s)).im) atTop atTop :=
    by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := l5 (ee (ii s)) (by simpa using ee_mem (ii s))
    have h2 := congrArg Complex.im (l4 (ii s))
    rw [add_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, ii_im hs] at h2
    simp only [id]; linarith
  have h1 : Tendsto (fun s => ycay o (g (L (ii s)))) atTop (𝓝 (ζ * 1)) :=
    ((ycay_tendsto (k o) him).const_mul ζ).congr fun s => (b2 _).symm
  have h2 : Tendsto (fun s => γ (t s)) atTop (𝓝 η) :=
    by
    refine
      c4.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => Real.exp_pos _⟩)
    exact
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π))
  have h3 : ζ * 1 = η :=
    tendsto_nhds_unique h1
      (h2.congr'
        (by filter_upwards [eventually_gt_atTop 0] with s hs using (heq s hs).symm))
  rw [mul_one] at h3
  exact ⟨g, k, k o, a3, a4, a7, h3 ▸ b2⟩

/--
**Lemma 6.2**: the ends of the lifts of the arms are distinct, since they lie over different
punctures
-/
theorem ends_ne (hU : CuspUniformization) {S : Finset ℂ} {Q : ℂ → ℂ} {v : ℂ}
    (hQ : DiskCov (S : Set ℂ)ᶜ Q v) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S)
    (hne : w₁ ≠ w₂) {B₁ B₂ : ℂ → ℂ} (hB₁ : DifferentiableOn ℂ B₁ (ball 0 1))
    (hB₁' : deriv B₁ 0 ≠ 0) (h₁ : B₁ 0 = w₁)
    (hY₁ : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B₁ t ∈ (S : Set ℂ)ᶜ)
    (hB₂ : DifferentiableOn ℂ B₂ (ball 0 1)) (hB₂' : deriv B₂ 0 ≠ 0) (h₂ : B₂ 0 = w₂)
    (hY₂ : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B₂ t ∈ (S : Set ℂ)ᶜ) {η : ℂ} (hη : η ≠ 0)
    (hA₁ : ArmLift Q B₁ η) (hA₂ : ArmLift Q B₂ η) : False :=
  by
  have hYo : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨p₁, hp₁⟩ :=
    hU _ w₁ hYo (isConnected_compl_finset S) (by simpa using hw₁)
      (eventually_compl_finset S _) ⟨w₂, hne.symm, by simpa using hw₂⟩
  obtain ⟨p₂, hp₂⟩ :=
    hU _ w₂ hYo (isConnected_compl_finset S) (by simpa using hw₂)
      (eventually_compl_finset S _) ⟨w₁, hne, by simpa using hw₁⟩
  obtain ⟨g₁, k₁, a₁, c1, -, -, c4⟩ := arm_coord hQ hp₁ hB₁ hB₁' h₁ hY₁ hA₁ (ii 1)
  obtain ⟨g₂, k₂, a₂, d1, d2, d3, d4⟩ := arm_coord hQ hp₂ hB₂ hB₂' h₂ hY₂ hA₂ (ii 1)
  have hε : 0 < ‖w₁ - w₂‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hne); linarith
  obtain ⟨H₁, hH₁, e1⟩ := hp₁.tendsto hε
  obtain ⟨H₂, hH₂, e2⟩ := hp₂.tendsto hε
  have ha₁ := a₁.im_pos
  have ha₂ := a₂.im_pos
  set y := H₁ + a₁.im * H₂ / a₂.im + 1 with hy
  have hy0 : 0 < y := by positivity
  set z := ii y with hz
  have hzim : z.im = y := ii_im hy0
  set z' := k₂ (g₁ z) with hz'
  have e3 : ycay a₁ z = ycay a₂ z' :=
    by
    refine mul_left_cancel₀ hη ?_
    rw [← c4, ← d4, hz', d3]
  have e4 : p₁ z = p₂ z' := by rw [hz', d2, c1]
  have e5 : a₁.im * z'.im = a₂.im * z.im :=
    by
    have h1 : ycay a₁ z - 1 = ycay a₂ z' - 1 := by rw [e3]
    rw [ycay_sub_one, ycay_sub_one,
      div_eq_div_iff (conj_sub_ne _ _) (conj_sub_ne _ _)] at h1
    have h2 := congrArg Complex.re h1
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re] at h2
    linarith
  have e6 : H₂ < z'.im := by
    rw [hzim] at e5
    have h1 : a₁.im * H₂ < a₂.im * y :=
      by
      have : a₂.im * y = a₂.im * H₁ + a₁.im * H₂ + a₂.im := by rw [hy]; field_simp
      nlinarith [mul_pos ha₂ hH₁]
    rw [← e5] at h1
    exact lt_of_mul_lt_mul_left h1 ha₁.le
  have e7 : H₁ < z.im := by
    rw [hzim, hy]; have : 0 < a₁.im * H₂ / a₂.im := by positivity
    linarith
  have f1 := e1 z e7
  have f2 := e2 z' e6
  rw [← e4] at f2
  have := norm_sub_le_norm_sub_add_norm_sub w₁ (p₁ z) w₂
  rw [norm_sub_rev w₁ (p₁ z)] at this
  linarith

end ends

/-! ## The arms and the rays at a vertex: Lemma 5.2(a), (b) -/

/-- `α` is a logarithmic lift of the arc `p` to the vertex `v` -/
structure IsLog (v : ℂ) (p α : ℝ → ℂ) : Prop where
  arc : Arc α
  eq : ∀ s, exp (α s) = p s - v

lemma IsLog.add {v : ℂ} {p α : ℝ → ℂ} (h : IsLog v p α) (n : ℤ) :
    IsLog v p fun s => α s + (2 * π * n : ℝ) * I :=
  ⟨h.arc.add _, fun s => by
    rw [← h.eq, exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩⟩

lemma IsLog.unique {v : ℂ} {p α β : ℝ → ℂ} (h : IsLog v p α) (h' : IsLog v p β) :
    ∃ n : ℤ, β = fun s => α s + (2 * π * n : ℝ) * I :=
  by
  obtain ⟨n, hn⟩ :=
    log_unique isPreconnected_univ univ_nonempty h'.arc.cont.continuousOn
      h.arc.cont.continuousOn fun s _ => by rw [h.eq, h'.eq]
  exact ⟨n, funext fun s => hn s (mem_univ _)⟩

lemma exists_isLog {v : ℂ} {p : ℝ → ℂ} (hp : Continuous p) (h0 : ∀ s, p s ≠ v)
    (hl : Tendsto p atBot (𝓝 v)) : ∃ α, IsLog v p α :=
  by
  obtain ⟨α, h1, h2⟩ :=
    exists_log1 (H := fun s => p s - v) (by fun_prop) fun s => sub_ne_zero.2 (h0 s)
  exact ⟨α, arc_of h1 h2 hl, h2⟩

/--
The arms `a j` and the logarithmic lifts `R r` of the rays at a vertex `v` that is fixed by `F`.
`F` maps the arm `j` to the arm `j + 1` and
the ray `r` to the ray `r + ν`; the rays are numbered in their order. -/
structure Fan (F : ℂ → ℂ) (v : ℂ) (k : ℕ) (ν : ℤ) (a R : ℤ → ℝ → ℂ) : Prop where
  k_pos : 0 < k
  form : ∃ ρ G, LogForm F v v ρ G
  a_cont : ∀ j, Continuous (a j)
  a_ne : ∀ j s, a j s ≠ v
  a_lim : ∀ j, Tendsto (a j) atBot (𝓝 v)
  a_per : ∀ j, a (j + k) = a j
  a_dyn : ∀ j, ∃ e : ℝ, ∀ s, F (a j s) = a (j + 1) (s + e)
  R_arc : ∀ r, Arc (R r)
  R_per : ∀ r s, R (r + k) s = R r s + (2 * π : ℝ) * I
  R_dis : ∀ r r', r ≠ r' → Dis (R r) (R r')
  R_succ : ∀ r, Below (R r) (R (r + 1))
  R_dyn : ∃ e : ℝ, ∀ r s, F (v + exp (R r s)) = v + exp (R (r + ν) (s + e))
  dis : ∀ r j s t, exp (R r s) ≠ a j t - v

namespace Fan
variable {F : ℂ → ℂ} {v : ℂ} {k : ℕ} {ν : ℤ} {a R : ℤ → ℝ → ℂ} (P : Fan F v k ν a R)
include P

lemma R_add (r n : ℤ) (s : ℝ) : R (r + k * n) s = R r s + (2 * π * n : ℝ) * I :=
  by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r + (k : ℤ) * (n + 1) = r + k * n + k by ring, P.R_per, ih];
    push_cast; ring
  | pred n ih =>
    have := P.R_per (r + k * (-n - 1)) s
    rw [show r + (k : ℤ) * (-n - 1) + k = r + k * (-n) by ring, ih] at this
    push_cast at this ⊢; linear_combination -this

lemma R_lt {r r' : ℤ} (h : r < r') : Below (R r) (R r') :=
  by
  have : ∀ n : ℕ, Below (R r) (R (r + 1 + n)) := fun n => by
    induction n with
    | zero => simpa using P.R_succ r
    | succ n ih =>
      have h1 := P.R_succ (r + 1 + n)
      rw [show r + 1 + (n : ℤ) + 1 = r + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact
        ih.trans (P.R_arc _) (P.R_arc _) (P.R_arc _) (P.R_dis _ _ (by omega))
          (P.R_dis _ _ (by push_cast; omega)) h1
  have h1 := this (r' - r - 1).toNat
  rwa [Int.toNat_of_nonneg (by omega), show r + 1 + (r' - r - 1) = r' by ring] at h1

lemma lt_of_R {r r' : ℤ} (h : Below (R r) (R r')) (hne : r ≠ r') : r < r' := by
  by_contra h1
  exact h.not (P.R_arc _) (P.R_arc _) (P.R_dis _ _ hne) (P.R_lt (by omega))

lemma a_per' {j j' : ℤ} (h : (k : ℤ) ∣ j - j') : a j = a j' := Center.Data.per_congr P.a_per h

/-- the arc `α` lies between the rays `r` and `r + 1` -/
def Pos (R : ℤ → ℝ → ℂ) (α : ℝ → ℂ) (r : ℤ) : Prop := Below (R r) α ∧ Below α (R (r + 1))

lemma dis_log {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) (r : ℤ) : Dis (R r) α := fun s t e =>
  P.dis r j s t (by rw [e, hα.eq])

lemma exists_pos {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) : ∃ r, Pos R α r :=
  by
  have hk : (0 : ℤ) < k := by exact_mod_cast P.k_pos
  obtain ⟨s, -, t, -, h1, h2, h3⟩ := exists_good2 (P.R_arc 0) hα.arc 0
  have hpi := Real.two_pi_pos
  have key : ∀ m : ℤ, R (k * m) = fun s => R 0 s + (2 * π * m : ℝ) * I := fun m =>
    funext fun s => by rw [← P.R_add, zero_add]
  obtain ⟨m, hm⟩ := exists_int_lt (((α t).im - (R 0 s).im) / (2 * π))
  obtain ⟨m', hm'⟩ := exists_int_gt (((α t).im - (R 0 s).im) / (2 * π))
  rw [lt_div_iff₀ hpi] at hm
  rw [div_lt_iff₀ hpi] at hm'
  have b1 : Below (R (k * m)) α :=
    ⟨s, t, by rw [key]; exact good_add.2 h1, h2, by rw [key]; simpa using h3, by
      rw [key]; simp; linarith⟩
  have b2 : Below α (R (k * m')) :=
    ⟨t, s, h2, by rw [key]; exact good_add.2 h1, by rw [key]; simpa using h3.symm, by
      rw [key]; simp; linarith⟩
  obtain ⟨r, hr, hmax⟩ :=
    Int.exists_greatest_of_bdd (P := fun r => Below (R r) α)
      ⟨k * m', fun r hr => by
        by_contra h
        exact
          (hr.not (P.R_arc _) hα.arc (P.dis_log hα r))
            (b2.trans hα.arc (P.R_arc _) (P.R_arc _) (P.dis_log hα _).symm
              (P.R_dis _ _ (by omega)) (P.R_lt (not_le.1 h)))⟩
      ⟨_, b1⟩
  refine ⟨r, hr, ?_⟩
  rcases below_or (P.R_arc (r + 1)) hα.arc (P.dis_log hα _) with h | h
  · have := hmax _ h; omega
  · exact h

lemma pos_le {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) {r r' : ℤ} (h : Pos R α r)
    (h' : Pos R α r') : r' ≤ r := by
  by_contra hlt
  have h1 : Below α (R r') :=
    by
    rcases eq_or_lt_of_le (show r + 1 ≤ r' by omega) with e | e
    · rw [← e]; exact h.2
    · exact
        h.2.trans hα.arc (P.R_arc _) (P.R_arc _) (P.dis_log hα _).symm
          (P.R_dis _ _ (by omega)) (P.R_lt e)
  exact h1.not hα.arc (P.R_arc _) (P.dis_log hα _).symm h'.1

lemma pos_unique {j : ℤ} {α : ℝ → ℂ} (hα : IsLog v (a j) α) {r r' : ℤ} (h : Pos R α r)
    (h' : Pos R α r') : r = r' :=
  le_antisymm (P.pos_le hα h' h) (P.pos_le hα h h')

lemma pos_add {α : ℝ → ℂ} {r : ℤ} (h : Pos R α r) (n : ℤ) :
    Pos R (fun s => α s + (2 * π * n : ℝ) * I) (r + k * n) :=
  by
  have e : ∀ r : ℤ, R (r + k * n) = fun s => R r s + (2 * π * n : ℝ) * I := fun r =>
    funext fun s => P.R_add r n s
  refine ⟨by rw [e]; exact h.1.add _, ?_⟩
  rw [show r + (k : ℤ) * n + 1 = r + 1 + k * n by ring, e]; exact h.2.add _

/-- `F` shifts the rays by a fixed number of places, and the arms with them -/
lemma exists_shift :
    ∃ p : ℤ → ℤ,
      (∀ r, (k : ℤ) ∣ p r - (r + ν)) ∧
        ∀ (j : ℤ) (α β : ℝ → ℂ),
          IsLog v (a j) α →
            IsLog v (a (j + 1)) β → ∀ r, Pos R α r → ∃ n : ℤ, Pos R β (p r + k * n) :=
  by
  obtain ⟨ρ, G, hG⟩ := P.form
  obtain ⟨e, he⟩ := P.R_dyn
  have h1 : ∀ r, ∃ n : ℤ, ∀ᶠ s in atBot, G (R r s) = R (r + ν + k * n) (s + e) :=
    fun r =>
    by
    obtain ⟨n, hn⟩ :=
      hG.adjust (P.R_arc r) (g' := fun s => R (r + ν) (s + e))
        ((P.R_arc _).shift e).cont fun s => by rw [he, add_sub_cancel_left]
    exact ⟨n, hn.mono fun s hs => by rw [hs, P.R_add]⟩
  choose n hn using h1
  set p : ℤ → ℤ := fun r => r + ν + k * n r with hp
  have hmono : ∀ r r', r < r' → p r < p r' := fun r r' h =>
    by
    have hne : p r ≠ p r' := fun h2 =>
      by
      obtain ⟨T, hT⟩ :=
        eventually_atBot.1
          ((hn r).and
            ((hn r').and
              (((P.R_arc r).bot.eventually_lt_atBot ρ).and
                ((P.R_arc r').bot.eventually_lt_atBot ρ))))
      obtain ⟨c1, c2, c3, c4⟩ := hT T le_rfl
      have c5 := hG.near _ _ c3 c4
      have c6 : r + ν + k * n r = r' + ν + k * n r' := h2
      rw [c1, c2, c6, sub_self, zero_sub, norm_neg] at c5
      have c7 : 0 < ‖R r T - R r' T‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (P.R_dis _ _ h.ne T T))
      linarith
    refine P.lt_of_R (below_shift (a := e) (b := e) ?_) hne
    exact
      (P.R_lt h).map (P.R_arc _) (P.R_arc _) ((P.R_arc _).shift e)
        ((P.R_arc _).shift e) (P.R_dis _ _ h.ne) hG.near
        ((hn r).mono fun s hs => hs.symm) ((hn r').mono fun s hs => hs.symm)
  have hper : ∀ r, p (r + k) = p r + k := fun r =>
    by
    by_contra hne
    obtain ⟨s, c1, c2⟩ := ((hn r).and (hn (r + k))).exists
    have c3 := hG.add (R r s) 1
    rw [c1, ← P.R_add, mul_one, c2, ← P.R_add, mul_one] at c3
    exact P.R_dis _ _ hne _ _ c3
  have hge : ∀ (r : ℤ) (m : ℕ), p r + m ≤ p (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hmono (r + m) (r + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega);
      push_cast at this ⊢; omega
  have hsucc : ∀ r, p (r + 1) = p r + 1 := fun r =>
    by
    have h1 := hmono r (r + 1) (by omega)
    have hk := P.k_pos
    have h2 := hge (r + 1) (k - 1)
    rw [show r + 1 + ((k - 1 : ℕ) : ℤ) = r + k by omega, hper] at h2
    omega
  refine ⟨p, fun r => ⟨n r, by simp only [hp]; ring⟩, fun j α β hα hβ r hr => ?_⟩
  obtain ⟨e', he'⟩ := P.a_dyn j
  obtain ⟨m, hm⟩ :=
    hG.adjust hα.arc (g' := fun s => β (s + e')) (hβ.arc.shift e').cont fun s => by
      rw [hβ.eq, hα.eq, add_sub_cancel, he']
  have hβ' := hβ.add m
  have e1 : ∀ᶠ s in atBot, (fun s => β (s + e') + (2 * π * m : ℝ) * I) s = G (α s) :=
    hm.mono fun s hs => hs.symm
  have k1 : Pos R (fun s => β s + (2 * π * m : ℝ) * I) (p r) :=
    by
    constructor
    · exact
        below_shift (a := e) (b := e')
          (hr.1.map (P.R_arc _) hα.arc ((P.R_arc _).shift e) (hβ'.arc.shift e')
            (P.dis_log hα _) hG.near ((hn r).mono fun s hs => hs.symm) e1)
    · rw [← hsucc]
      exact
        below_shift (a := e') (b := e)
          (hr.2.map hα.arc (P.R_arc _) (hβ'.arc.shift e') ((P.R_arc _).shift e)
            (P.dis_log hα _).symm hG.near e1 ((hn (r + 1)).mono fun s hs => hs.symm))
  refine ⟨-m, ?_⟩
  have k2 := P.pos_add k1 (-m)
  convert k2 using 2
  push_cast; ring

/-- the place of the arm `j` is `j ν` places after that of the arm `0` -/
lemma place :
    ∃ r₀ : ℤ,
      ∀ (j : ℕ) (α : ℝ → ℂ),
        IsLog v (a j) α → ∀ r, Pos R α r → (k : ℤ) ∣ r - (r₀ + j * ν) :=
  by
  obtain ⟨α₀, hα₀⟩ := exists_isLog (P.a_cont 0) (P.a_ne 0) (P.a_lim 0)
  obtain ⟨r₀, hr₀⟩ := P.exists_pos hα₀
  obtain ⟨p, hp, hp'⟩ := P.exists_shift
  refine ⟨r₀, fun j => ?_⟩
  induction j with
  | zero =>
    intro α hα r hr
    obtain ⟨n, rfl⟩ := hα₀.unique (by simpa using hα)
    rw [P.pos_unique hα hr (P.pos_add hr₀ n)]
    exact ⟨n, by push_cast; ring⟩
  | succ j ih =>
    intro β hβ r hr
    obtain ⟨α, hα⟩ := exists_isLog (P.a_cont j) (P.a_ne j) (P.a_lim j)
    obtain ⟨q, hq⟩ := P.exists_pos hα
    obtain ⟨n, hn⟩ := hp' j α β hα (by simpa using hβ) q hq
    rw [P.pos_unique hβ hr hn]
    obtain ⟨x, hx⟩ := ih α hα q hq
    obtain ⟨y, hy⟩ := hp q
    exact ⟨x + y + n, by push_cast; linear_combination hx + hy⟩

/--
**[Jas26b, Lemma 5.2(a), (b)], the order.** In the logarithmic coordinate at the vertex the arms
and the rays alternate, and the `r`-th arm in the
positive order is the arm of index `r ν'`, where `ν ν' ≡ 1` modulo `k`; so `F` takes each arm to
the one that is `ν` places further.
-/
theorem alternate {ν' : ℤ} (hν : (k : ℤ) ∣ ν * ν' - 1) :
    ∃ (U : ℤ → ℝ → ℂ) (r₀ : ℤ),
      (∀ r, IsLog v (a (r * ν')) (U r)) ∧
        (∀ r s, U (r + k) s = U r s + (2 * π : ℝ) * I) ∧
          ∀ r, Below (R (r₀ + r)) (U r) ∧ Below (U r) (R (r₀ + r + 1)) :=
  by
  obtain ⟨r₀, hr₀⟩ := P.place
  have hk : (0 : ℤ) < k := by exact_mod_cast P.k_pos
  have h1 : ∀ r : ℤ, ∃ U, IsLog v (a (r * ν')) U ∧ Pos R U (r₀ + r) := fun r =>
    by
    obtain ⟨α, hα⟩ := exists_isLog (P.a_cont (r * ν')) (P.a_ne _) (P.a_lim _)
    obtain ⟨q, hq⟩ := P.exists_pos hα
    have hj : (((r * ν') % k).toNat : ℤ) = (r * ν') % k :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
    have hdiv : (r * ν') % k = r * ν' - k * (r * ν' / k) := Int.emod_def _ _
    have e : a (r * ν') = a (((r * ν') % k).toNat : ℤ) :=
      P.a_per' ⟨r * ν' / k, by rw [hj, hdiv]; ring⟩
    obtain ⟨x, hx⟩ := hr₀ _ α (e ▸ hα) q hq
    obtain ⟨y, hy⟩ := hν
    rw [hj, hdiv] at hx
    refine ⟨_, hα.add (-(x + r * y - r * ν' / k * ν)), ?_⟩
    have := P.pos_add hq (-(x + r * y - r * ν' / k * ν))
    convert this using 1
    linear_combination -hx - r * hy
  choose U hU hP using h1
  refine ⟨U, r₀, hU, fun r => ?_, fun r => hP r⟩
  have e : a ((r + k) * ν') = a (r * ν') := P.a_per' ⟨ν', by ring⟩
  obtain ⟨n, hn⟩ := (hU r).unique (e ▸ hU (r + k))
  have h2 := P.pos_add (hP r) n
  rw [← hn] at h2
  have h3 := P.pos_unique (hU _) (hP (r + k)) h2
  have h4 : n = 1 :=
    by
    have : (k : ℤ) * (n - 1) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 this with h | h <;> omega
  intro s
  rw [hn, h4]; simp

end Fan

/-! ## The external rays and the arms in `C` -/

open MLC.FinOrb

/--
**PROVED where used** (`Btt.boett`; Böttcher; [Mil90, 6.7, 17.3]). `Φ` is the inverse of the
Böttcher coordinate of `f_c` at `∞`, for connected `K_c`: a conformal map of
`|w| > 1` onto the complement of `K_c`, tangent to the identity at `∞`, that conjugates `w ↦ w²`
to `f_c`. (That the image is the complement of `K_c`
is not needed.) The external ray of angle `x` is `rayG Φ x`, as in `MLC/Crossing.lean`, with the
potential `G > 0` as parameter.
-/
structure Boettcher (c : ℂ) (Φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ {w | 1 < ‖w‖}
  inj : InjOn Φ {w | 1 < ‖w‖}
  step : ∀ w, 1 < ‖w‖ → f c (Φ w) = Φ (w ^ 2)
  norm : Tendsto (fun w => Φ w / w) (Bornology.cobounded ℂ) (𝓝 1)

/--
**PROVED where used** (`TnF.vertexRays_of`; [Mil00b], quoted in [Jas26b, Proposition 3.1(b)]). `k`
external rays land at the vertex `v`, their angles, lifted to the line and numbered in
increasing order, are `th r`, and `f^{n₋}`, which multiplies the angles by `2^{n₋}`, permutes them
with the combinatorial rotation number `ν / k`.
-/
structure VertexRays (k nm : ℕ) (ν : ℤ) (v : ℂ) (Φ : ℂ → ℂ) (th : ℤ → ℝ) : Prop where
  mono : StrictMono th
  per : ∀ r, th (r + k) = th r + 1
  rot : ∀ r, ∃ m : ℤ, 2 ^ nm * th r = th (r + ν) + m
  land : ∀ r, Tendsto (Crossing.rayG Φ (th r)) (𝓝[>] 0) (𝓝 v)

/-- the parameter of the arms: `t = exp (-exp s)` -/
noncomputable def E (s : ℝ) : ℝ := Real.exp (-Real.exp s)

lemma E_mem (s : ℝ) : E s ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.exp_pos _))⟩
lemma continuous_E : Continuous E := by unfold E; fun_prop
lemma norm_E (s : ℝ) : ‖(E s : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_of_nonneg (E_mem s).1.le]; exact (E_mem s).2

lemma E_bot : Tendsto E atBot (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => (E_mem s).2⟩
  have := (Real.continuous_exp.tendsto _).comp (Real.tendsto_exp_atBot.neg)
  rw [neg_zero, Real.exp_zero] at this
  exact this

lemma E_top : Tendsto E atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop,
      Eventually.of_forall fun s => (E_mem s).1⟩

lemma exp_shift (e : ℕ) (s : ℝ) : Real.exp (s + e * Real.log 2) = 2 ^ e * Real.exp s := by
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos, mul_comm]

lemma E_pow (e : ℕ) (s : ℝ) : (E s : ℂ) ^ 2 ^ e = E (s + e * Real.log 2) := by
  rw [E, E, exp_shift, ← ofReal_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

section rays
variable {c : ℂ} {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ)
include hΦ

lemma Boettcher.iter (n : ℕ) : ∀ w : ℂ, 1 < ‖w‖ → (f c)^[n] (Φ w) = Φ (w ^ 2 ^ n) := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply, hΦ.step w hw,
      ih _ (by rw [norm_pow]; exact one_lt_pow₀ hw two_ne_zero), ← pow_mul, pow_succ']

/-- the rays escape -/
lemma Boettcher.escape {w : ℂ} (hw : 1 < ‖w‖) (C : ℝ) : ∃ n : ℕ, C < ‖(f c)^[n] (Φ w)‖ := by
  have h1 : Tendsto (fun n : ℕ => ‖w‖ ^ 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hw).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun n : ℕ => w ^ 2 ^ n) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]; simpa using h1
  have h3 : ∀ᶠ n : ℕ in atTop, 1 / 2 < ‖Φ (w ^ 2 ^ n) / w ^ 2 ^ n‖ :=
    ((hΦ.norm.comp h2).norm).eventually_const_lt (by norm_num)
  obtain ⟨n, a1, a2⟩ := (h3.and (h1.eventually_gt_atTop (2 * |C|))).exists
  refine ⟨n, ?_⟩
  rw [hΦ.iter n w hw]
  have h0 : 0 < ‖w‖ ^ 2 ^ n := by positivity
  rw [norm_div, norm_pow, lt_div_iff₀ h0] at a1
  linarith [le_abs_self C]

end rays

section main
variable {c : ℂ} {k nm : ℕ} {ν ν' : ℤ} {v w : ℤ → ℂ} {B : ℤ → ℂ → ℂ}

/-- an iterate along the arms -/
lemma arm_iter
    (B_step :
      ∀ i,
        ∀ t : ℂ,
          ‖t‖ < 1 → f c (B i t) = B (i + 1) (if ((k * nm : ℕ) : ℤ) ∣ i then t ^ 2 else t))
    (m : ℕ) : ∀ i, ∃ e : ℕ, ∀ t : ℂ, ‖t‖ < 1 → (f c)^[m] (B i t) = B (i + m) (t ^ 2 ^ e) :=
  by
  induction m with
  | zero => exact fun i => ⟨0, fun t _ => by simp⟩
  | succ m ih =>
    intro i
    obtain ⟨e, he⟩ := ih (i + 1)
    have hi : i + 1 + (m : ℤ) = i + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hi] at he
    by_cases h : ((k * nm : ℕ) : ℤ) ∣ i
    · refine ⟨e + 1, fun t ht => ?_⟩
      rw [Function.iterate_succ_apply, B_step i t ht, ite_eq_left h,
        he _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero), ←
        pow_mul, pow_succ']
    · refine ⟨e, fun t ht => ?_⟩
      rw [Function.iterate_succ_apply, B_step i t ht, ite_eq_right h, he t ht]

lemma vertex_iter (v_step : ∀ i, f c (v i) = v (i + 1)) (m : ℕ) (i : ℤ) :
    (f c)^[m] (v i) = v (i + m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, v_step, ih]; congr 1; push_cast; ring

/-- the arms and the vertices are bounded -/
lemma arms_bounded (hn : 0 < k * nm) (B_per : ∀ i, B (i + (k * nm : ℕ)) = B i)
    (B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1))
    (B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i))) :
    ∃ C : ℝ, (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ‖B i t‖ ≤ C) ∧ ∀ i, ‖v i‖ ≤ C :=
  by
  have h1 : ∀ i, ∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖B i t‖ ≤ C := fun i =>
    by
    obtain ⟨t₀, ht₀, h2⟩ : ∃ t₀ < (1 : ℝ), ∀ t ∈ Ioo t₀ 1, ‖B i t‖ < ‖v i‖ + 1 :=
      (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1
        ((B_lim i).norm.eventually_lt_const (lt_add_one _))
    have h3 : ContinuousOn (fun t : ℝ => ‖B i t‖) (Icc 0 t₀) :=
      ((B_diff i).continuousOn.comp (by fun_prop) fun t ht => by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht.1];
          exact ht.2.trans_lt ht₀).norm
    obtain ⟨D, hD⟩ := (isCompact_Icc.image_of_continuousOn h3).bddAbove
    refine ⟨max D (‖v i‖ + 1), fun t ht => ?_⟩
    rcases le_or_gt t t₀ with h | h
    · exact (hD ⟨t, ⟨ht.1.le, h⟩, rfl⟩).trans (le_max_left _ _)
    · exact (h2 t ⟨h, ht.2⟩).le.trans (le_max_right _ _)
  choose D hD using h1
  have hn' : (0 : ℤ) < ((k * nm : ℕ) : ℤ) := by exact_mod_cast hn
  have h4 : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ‖B i t‖ ≤ ∑ j ∈ Finset.range (k * nm), |D j| :=
    fun i t ht =>
    by
    have hj : (((i % (k * nm : ℕ)).toNat : ℕ) : ℤ) = i % (k * nm : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    have e : B i = B ((i % (k * nm : ℕ)).toNat : ℤ) :=
      Center.Data.per_congr B_per (by rw [hj]; exact Int.dvd_self_sub_emod)
    rw [e]
    refine
      ((hD _ t ht).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j : ℕ => |D j|) (fun _ _ => abs_nonneg _) ?_)
    rw [Finset.mem_range]; have := Int.emod_lt_of_pos i hn'; omega
  exact
    ⟨_, h4, fun i =>
      le_of_tendsto (B_lim i).norm
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using h4 i t ht)⟩

/-- a vertex lies in no basin -/
lemma vertex_notMem (hk : 2 ≤ k) (hnm : 0 < nm) (v_per : ∀ i, v (i + nm) = v i)
    (B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1))
    (B_inj : ∀ i, InjOn (B i) (ball 0 1))
    (B_disj :
      ∀ i j, ¬((k * nm : ℕ) : ℤ) ∣ j - i → Disjoint (B i '' ball 0 1) (B j '' ball 0 1))
    (B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i))) (i l : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1) : B l z ≠ v i := by
  intro h
  have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have ha := (B_diff l).analyticAt (isOpen_ball.mem_nhds hz')
  have hm : B l '' ball 0 1 ∈ 𝓝 (v i) :=
    by
    rw [← h, ←
      ha.hasStrictDerivAt.map_nhds_eq
        (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball (B_diff l) (B_inj l) hz')]
    exact image_mem_map (isOpen_ball.mem_nhds hz')
  have key : ∀ l', v l' = v i → ((k * nm : ℕ) : ℤ) ∣ l' - l := fun l' hl' =>
    by
    by_contra hnd
    have h1 := B_lim l'
    rw [hl'] at h1
    obtain ⟨t, h2, h3⟩ :=
      ((h1.eventually hm).and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact
      Set.disjoint_left.1 (B_disj l l' hnd) h2
        ⟨t, by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h3.1.le]; exact h3.2,
          rfl⟩
  have h1 := dvd_sub (key (i + nm) (v_per i)) (key i rfl)
  rw [show i + (nm : ℤ) - l - (i - l) = nm by ring] at h1
  have h2 := Int.le_of_dvd (by exact_mod_cast hnm) h1
  have h3 : k * nm ≤ nm := by exact_mod_cast h2
  nlinarith

/-- the arms at the vertex `v i`, in the parameter `s` -/
noncomputable def armPath (B : ℤ → ℂ → ℂ) (nm : ℕ) (i j : ℤ) (s : ℝ) : ℂ := B (i + j * nm) (E s)

/-- **Lemma 5.2(a), (b)**: the arms and the external rays at the vertex `v i` satisfy the
hypotheses of `Fan.alternate` `R r` is a logarithm of the ray of angle `th r`. -/
theorem exists_fan (two_le : 2 ≤ k) (nm_pos : 0 < nm) (v_per : ∀ i, v (i + nm) = v i)
    (B_per : ∀ i, B (i + (k * nm : ℕ)) = B i)
    (v_step : ∀ i, f c (v i) = v (i + 1)) (B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1))
        (B_inj : ∀ i, InjOn (B i) (ball 0 1))
    (B_disj : ∀ i j, ¬ ((k * nm : ℕ) : ℤ) ∣ j - i → Disjoint (B i '' ball 0 1) (B j '' ball 0 1))
    (B_step : ∀ i, ∀ t : ℂ, ‖t‖ < 1 → f c (B i t) = B (i + 1) (if ((k * nm : ℕ) : ℤ)
        ∣ i then t ^ 2 else t))
    (B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i))) {μ : ℂ} (mult : ∀ i,
        HasDerivAt (f c)^[nm] μ (v i)) (μ_ne : μ ≠ 0)
    {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ) (i : ℤ) {th : ℤ → ℝ} (hR : VertexRays k nm ν (v i) Φ th) :
    ∃ R : ℤ → ℝ → ℂ, Fan (f c)^[nm] (v i) k ν (armPath B nm i) R ∧
      ∀ r, IsLog (v i) (fun s => Φ (exp (Real.exp s + 2 * π * I * th r))) (R r) := by
  have v_per' : ∀ j : ℤ, v (i + j * nm) = v i := fun j => Center.Data.per_congr v_per ⟨j, by ring⟩
  obtain ⟨C, hC, hCv⟩ := arms_bounded (Nat.mul_pos (by omega) nm_pos) B_per B_diff B_lim
  -- the point of the ray `r`
  set W : ℤ → ℝ → ℂ := fun r s => exp (Real.exp s + 2 * π * I * th r) with hW
  have hWn : ∀ r s, ‖W r s‖ = Real.exp (Real.exp s) := fun r s => Crossing.norm_exp_ray _ _
  have hW1 : ∀ r s, 1 < ‖W r s‖ := fun r s => by rw [hWn]; exact Real.one_lt_exp_iff.2 (Real.exp_pos
    _)
  have hWc : ∀ r, Continuous (W r) := fun r => by fun_prop
  have hray : ∀ r s, Crossing.rayG Φ (th r) (Real.exp s) = Φ (W r s) := fun r s => rfl
  have hne_v : ∀ r s, Φ (W r s) ≠ v i := fun r s h => by
    obtain ⟨n, hn⟩ := hΦ.escape (hW1 r s) C
    rw [h, vertex_iter v_step] at hn
    exact absurd (hCv _) (not_le.2 hn)
  have hne_a : ∀ r s l t, Φ (W r s) ≠ B l (E t) := fun r s l t h => by
    obtain ⟨n, hn⟩ := hΦ.escape (hW1 r s) C
    obtain ⟨e, he⟩ := arm_iter B_step n l
    rw [h, he _ (norm_E t), E_pow] at hn
    exact absurd (hC _ _ (E_mem _)) (not_le.2 hn)
  have hcΦ : ∀ r, Continuous fun s => Φ (W r s) := fun r =>
    continuousOn_univ.1 (hΦ.diff.continuousOn.comp (hWc r).continuousOn fun s _ => hW1 r s)
  have hland : ∀ r, Tendsto (fun s => Φ (W r s)) atBot (𝓝 (v i)) := fun r =>
    (hR.land r).comp (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot, Eventually.of_forall fun s
        => Real.exp_pos s⟩)
  -- the lifts, normalized at infinity
  have h1 : ∀ r, ∃ R : ℝ → ℂ, IsLog (v i) (fun s => Φ (W r s)) R ∧ Tendsto (fun s => R s -
      (Real.exp s + 2 * π * I * th r)) atTop (𝓝 0) := fun r => by
    obtain ⟨M, hM⟩ := exists_isLog (hcΦ r) (hne_v r) (hland r)
    have hinf : Tendsto (W r) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [hWn]; exact Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
    have h2 : Tendsto (fun s => exp (M s - (Real.exp s + 2 * π * I * th r))) atTop (𝓝 1) := by
      have h3 := (hΦ.norm.comp hinf).sub ((tendsto_inv₀_cobounded.comp hinf).const_mul (v i))
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun s => ?_
      rw [exp_sub, hM.eq, sub_div]; rfl
    obtain ⟨l, hl, h4⟩ := log_tendsto (by have := hM.arc.cont; fun_prop) one_ne_zero h2
    obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hl
    refine ⟨_, hM.add (-n), ?_⟩
    have h5 := h4.sub_const (n * (2 * π * I))
    rw [sub_self] at h5
    refine h5.congr fun s => ?_
    push_cast; ring
  choose R hRl hRt using h1
  have hRp : ∀ r (n : ℤ) s, R (r + k * n) s = R r s + (2 * π * n : ℝ) * I := by
    intro r n
    have hth : th (r + k * n) = th r + n := by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [show r + (k : ℤ) * (n + 1) = r + k * n + k by ring,
          hR.per, ih]; push_cast; ring
      | pred n ih =>
        have := hR.per (r + k * (-n - 1))
        rw [show r + (k : ℤ) * (-n - 1) + k = r + k * (-n) by ring, ih] at this
        push_cast at this ⊢; linarith
    have e1 : W (r + k * n) = W r := funext fun s => by
      simp only [hW]; rw [hth, exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    obtain ⟨m, hm⟩ := (hRl r).unique (by have := hRl (r + k * n); rwa [e1] at this)
    have h3 := (hRt (r + k * n)).sub (hRt r)
    rw [sub_zero, hm] at h3
    have h4 : Tendsto (fun _ : ℝ => ((2 * π * m : ℝ) * I - 2 * π * I * n : ℂ)) atTop (𝓝 0) :=
        h3.congr fun s => by
      rw [hth]; push_cast; ring
    have h5 := tendsto_nhds_unique tendsto_const_nhds h4
    have h6 : (m : ℂ) = n := by
      have : (2 * π * I : ℂ) * (m - n) = 0 := by rw [← h5]; push_cast; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_pi_I_ne_zero)
    have h7 : m = n := by exact_mod_cast h6
    intro s; rw [hm, h7]
  have hRd : ∀ r r', r ≠ r' → Dis (R r) (R r') := fun r r' hne s t h => by
    have h2 := congrArg exp h
    rw [(hRl r).eq, (hRl r').eq, sub_left_inj] at h2
    have h3 := hΦ.inj (hW1 r s) (hW1 r' t) h2
    have h4 := congrArg norm h3
    rw [hWn, hWn] at h4
    have hst : s = t := Real.exp_injective (Real.exp_injective h4)
    subst hst
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h3
    have h5 : (2 * π * I : ℂ) * (th r - th r' - n) = 0 := by linear_combination hn
    have h6 := (mul_eq_zero.1 h5).resolve_left two_pi_I_ne_zero
    have h7 : th r = th r' + n := by
      have : ((th r - th r' - n : ℝ) : ℂ) = 0 := by push_cast; exact h6
      have := ofReal_eq_zero.1 this; linarith
    have hth : ∀ n : ℤ, th (r' + k * n) = th r' + n := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [show r' + (k : ℤ) * (n + 1) = r' + k * n + k by ring,
          hR.per, ih]; push_cast; ring
      | pred n ih =>
        have := hR.per (r' + k * (-n - 1))
        rw [show r' + (k : ℤ) * (-n - 1) + k = r' + k * (-n) by ring, ih] at this
        push_cast at this ⊢; linarith
    have h8 : r = r' + k * n := hR.mono.injective (by rw [h7, hth])
    rw [h8, hRp] at h
    have h9 : n = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im h
    exact hne (by rw [h8, h9]; ring)
  have hre : ∀ r, Tendsto (fun s => (R r s).re) atTop atTop := fun r => by
    have h2 := (continuous_re.tendsto _).comp (hRt r)
    refine (h2.add_atTop Real.tendsto_exp_atTop).congr fun s => ?_
    have h3 : (Real.exp s + 2 * π * I * th r : ℂ).re = Real.exp s := by rw [add_re, ofReal_re]; simp
    rw [Function.comp_apply, sub_re, h3, sub_add_cancel]
  have him : ∀ r, Tendsto (fun s => (R r s).im) atTop (𝓝 (2 * π * th r)) := fun r => by
    have h2 := ((continuous_im.tendsto _).comp (hRt r)).add_const (2 * π * th r)
    rw [zero_im, zero_add] at h2
    refine h2.congr fun s => ?_
    simp
  have hanal : AnalyticAt ℂ (f c)^[nm] (v i) :=
    ((Differentiable.iterate (by unfold f; fun_prop) nm).differentiableOn (s := univ)).analyticAt
        univ_mem
  have hFv : (f c)^[nm] (v i) = v i := by rw [vertex_iter v_step, v_per]
  refine ⟨R, ⟨by omega, exists_logForm hanal hFv (mult i) μ_ne, fun j => ?_, fun j s => ?_,
      fun j => ?_, fun j => ?_, fun j => ?_, fun r => (hRl r).arc,
    fun r s => ?_, hRd, fun r => ?_, ⟨nm * Real.log 2, fun r s => ?_⟩, fun r j s t h => ?_⟩, hRl⟩
  · exact continuousOn_univ.1 ((B_diff _).continuousOn.comp (continuous_ofReal.comp
      continuous_E).continuousOn fun s _ => by simpa using norm_E s)
  · exact vertex_notMem two_le nm_pos v_per B_diff B_inj B_disj B_lim i _ (norm_E s)
  · have := (B_lim (i + j * nm)).comp E_bot
    rwa [v_per'] at this
  · funext s
    simp only [armPath]
    rw [show i + (j + (k : ℤ)) * nm = i + j * nm + (k * nm : ℕ) by push_cast; ring, B_per]
  · obtain ⟨e, he⟩ := arm_iter B_step nm (i + j * nm)
    refine ⟨e * Real.log 2, fun s => ?_⟩
    simp only [armPath]
    rw [he _ (norm_E s), E_pow, show i + (j + 1) * (nm : ℤ) = i + j * nm + nm by ring]
  · have := hRp r 1 s
    rwa [mul_one, Int.cast_one, mul_one] at this
  · have hd := hRd r (r + 1) (by omega)
    rcases below_or (hRl r).arc (hRl (r + 1)).arc hd with h | h
    · exact h
    · have := h.le_end (hRl _).arc (hRl _).arc hd.symm (fun s => by
        filter_upwards [(hre r).eventually_gt_atTop (R r s).re, (hre r).eventually_gt_atTop (R (r
            + 1) s).re, (hre (r + 1)).eventually_gt_atTop (R r s).re,
          (hre (r + 1)).eventually_gt_atTop (R (r + 1) s).re] with t a1 a2 a3 a4 using ⟨a4, a3,
              a2, a1⟩) (him _) (him _)
      have h2 := hR.mono (lt_add_one r)
      have h3 := le_of_mul_le_mul_left this Real.two_pi_pos
      linarith
  · rw [(hRl r).eq, (hRl (r + ν)).eq, add_sub_cancel, add_sub_cancel, hΦ.iter nm _ (hW1 r s)]
    congr 1
    obtain ⟨m, hm⟩ := hR.rot r
    simp only [hW]
    rw [← exp_natCast_mul, exp_eq_exp_iff_exists_int, exp_shift]
    have hm' : (2 : ℂ) ^ nm * th r = th (r + ν) + m := by exact_mod_cast hm
    exact ⟨m, by push_cast; linear_combination (2 * π * I : ℂ) * hm'⟩
  · rw [(hRl r).eq, sub_left_inj] at h
    exact hne_a _ _ _ _ h

/-! ## The order of the ends in the based disk: Lemma 6.2 -/

/-- **[Jas26b, Lemma 6.2] with Lemma 5.2(a), (b): the field `order` of `FinOrb.Config`.** The ends
of the lifts of the `k` arms at a vertex to the based disk are
distinct and in positive cyclic order, with the index step `h = ν' n₋`. The hypotheses are other
fields of `Config`, the uniformization theorem
(ACCEPTED), and the external rays (ACCEPTED). -/
theorem order (hU : CuspUniformization) (two_le : 2 ≤ k) (nm_pos : 0 < nm) (inv : (k : ℤ)
    ∣ ν * ν' - 1) (w_per : ∀ i, w (i + (k * nm : ℕ)) = w i)
    (v_per : ∀ i, v (i + nm) = v i) (B_per : ∀ i, B (i + (k * nm : ℕ)) = B i) (w_ne : ∀ i j,
        ¬ ((k * nm : ℕ) : ℤ) ∣ j - i → w j ≠ w i)
    (v_step : ∀ i, f c (v i) = v (i + 1)) (B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1))
        (B_inj : ∀ i, InjOn (B i) (ball 0 1))
    (B_zero : ∀ i, B i 0 = w i) (B_ne : ∀ i j, ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → B i z ≠ w j)
    (B_disj : ∀ i j, ¬ ((k * nm : ℕ) : ℤ) ∣ j - i → Disjoint (B i '' ball 0 1) (B j '' ball 0 1))
    (B_step : ∀ i, ∀ t : ℂ, ‖t‖ < 1 → f c (B i t) = B (i + 1) (if ((k * nm : ℕ) : ℤ)
        ∣ i then t ^ 2 else t))
    (B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i))) {μ : ℂ} (mult : ∀ i,
        HasDerivAt (f c)^[nm] μ (v i)) (μ_ne : μ ≠ 0)
    {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ) {th : ℤ → ℤ → ℝ} (hR : ∀ i, VertexRays k nm ν (v i) Φ (th i)) :
    ∀ (i : ℤ) (Q : ℂ → ℂ) (η : ℤ → ℂ), DiskCov (range w)ᶜ Q (v i) → (∀ r, ‖η r‖ = 1) →
      (∀ r : ℤ, ArmLift Q (B (i + r * (ν' * nm))) (η r)) →
      ∃ t : ℤ → ℝ, StrictMono t ∧ (∀ r, t (r + k) = t r + 2 * Real.pi) ∧ ∀ r, η r =
          exp (t r * Complex.I) := by
  intro i Q η hQ hη hA
  obtain ⟨R, P, -⟩ := exists_fan two_le nm_pos v_per B_per v_step B_diff B_inj B_disj B_step B_lim
      mult μ_ne hΦ i (hR i)
  obtain ⟨U, r₀, hUl, hUp, hUR⟩ := P.alternate inv
  have hn : 0 < k * nm := Nat.mul_pos (by omega) nm_pos
  have hn' : (0 : ℤ) < ((k * nm : ℕ) : ℤ) := by exact_mod_cast hn
  -- neighbouring arms lie in different basins
  have hnd : ∀ r : ℤ, ¬ ((k * nm : ℕ) : ℤ) ∣ (i + (r + 1) * (ν' * nm)) - (i + r * (ν' * nm)) :=
      fun r h => by
    rw [show (i + (r + 1) * (ν' * nm)) - (i + r * (ν' * nm)) = ν' * (nm : ℤ) by ring,
        Nat.cast_mul] at h
    have h1 := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast nm_pos.ne') h
    have h2 : (k : ℤ) ∣ 1 := by have := dvd_sub (h1.mul_left ν) inv; simpa using this
    have := Int.le_of_dvd one_pos h2
    omega
  -- the lifted arms
  choose γ c1 c2 c3 c4 using hA
  set p : ℤ → ℝ → ℂ := fun r s => γ r (E s) with hp
  have hpc : ∀ r, Continuous (p r) := fun r => continuousOn_univ.1 ((c1 r).comp
      continuous_E.continuousOn fun s _ => E_mem s)
  have hpn : ∀ r s, ‖p r s‖ < 1 := fun r s => (c2 r _ (E_mem s)).1
  have hpQ : ∀ r s, Q (p r s) = armPath B nm i (r * ν') s := fun r s => by
    rw [hp, (c2 r _ (E_mem s)).2, armPath, show i + r * ν' * (nm : ℤ) = i + r * (ν' * nm) by ring]
  have hp0 : ∀ r s, p r s ≠ 0 := fun r s h => P.a_ne (r * ν') s (by rw [← hpQ, h, hQ.zero])
  have hpl : ∀ r, Tendsto (p r) atBot (𝓝 0) := fun r => (c3 r).comp E_bot
  have hpt : ∀ r, Tendsto (p r) atTop (𝓝 (η r)) := fun r => (c4 r).comp E_top
  -- the local form of the covering at the base point
  have hQa : AnalyticAt ℂ Q 0 := hQ.diff.analyticAt (ball_mem_nhds _ one_pos)
  obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 (0 : ℂ), InjOn Q V := by
    obtain ⟨V, hV, hVi⟩ := isLocallyInjective_iff_nhds.1 (cov_locInj hQ) ⟨0, by simp⟩
    refine ⟨Subtype.val '' V, (isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨0, by simp⟩
        : ball (0 : ℂ) 1)) ▸ image_mem_map hV, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg _ (hVi hx hy h)
  have hQ' : deriv Q 0 ≠ 0 := by
    obtain ⟨O, hO, hOo, hO0⟩ := _root_.mem_nhds_iff.1 (inter_mem hV (ball_mem_nhds (0 : ℂ) one_pos))
    exact MLC.Koebe.deriv_ne_zero_of_injOn hOo (hQ.diff.mono fun x hx => (hO hx).2)
        (hVi.mono fun x hx => (hO hx).1) hO0
  obtain ⟨ρ, G, hG⟩ := exists_logForm hQa hQ.zero hQa.differentiableAt.hasDerivAt hQ'
  -- the logarithmic lifts of the lifted arms that lie over `U`
  have h1 : ∀ r, ∃ κ, IsLog 0 (p r) κ ∧ ∀ᶠ s in atBot, U r s = G (κ s) := fun r => by
    obtain ⟨κ, hκ⟩ := exists_isLog (hpc r) (hp0 r) (hpl r)
    obtain ⟨n, hn⟩ := hG.adjust hκ.arc (g' := U r) (hUl r).arc.cont fun s => by rw [hκ.eq,
        (hUl r).eq, sub_zero, zero_add, hpQ]
    refine ⟨_, hκ.add (-n), hn.mono fun s hs => ?_⟩
    rw [hG.add, hs]; push_cast; ring
  choose κ hκ hκU using h1
  have hκe : ∀ r s, exp (κ r s) = p r s := fun r s => by rw [(hκ r).eq, sub_zero]
  have hdisj : ∀ r s t, armPath B nm i (r * ν') s ≠ armPath B nm i ((r + 1) * ν') t :=
      fun r s t h => by
    have h1 := B_disj _ _ (hnd r)
    refine Set.disjoint_left.1 h1 ⟨E s, by simpa using norm_E s, rfl⟩ ⟨E t,
        by simpa using norm_E t, ?_⟩
    simp only [armPath] at h
    rw [show i + r * (ν' * (nm : ℤ)) = i + r * ν' * nm by ring, h, show i + (r + 1)
        * (ν' * (nm : ℤ)) = i + (r + 1) * ν' * nm by ring]
  have hκd : ∀ r, Dis (κ r) (κ (r + 1)) := fun r s t h => hdisj r s t (by rw [← hpQ, ← hpQ, ← hκe,
      ← hκe, h])
  have hUd : ∀ r, Dis (U r) (U (r + 1)) := fun r s t h => hdisj r s t (by
    have := congrArg exp h
    rwa [(hUl r).eq, (hUl (r + 1)).eq, sub_left_inj] at this)
  have hUb : ∀ r, Below (U r) (U (r + 1)) := fun r => by
    have h2 := (hUR (r + 1)).1
    rw [← add_assoc] at h2
    exact (hUR r).2.trans (hUl r).arc (P.R_arc _) (hUl _).arc (P.dis_log (hUl r) _).symm
        (P.dis_log (hUl _) _) h2
  have hκb : ∀ r, Below (κ r) (κ (r + 1)) := fun r => by
    rcases below_or (hκ r).arc (hκ (r + 1)).arc (hκd r) with h | h
    · exact h
    · exact absurd (h.map (hκ _).arc (hκ _).arc (hUl _).arc (hUl _).arc (hκd r).symm hG.near (hκU
        _) (hκU _)) ((hUb r).not (hUl _).arc (hUl _).arc (hUd r))
  -- the ends
  have h2 : ∀ r, ∃ t : ℝ, η r = exp (t * I) ∧ Tendsto (κ r) atTop (𝓝 (t * I)) := fun r => by
    have hη0 : η r ≠ 0 := fun h => by
      have := hη r
      rw [h, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨l, hl, h3⟩ := log_tendsto (hκ r).arc.cont hη0 ((hpt r).congr fun s => (hκe r s).symm)
    have h4 : l.re = 0 := by
      have := congrArg norm hl
      rwa [hη, norm_exp, Real.exp_eq_one_iff] at this
    have h5 : l = l.im * I := Complex.ext (by simp [h4]) (by simp)
    exact ⟨l.im, by rw [← h5, hl], by rw [← h5]; exact h3⟩
  choose t ht hκt using h2
  have hneg : ∀ r s, (κ r s).re < 0 := fun r s => by
    have := hpn r s
    rwa [← hκe, norm_exp, Real.exp_lt_one_iff] at this
  have hre : ∀ r s r', ∀ᶠ u in atTop, (κ r s).re < (κ r' u).re := fun r s r' => by
    have h3 := (continuous_re.tendsto _).comp (hκt r')
    exact h3.eventually_const_lt (by simpa using hneg r s)
  have him : ∀ r, Tendsto (fun s => (κ r s).im) atTop (𝓝 (t r)) := fun r => by
    have h3 := (continuous_im.tendsto _).comp (hκt r)
    rwa [show ((t r : ℂ) * I).im = t r by simp] at h3
  refine ⟨t, strictMono_int_of_lt_succ fun r => lt_of_le_of_ne ?_ fun h => ?_, fun r => ?_, ht⟩
  · refine (hκb r).le_end (hκ _).arc (hκ _).arc (hκd r) (fun s => ?_) (him _) (him _)
    filter_upwards [hre r s r, hre (r + 1) s r, hre r s (r + 1), hre (r + 1) s (r + 1)]
        with u a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  · -- the ends are distinct
    set S : Finset ℂ := (Finset.range (k * nm)).image fun j : ℕ => w j with hS
    have hmem : ∀ j, w j ∈ S := fun j => by
      have hj : (((j % (k * nm : ℕ)).toNat : ℕ) : ℤ) = j % (k * nm : ℕ) := Int.toNat_of_nonneg
          (Int.emod_nonneg _ hn'.ne')
      refine Finset.mem_image.2 ⟨(j % (k * nm : ℕ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; have := Int.emod_lt_of_pos j hn'; omega
      · exact (Center.Data.per_congr w_per (by rw [hj]; exact Int.dvd_self_sub_emod)).symm
    have hSw : (S : Set ℂ) = range w := by
      ext z; constructor
      · intro h; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact hmem j
    have hY : ∀ l, ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → B l z ∈ (S : Set ℂ)ᶜ := fun l z hz h0 h => by
      rw [hSw] at h; obtain ⟨j, hj⟩ := h; exact B_ne l j z hz h0 hj.symm
    have hd : ∀ l, deriv (B l) 0 ≠ 0 := fun l => MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball
        (B_diff l) (B_inj l) (mem_ball_self one_pos)
    have hη0 : η r ≠ 0 := fun h => by
      have := hη r
      rw [h, norm_zero] at this
      exact zero_ne_one this
    refine ends_ne hU (S := S) (by rw [hSw]; exact hQ) (hmem _) (hmem _) (w_ne _ _ (hnd r)).symm
        (B_diff _) (hd _) (B_zero _) (hY _) (B_diff _) (hd _) (B_zero _)
      (hY _) hη0 ⟨γ r, c1 r, c2 r, c3 r, c4 r⟩ ⟨γ (r + 1), c1 _, c2 _, c3 _, ?_⟩
    rw [ht r, h, ← ht (r + 1)]; exact c4 _
  · -- the lifts of the arms `r` and `r + k` agree
    have e : armPath B nm i ((r + k) * ν') = armPath B nm i (r * ν') := P.a_per' ⟨ν', by ring⟩
    have hQe : ∀ s, Q (p (r + k) s) = Q (p r s) := fun s => by rw [hpQ, hpQ, e]
    obtain ⟨s₀, a1, a2⟩ := (((hpl (r + k)).eventually hV).and ((hpl r).eventually hV)).exists
    have h3 : p (r + k) = p r := funext fun s => cov_unique hQ isPreconnected_univ (hpc
        _).continuousOn (hpc _).continuousOn (fun s _ => hpn _ s)
      (fun s _ => hpn _ s) (fun s _ => hQe s) (mem_univ s₀) (hVi a1 a2 (hQe s₀)) s (mem_univ s)
    obtain ⟨n, hn⟩ := (hκ r).unique (h3 ▸ hκ (r + k))
    have h4 : n = 1 := by
      obtain ⟨s, b1, b2⟩ := ((hκU r).and (hκU (r + k))).exists
      rw [hn, hG.add, ← b1, hUp] at b2
      have h5 := congrArg Complex.im b2
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
          add_right_inj] at h5
      have h6 : 2 * π * ((n : ℝ) - 1) = 0 := by linarith
      have h7 := (mul_eq_zero.1 h6).resolve_left Real.two_pi_pos.ne'
      have h8 : (n : ℝ) = 1 := by linarith
      exact_mod_cast h8
    refine tendsto_nhds_unique (him (r + k)) (((him r).add_const (2 * π)).congr fun s => ?_)
    rw [hn, h4]; simp

end main

end MLC.ArcOrder
