/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLA

/-! # The `β` fixed point does not disconnect the filled Julia set: combinatorics of the dyadic rays

`Cmb K b f x`: the dyadic angles `p`, the landing points `x p` of their rays, and the pieces of `K
\ {b}`.
`Cmb.no_piece`: no nonempty piece misses `-b`. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.McL

/-- the dyadic angles -/
def Dy (p : ℝ) : Prop := ∃ (m : ℕ) (a : ℤ), p = a / 2 ^ m

lemma Dy.half {p : ℝ} (h : Dy p) : Dy (p / 2) := by
  obtain ⟨m, a, rfl⟩ := h; exact ⟨m + 1, a, by rw [pow_succ, div_div]⟩

lemma Dy.add {p q : ℝ} (h : Dy p) (h' : Dy q) : Dy (p + q) := by
  obtain ⟨m, a, rfl⟩ := h; obtain ⟨n, a', rfl⟩ := h'
  exact ⟨m + n, a * 2 ^ n + a' * 2 ^ m, by push_cast; rw [pow_add]; field_simp⟩

lemma Dy.int (a : ℤ) : Dy (a : ℝ) := ⟨0, a, by simp⟩
lemma Dy.neg {p : ℝ} (h : Dy p) : Dy (-p) := by
  obtain ⟨m, a, rfl⟩ := h; exact ⟨m, -a, by push_cast; ring⟩
lemma Dy.dbl {p : ℝ} (h : Dy p) : Dy (2 * p) := by rw [two_mul]; exact h.add h
lemma Dy.hf : Dy (1 / 2 : ℝ) := ⟨1, 1, by norm_num⟩

/-- the pieces of `K \ {b}` and the landing points `x p` of the dyadic rays -/
structure Cmb (K : Set ℂ) (b : ℂ) (f : ℂ → ℂ) (x : ℝ → ℂ) : Prop where
  cpt : IsCompact K
  conn : IsPreconnected K
  bK : b ∈ K
  b0 : b ≠ -b
  fb : f b = b
  cont : Continuous f
  even : ∀ z w, f z = f w ↔ z = w ∨ z = -w
  fK : f '' K = K
  nK : ∀ z ∈ K, -z ∈ K
  mem : ∀ p, Dy p → x p ∈ K
  per : ∀ p, Dy p → x (p + 1) = x p
  opp : ∀ p, Dy p → x (p + 1 / 2) = -x p
  dbl : ∀ p, Dy p → f (x p) = x (2 * p)
  zero : x 0 = b
  splt :
    ∀ D,
      Pc K b D →
        ∀ q,
          Dy q →
            q ∈ Ioo (0 : ℝ) 1 →
              x q ∉ D →
                ∃ D₁,
                  Pc K b D₁ ∧
                    D₁ ⊆ D ∧ ∀ p, Dy p → p ∈ Ioo (0 : ℝ) 1 → x p ∈ D → (x p ∈ D₁ ↔ p < q)
  dens :
    ∀ D,
      Pc K b D →
        D.Nonempty → ∀ ε > 0, ∃ p, Dy p ∧ p ∈ Ioo (0 : ℝ) 1 ∧ x p ∈ D ∧ ‖x p - b‖ < ε

variable {K : Set ℂ} {b : ℂ} {f : ℂ → ℂ} {x : ℝ → ℂ} {D : Set ℂ}

section
variable (X : Cmb K b f x)
include X

lemma Cmb.xh : x (1 / 2) = -b := by have := X.opp 0 (by simpa using Dy.int 0); rwa [zero_add,
    X.zero] at this

lemma Cmb.sub_one {p : ℝ} (h : Dy p) : x (p - 1) = x p := by
  have := X.per (p - 1) (by have := h.add (Dy.int (-1)); push_cast at this; exact this)
  rw [sub_add_cancel] at this; exact this.symm

/-- the mirror image -/
lemma Cmb.mirror : Cmb K b f fun p => x (-p)
    where
  cpt := X.cpt
  conn := X.conn
  bK := X.bK
  b0 := X.b0
  fb := X.fb
  cont := X.cont
  even := X.even
  fK := X.fK
  nK := X.nK
  mem := fun p hp => X.mem _ hp.neg
  per := fun p hp => by
    show x (-(p + 1)) = x (-p)
    rw [neg_add, ← sub_eq_add_neg]; exact X.sub_one hp.neg
  opp := fun p hp => by
    show x (-(p + 1 / 2)) = -x (-p)
    have h1 : Dy (-(p + 1 / 2)) := (hp.add Dy.hf).neg
    have h2 := X.opp _ h1
    rw [show -(p + 1 / 2) + 1 / 2 = -p by ring] at h2
    rw [h2, neg_neg]
  dbl := fun p hp => by
    show f (x (-p)) = x (-(2 * p))
    rw [X.dbl _ hp.neg, mul_neg]
  zero := by show x (-0) = b; rw [neg_zero]; exact X.zero
  splt := fun D hD q hq hq1 hqD =>
    by
    have e : ∀ p, Dy p → x (1 - p) = x (-p) := fun p hp => by
      rw [← X.per _ hp.neg]
      congr 1
      ring
    have hd : ∀ p, Dy p → Dy (1 - p) := fun p hp => by
      have := (Dy.int 1).add hp.neg
      push_cast at this
      rwa [← sub_eq_add_neg] at this
    obtain ⟨D₁, h1, h2, h3⟩ :=
      X.splt D hD (1 - q) (hd q hq) ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
        (by rw [e q hq]; exact hqD)
    refine
      ⟨D ∩ ((K \ D₁) \ { b }), hD.inter (h1.compl X.bK), inter_subset_left,
        fun p hp hp1 hpD => ?_⟩
    have h4 :=
      h3 (1 - p) (hd p hp) ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
        (by rw [e p hp]; exact hpD)
    rw [e p hp] at h4
    have hne : p ≠ q := fun h => hqD (h ▸ hpD)
    constructor
    · rintro ⟨-, h5⟩
      by_contra h6
      exact h5.1.2 (h4.2 (by have := lt_of_le_of_ne (not_lt.1 h6) hne.symm; linarith))
    · intro h5
      exact
        ⟨hpD, ⟨hD.sub hpD, fun h6 => by have := h4.1 h6; linarith⟩, fun h6 =>
          hD.nb (h6 ▸ hpD)⟩
  dens := fun D hD hn ε hε =>
    by
    obtain ⟨p, h1, h2, h3, h4⟩ := X.dens D hD hn ε hε
    have hd : Dy (1 - p) := by
      have := (Dy.int 1).add h1.neg; push_cast at this
      rwa [← sub_eq_add_neg] at this
    have e : x (-(1 - p)) = x p := by rw [neg_sub]; exact X.sub_one h1
    exact
      ⟨1 - p, hd, ⟨by linarith [h2.2], by linarith [h2.1]⟩,
        by rw [e]; exact h3, by rw [e]; exact h4⟩

/-- a piece without `-b` is opposite to a subset of each piece with `-b` -/
lemma Cmb.anti (hD : Pc K b D) (hDb : -b ∉ D) {A : Set ℂ} (hA : Pc K b A) (hAb : -b ∈ A)
    {y : ℂ} (hy : y ∈ D) : -y ∈ A :=
  by
  have h1 : IsPreconnected ((fun z : ℂ => -z) '' (D ∪ { b })) :=
    (hD.conn X.conn X.bK).image _ continuous_neg.continuousOn
  have hb : b ∉ (fun z : ℂ => -z) '' (D ∪ { b }) :=
    by
    rintro ⟨z, hz | hz, h⟩
    · have h' : -z = b := h
      exact hDb (by rw [← h', neg_neg]; exact hz)
    · have h' : -z = b := h
      rw [show z = b from hz] at h'; exact X.b0 h'.symm
  by_contra hcon
  have hyK := X.nK y (hD.sub hy)
  obtain ⟨z, z0, z1, z2⟩ :=
    isPreconnected_closed_iff.1 h1 (A ∪ { b }) (K \ A) hA.cl hA.op
      (by
        rintro _ ⟨z, hz, rfl⟩
        have hzK : -z ∈ K :=
          X.nK z (hz.elim (fun h => hD.sub h) fun h => (show z = b from h) ▸ X.bK)
        by_cases h2 : -z ∈ A
        exacts [Or.inl (Or.inl h2), Or.inr ⟨hzK, h2⟩])
      ⟨-b, ⟨b, Or.inr rfl, rfl⟩, Or.inl hAb⟩ ⟨-y, ⟨y, Or.inl hy, rfl⟩, hyK, hcon⟩
  rcases z1 with h | h
  · exact z2.2 h
  · exact hb ((show z = b from h) ▸ z0)

/-- the image of a piece without `-b` is a piece -/
lemma Cmb.img (hD : Pc K b D) (hDb : -b ∉ D) : Pc K b (f '' D)
    where
  sub := by rw [← X.fK]; exact image_mono hD.sub
  nb := by
    rintro ⟨z, hz, h⟩
    rcases (X.even z b).1 (h.trans X.fb.symm) with rfl | rfl
    exacts [hD.nb hz, hDb hz]
  cl :=
    by
    have h1 : f '' D ∪ { b } = f '' (D ∪ { b }) := by
      rw [image_union, image_singleton, X.fb]
    have h2 : IsCompact (D ∪ { b }) :=
      X.cpt.of_isClosed_subset hD.cl (union_subset hD.sub (singleton_subset_iff.2 X.bK))
    rw [h1]; exact (h2.image X.cont).isClosed
  op :=
    by
    have h1 : K \ f '' D = f '' ((K \ D) ∩ (fun z => -z) ⁻¹' (K \ D)) :=
      by
      ext w; constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨z, hz, rfl⟩ : w ∈ f '' K := by rw [X.fK]; exact h1
        exact
          ⟨z,
            ⟨⟨hz, fun h => h2 ⟨z, h, rfl⟩⟩, X.nK z hz, fun h =>
              h2 ⟨-z, h, (X.even _ _).2 (Or.inr rfl)⟩⟩,
            rfl⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        refine ⟨by rw [← X.fK]; exact ⟨z, h1.1, rfl⟩, ?_⟩
        rintro ⟨y, hy, h⟩
        rcases (X.even y z).1 h with rfl | rfl
        exacts [h1.2 hy, h2.2 hy]
    have h2 : IsCompact (K \ D) := X.cpt.of_isClosed_subset hD.op sdiff_subset
    rw [h1]
    exact ((h2.inter_right (hD.op.preimage continuous_neg)).image X.cont).isClosed

/-- the class of `u` contains the halves of the class of `1/2` -/
lemma Cmb.half {D₀ : Set ℂ} (hD : Pc K b D₀) (hDb : -b ∉ D₀) {u : ℝ} (hu : Dy u)
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (huD : x u ∈ D₀)
    (h2 : ∀ A, Pc K b A → -b ∈ A → x (2 * u) ∈ A) {v : ℝ} (hv : Dy v) (hv0 : 0 < v)
    (hv1 : v < 1) (hvA : ∀ A, Pc K b A → -b ∈ A → x v ∈ A) {E : Set ℂ} (hE : Pc K b E)
    (huE : x u ∈ E) : x (v / 2) ∈ E :=
  by
  obtain ⟨D₁, h3, h4, h5⟩ :=
    X.splt (E ∩ D₀) (hE.inter hD) (1 / 2) Dy.hf ⟨by norm_num, by norm_num⟩
      (by rw [X.xh]; exact fun h => hDb h.2)
  have h6 : x u ∈ D₁ := (h5 u hu ⟨hu0, by linarith⟩ ⟨huE, huD⟩).2 hu1
  have hD₁b : -b ∉ D₁ := fun h => hDb (h4 h).2
  have h7 := X.img h3 hD₁b
  have h8 : x (2 * u) ∈ f '' D₁ := ⟨_, h6, X.dbl u hu⟩
  have h9 : -b ∈ f '' D₁ := by
    by_contra h
    exact (h2 _ (h7.compl X.bK) ⟨⟨X.nK b X.bK, h⟩, X.b0.symm⟩).1.2 h8
  obtain ⟨y, hy, e⟩ := hvA _ h7 h9
  have e2 : f (x (v / 2)) = x v := by rw [X.dbl _ hv.half]; congr 1; ring
  rcases (X.even y (x (v / 2))).1 (e.trans e2.symm) with rfl | rfl
  · exact (h4 hy).1
  · rw [← X.opp _ hv.half] at hy
    have := (h5 (v / 2 + 1 / 2) (hv.half.add Dy.hf) ⟨by linarith, by linarith⟩ (h4 hy)).1 hy
    linarith

/--
the contradiction for a small angle on the left of `1/2` whose double is in the class of `1/2`
-/
theorem Cmb.left {D₀ : Set ℂ} (hD : Pc K b D₀) (hDb : -b ∉ D₀) {u : ℝ} (hu : Dy u)
    (hu0 : 0 < u) (hu1 : u < 1 / 2) (huD : x u ∈ D₀)
    (h2 : ∀ A, Pc K b A → -b ∈ A → x (2 * u) ∈ A) : False := by
  -- the class of `u` accumulates at `1/2`
  have hseq :
    ∀ j : ℕ,
      Dy (1 / 2 - (1 / 2 - u) / 2 ^ j) ∧
        ∀ E, Pc K b E → x u ∈ E → x (1 / 2 - (1 / 2 - u) / 2 ^ j) ∈ E :=
    by
    intro j
    induction j with
    | zero => rw [pow_zero, div_one, sub_sub_cancel]; exact ⟨hu, fun E _ h => h⟩
    | succ j ih =>
      set v := 1 / 2 - (1 / 2 - u) / 2 ^ j with hv
      have e : 1 / 2 - (1 / 2 - u) / 2 ^ (j + 1) = (v + 1 / 2) / 2 := by
        rw [hv, pow_succ]; field_simp; ring
      have h3 : (1 / 2 - u) / 2 ^ j ≤ 1 / 2 - u :=
        div_le_self (by linarith) (one_le_pow₀ one_le_two)
      have h4 : 0 < (1 / 2 - u) / 2 ^ j :=
        by
        have : 0 < 1 / 2 - u := by linarith
        positivity
      have h5 : Dy (v + 1 / 2) := ih.1.add Dy.hf
      rw [e]
      refine
        ⟨h5.half, fun E hE huE =>
          X.half hD hDb hu hu0 hu1 huD h2 h5 (by linarith) (by linarith)
            (fun A hA hAb => ?_) hE huE⟩
      rw [X.opp _ ih.1];
      exact
        X.anti hD hDb hA hAb
          (ih.2 _ hD huD)
            -- the class of `u` contains the dyadic angles in `[u, 1/2)`
  have hint : ∀ p, Dy p → u ≤ p → p < 1 / 2 → ∀ E, Pc K b E → x u ∈ E → x p ∈ E :=
    fun p hp h3 h4 E hE huE =>
    by
    rcases h3.eq_or_lt with rfl | h3
    · exact huE
    by_contra hcon
    obtain ⟨E', h5, h6, h7⟩ := X.splt E hE p hp ⟨by linarith, by linarith⟩ hcon
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt ((1 / 2 - u) / (1 / 2 - p)) (one_lt_two (α := ℝ))
    have h8 := (hseq j).2 E' h5 ((h7 u hu ⟨hu0, by linarith⟩ huE).2 h3)
    have h9 : 0 < (1 / 2 - u) / 2 ^ j :=
      by
      have : 0 < 1 / 2 - u := by linarith
      positivity
    have h10 : (1 / 2 - u) / 2 ^ j < 1 / 2 - p :=
      by
      rw [div_lt_iff₀ (by linarith)] at hj
      rw [div_lt_iff₀ (by positivity)]; linarith
    have := (h7 _ (hseq j).1 ⟨by linarith, by linarith⟩ (h6 h8)).1 h8
    linarith
      -- a piece with angles in `[1/2, 1)`
  obtain ⟨A₁, h3, h4, h5⟩ :=
    X.splt _ (hD.compl X.bK) u hu ⟨hu0, by linarith⟩ fun h => h.1.2 huD
  have hA := (hD.compl X.bK).inter (h3.compl X.bK)
  set A := (K \ D₀) \ { b } ∩ ((K \ A₁) \ { b }) with hAd
  have hang : ∀ p, Dy p → p ∈ Ioo (0 : ℝ) 1 → x p ∈ A → 1 / 2 ≤ p :=
    fun p hp hp1 hpA => by
    by_contra! h6
    rcases lt_or_ge p u with h7 | h7
    · exact hpA.2.1.2 ((h5 p hp hp1 hpA.1).2 h7)
    · exact hpA.1.1.2 (hint p hp h7 h6 _ hD huD)
  have hbc : x (1 / 2) ∈ (K \ D₀) \ { b } := by
    rw [X.xh]
    exact ⟨⟨X.nK b X.bK, hDb⟩, X.b0.symm⟩
  have hbA : -b ∈ A := by
    rw [← X.xh]
    refine ⟨hbc, ⟨X.mem _ Dy.hf, fun h => ?_⟩, hbc.2⟩
    have := (h5 (1 / 2) Dy.hf ⟨by norm_num, by norm_num⟩ hbc).1 h
    linarith
      -- `A` is open in `K`
  obtain ⟨ε, hε, h6⟩ := Metric.isOpen_iff.1 hA.op.isOpen_compl (-b) fun h => h.2 hbA
  have h2b : 0 < ‖-b - b‖ := norm_pos_iff.2 (sub_ne_zero.2 X.b0.symm)
  obtain ⟨p, hp, hp1, hpA, hpb⟩ := X.dens A hA ⟨_, hbA⟩ (min ε ‖-b - b‖) (lt_min hε h2b)
  have h7 := hang p hp hp1 hpA
  have h8 : p ≠ 1 / 2 := by
    rintro rfl
    rw [X.xh] at hpb; exact absurd (hpb.trans_le (min_le_right _ _)) (lt_irrefl _)
  have h9 : -x p ∈ A := by
    by_contra h
    refine h6 (mem_ball_iff_norm.2 ?_) (show -x p ∈ K \ A from ⟨X.nK _ (X.mem p hp), h⟩)
    rw [show -x p - -b = -(x p - b) by ring, norm_neg]; exact hpb.trans_le (min_le_left _ _)
  have hp' : Dy (p - 1 / 2) := by have := hp.add Dy.hf.neg; rwa [← sub_eq_add_neg] at this
  have h10 : x (p - 1 / 2) = -x p := by
    have := X.opp _ hp'
    rw [sub_add_cancel] at this; rw [this, neg_neg]
  have h11 : 1 / 2 < p := lt_of_le_of_ne h7 h8.symm
  have := hang (p - 1 / 2) hp' ⟨by linarith, by linarith [hp1.2]⟩ (by rw [h10]; exact h9)
  linarith [hp1.2]

/-- **No piece misses `-b`.** -/
theorem Cmb.no_piece (hD : Pc K b D) (hDb : -b ∉ D) (hn : D.Nonempty) : False :=
  by
  have key :
    ∀ (m : ℕ) (a : ℤ),
      (a / 2 ^ m : ℝ) ∈ Ioo (0 : ℝ) 1 →
        (∃ D, Pc K b D ∧ -b ∉ D ∧ x (a / 2 ^ m) ∈ D) →
          ∃ u,
            Dy u ∧
              u ∈ Ioo (0 : ℝ) 1 ∧
                (∃ D, Pc K b D ∧ -b ∉ D ∧ x u ∈ D) ∧
                  ∀ A, Pc K b A → -b ∈ A → x (2 * u) ∈ A :=
    by
    intro m
    induction m with
    | zero =>
      rintro a ⟨h1, h2⟩
      rw [pow_zero, div_one] at h1 h2
      have h1 : (0 : ℤ) < a := by exact_mod_cast h1
      have h2 : a < (1 : ℤ) := by exact_mod_cast h2
      omega
    | succ m ih =>
      rintro a ha ⟨D, h1, h2, h3⟩
      set p : ℝ := a / 2 ^ (m + 1) with hp
      have hpD : Dy p := ⟨_, a, rfl⟩
      by_cases h : ∀ A, Pc K b A → -b ∈ A → x (2 * p) ∈ A
      · exact ⟨p, hpD, ha, ⟨D, h1, h2, h3⟩, h⟩
      push Not at h
      obtain ⟨A, hA, hAb, hAp⟩ := h
      have hne : p ≠ 1 / 2 := by rintro h; rw [h, X.xh] at h3; exact h2 h3
      have hb' : x (2 * p) ≠ b := fun h =>
        by
        rw [← X.dbl p hpD] at h
        rcases (X.even _ b).1 (h.trans X.fb.symm) with h | h
        exacts [h1.nb (h ▸ h3), h2 (h ▸ h3)]
      have hc := hA.compl X.bK
      have hcb : -b ∉ (K \ A) \ { b } := fun h => h.1.2 hAb
      have hcp : x (2 * p) ∈ (K \ A) \ { b } := ⟨⟨X.mem _ hpD.dbl, hAp⟩, hb'⟩
      have e : 2 * p = a / 2 ^ m := by rw [hp, pow_succ]; field_simp
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact
          ih a (by rw [← e]; exact ⟨by linarith [ha.1], by linarith⟩)
            ⟨_, hc, hcb, by rw [← e]; exact hcp⟩
      · have e' : 2 * p - 1 = (a - 2 ^ m : ℤ) / 2 ^ m := by rw [e]; push_cast; field_simp
        exact
          ih (a - 2 ^ m) (by rw [← e']; exact ⟨by linarith, by linarith [ha.2]⟩)
            ⟨_, hc, hcb, by rw [← e', X.sub_one hpD.dbl]; exact hcp⟩
  obtain ⟨p, ⟨m, a, rfl⟩, h2, h3, -⟩ := X.dens D hD hn 1 one_pos
  obtain ⟨u, hu, hu1, ⟨D', h4, h5, h6⟩, h7⟩ := key m a h2 ⟨D, hD, hDb, h3⟩
  have hne : u ≠ 1 / 2 := by rintro rfl; rw [X.xh] at h6; exact h5 h6
  rcases lt_or_gt_of_ne hne with h8 | h8
  · exact X.left h4 h5 hu hu1.1 h8 h6 h7
  · have hd : Dy (1 - u) := by
      have := (Dy.int 1).add hu.neg
      push_cast at this
      rwa [← sub_eq_add_neg] at this
    have e1 : x (-(1 - u)) = x u := by rw [neg_sub]; exact X.sub_one hu
    have e2 : x (-(2 * (1 - u))) = x (2 * u) :=
      by
      have h9 : Dy (2 * u - 1) := by
        have := hu.dbl.add (Dy.int (-1)); push_cast at this
        rwa [← sub_eq_add_neg] at this
      rw [← X.sub_one hu.dbl, ← X.sub_one h9]; congr 1; ring
    exact
      X.mirror.left h4 h5 hd (by linarith [hu1.2]) (by linarith) (by rw [e1]; exact h6)
        fun A hA hAb => by rw [e2]; exact h7 A hA hAb

end

end MLC.McL
