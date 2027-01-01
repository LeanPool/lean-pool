/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-! # Squares of paths

A square in `X` over `[a, b]` is a homotopy between two paths with prescribed motions of the two
ends. This file has the calculus of squares, the filling of squares in a strip and in a cell, and
the passage from squares to homotopies of proper paths (`AlignM.OHomV`). General plane topology,
no hypotheses. -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (glue_on OHtp OPath OHomV)

/-! ## 23. The calculus of squares -/

/--
There is a homotopy in `X` from `γ` to `δ`, over `[a, b]`, whose ends move along `σ` and `τ`.
-/
def Sqr (X : Set ℂ) (a b : ℝ) (γ δ σ τ : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ,
    ContinuousOn H (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc a b, H (s, y) ∈ X) ∧
        (∀ y ∈ Icc a b, H (0, y) = γ y) ∧
          (∀ y ∈ Icc a b, H (1, y) = δ y) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = σ s) ∧ ∀ s ∈ Icc (0 : ℝ) 1, H (s, b) = τ s

namespace Sqr
variable {X X' : Set ℂ} {a b c d : ℝ} {γ δ σ τ ρ γ' δ' σ' τ' γ₀ δ₀ : ℝ → ℂ}

lemma mono (h : Sqr X a b γ δ σ τ) (hX : X ⊆ X') : Sqr X' a b γ δ σ τ := by
  obtain ⟨H, h1, h2, h3⟩ := h; exact ⟨H, h1, fun s hs y hy => hX (h2 s hs y hy), h3⟩

lemma congr (h : Sqr X a b γ δ σ τ) (e1 : EqOn γ γ' (Icc a b)) (e2 : EqOn δ δ' (Icc a b))
    (e3 : EqOn σ σ' (Icc 0 1)) (e4 : EqOn τ τ' (Icc 0 1)) : Sqr X a b γ' δ' σ' τ' :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := h
  exact
    ⟨H, h1, h2, fun y hy => (h3 y hy).trans (e1 hy), fun y hy => (h4 y hy).trans (e2 hy),
      fun s hs => (h5 s hs).trans (e3 hs), fun s hs => (h6 s hs).trans (e4 hs)⟩

lemma refl (h1 : ContinuousOn γ (Icc a b)) (h2 : ∀ y ∈ Icc a b, γ y ∈ X) :
    Sqr X a b γ γ (fun _ => γ a) fun _ => γ b :=
  ⟨fun q => γ q.2, h1.comp (by fun_prop) fun _ hq => hq.2, fun _ _ y hy => h2 y hy,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma symm (h : Sqr X a b γ δ (fun _ => γ a) fun _ => γ b) (hab : a ≤ b) :
    Sqr X a b δ γ (fun _ => δ a) fun _ => δ b :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := h
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have e1 : δ a = γ a := by rw [← h4 a ⟨le_rfl, hab⟩, h5 1 ⟨zero_le_one, le_rfl⟩]
  have e2 : δ b = γ b := by rw [← h4 b ⟨hab, le_rfl⟩, h6 1 ⟨zero_le_one, le_rfl⟩]
  refine
    ⟨fun q => H (1 - q.1, q.2), h1.comp (by fun_prop) fun q hq => ⟨hm _ hq.1, hq.2⟩,
      fun s hs => h2 _ (hm s hs), fun y hy => ?_, fun y hy => ?_, fun s hs => ?_,
      fun s hs => ?_⟩
  · simpa using h4 y hy
  · simpa using h3 y hy
  · exact (h5 _ (hm s hs)).trans e1.symm
  · exact (h6 _ (hm s hs)).trans e2.symm

/-- side by side -/
lemma hcat (h : Sqr X a b γ δ σ τ) (h' : Sqr X b c γ δ τ ρ) (hab : a ≤ b) (hbc : b ≤ c) :
    Sqr X a c γ δ σ ρ := by
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨H', k1, k2, k3, k4, k5, k6⟩ := h'
  have key :
    ∀ (Q : ℝ → ℝ → ℂ → Prop),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc a b, Q s y (H (s, y))) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc b c, Q s y (H' (s, y))) →
          ∀ s ∈ Icc (0 : ℝ) 1,
            ∀ y ∈ Icc a c, Q s y (if y ≤ b then H (s, y) else H' (s, y)) :=
    fun Q q1 q2 s hs y hy => by
    split_ifs with h
    · exact q1 s hs y ⟨hy.1, h⟩
    · exact q2 s hs y ⟨(not_le.1 h).le, hy.2⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine
    ⟨fun q => if q.2 ≤ b then H q else H' q, ?_, key (fun _ _ z => z ∈ X) h2 k2, fun y hy =>
      key (fun s y z => s = 0 → z = γ y) (fun s _ y hy e => e ▸ h3 y hy)
        (fun s _ y hy e => e ▸ k3 y hy) 0 i0 y hy rfl,
      fun y hy =>
      key (fun s y z => s = 1 → z = δ y) (fun s _ y hy e => e ▸ h4 y hy)
        (fun s _ y hy e => e ▸ k4 y hy) 1 i1 y hy rfl,
      fun s hs => ?_, fun s hs => ?_⟩
  · refine
      glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd
        (h1.mono fun q hq => ⟨hq.1.1, hq.1.2.1, hq.2⟩)
        (k1.mono fun q hq => ⟨hq.1.1, hq.2, hq.1.2.2⟩) ?_
    rintro ⟨s, y⟩ hq (rfl : y = b)
    exact (h6 s hq.1).trans (k5 s hq.1).symm
  · change (if a ≤ b then H (s, a) else _) = _
    rw [ite_eq_left hab]; exact h5 s hs
  · change (if c ≤ b then H (s, c) else H' (s, c)) = _
    split_ifs with h
    · obtain rfl : b = c := le_antisymm hbc h
      rw [h6 s hs, ← k5 s hs, k6 s hs]
    · exact k6 s hs

/-- two paths one after the other -/
def jn (b : ℝ) {Y : Type*} (γ γ' : ℝ → Y) (y : ℝ) : Y := if y ≤ b then γ y else γ' y

lemma jn_left {Y : Type*} {γ γ' : ℝ → Y} : EqOn (jn b γ γ') γ (Icc a b) := fun _ hy =>
  ite_eq_left hy.2

lemma jn_right {Y : Type*} {γ γ' : ℝ → Y} (h : γ b = γ' b) :
    EqOn (jn b γ γ') γ' (Icc b c) := fun y hy =>
  by
  rcases hy.1.eq_or_lt with rfl | h1
  · exact (ite_eq_left le_rfl).trans h
  · exact ite_eq_right (not_le.2 h1)

lemma jn_cont {Y : Type*} [TopologicalSpace Y] {γ γ' : ℝ → Y}
    (h1 : ContinuousOn γ (Icc a b)) (h2 : ContinuousOn γ' (Icc b c)) (h : γ b = γ' b) :
    ContinuousOn (jn b γ γ') (Icc a c) :=
  glue_on (k := fun y : ℝ => y) continuous_id (h1.mono fun _ hy => ⟨hy.1.1, hy.2⟩)
    (h2.mono fun _ hy => ⟨hy.2, hy.1.2⟩) fun _ _ e => e ▸ h

lemma jn_mem {Y : Type*} {γ γ' : ℝ → Y} {B : Set Y} (h1 : ∀ y ∈ Icc a b, γ y ∈ B)
    (h2 : ∀ y ∈ Icc b c, γ' y ∈ B) : ∀ y ∈ Icc a c, jn b γ γ' y ∈ B := fun y hy =>
  by
  unfold jn; split_ifs with h
  · exact h1 y ⟨hy.1, h⟩
  · exact h2 y ⟨(not_le.1 h).le, hy.2⟩

lemma snoc (h : Sqr X a b γ δ σ τ) (h' : Sqr X b c γ' δ' τ ρ) (hab : a ≤ b) (hbc : b ≤ c)
    (e1 : γ b = γ' b) (e2 : δ b = δ' b) : Sqr X a c (jn b γ γ') (jn b δ δ') σ ρ :=
  (h.congr jn_left.symm jn_left.symm (eqOn_refl _ _) (eqOn_refl _ _)).hcat
    (h'.congr (jn_right e1).symm (jn_right e2).symm (eqOn_refl _ _) (eqOn_refl _ _)) hab hbc

/-- change of the parameter -/
lemma pull (h : Sqr X c d γ δ σ τ) {α : ℝ → ℝ} (h1 : ContinuousOn α (Icc a b))
    (h2 : ∀ y ∈ Icc a b, α y ∈ Icc c d) (h3 : α a = c) (h4 : α b = d) :
    Sqr X a b (fun y => γ (α y)) (fun y => δ (α y)) σ τ :=
  by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h
  refine
    ⟨fun q => H (q.1, α q.2),
      k1.comp (continuousOn_fst.prodMk (h1.comp continuousOn_snd fun _ hq => hq.2))
        fun q hq => ⟨hq.1, h2 _ hq.2⟩,
      fun s hs y hy => k2 s hs _ (h2 y hy), fun y hy => k3 _ (h2 y hy), fun y hy =>
      k4 _ (h2 y hy), fun s hs => ?_, fun s hs => ?_⟩
  · change H (s, α a) = _; rw [h3]; exact k5 s hs
  · change H (s, α b) = _; rw [h4]; exact k6 s hs

/-- waits, moves, waits -/
def thr (s : ℝ) : ℝ := max 0 (min 1 (3 * s - 1))

lemma thr_cont : Continuous thr := by unfold thr; fun_prop
lemma thr_mem (s : ℝ) : thr s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma thr_low {s : ℝ} (h : s ≤ 1 / 3) : thr s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
lemma thr_mid {s : ℝ} (h : 1 / 3 ≤ s) (h' : s ≤ 2 / 3) : thr s = 3 * s - 1 := by
  unfold thr; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
lemma thr_high {s : ℝ} (h : 2 / 3 ≤ s) : thr s = 1 := by unfold thr; rw [min_eq_left (by
    linarith), max_eq_right zero_le_one]
@[simp] lemma thr_zero : thr 0 = 0 := thr_low (by norm_num)
@[simp] lemma thr_one : thr 1 = 1 := thr_high (by norm_num)

lemma slow (h : Sqr X a b γ δ σ τ) :
    Sqr X a b γ δ (fun s => σ (thr s)) fun s => τ (thr s) :=
  by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h
  refine
    ⟨fun q => H (thr q.1, q.2),
      k1.comp ((thr_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨thr_mem _, hq.2⟩,
      fun s _ y hy => k2 _ (thr_mem s) y hy, fun y hy => ?_, fun y hy => ?_, fun s _ =>
      k5 _ (thr_mem s), fun s _ => k6 _ (thr_mem s)⟩
  · change H (thr 0, y) = _; rw [thr_zero]; exact k3 y hy
  · change H (thr 1, y) = _; rw [thr_one]; exact k4 y hy

/--
one after the other: a square between paths homotopic to the given ones, relative to the ends
-/
lemma patch (h1 : Sqr X a b γ γ₀ (fun _ => γ a) fun _ => γ b) (h2 : Sqr X a b γ₀ δ₀ σ τ)
    (h3 : Sqr X a b δ₀ δ (fun _ => δ₀ a) fun _ => δ₀ b) (hab : a ≤ b) :
    Sqr X a b γ δ (fun s => σ (thr s)) fun s => τ (thr s) :=
  by
  obtain ⟨H, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨G, b1, b2, b3, b4, b5, b6⟩ := h2
  obtain ⟨M, c1, c2, c3, c4, c5, c6⟩ := h3
  have ia : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have ib : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 3 → 3 * s ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have m2 : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 3 ≤ s → s ≤ 2 / 3 → 3 * s - 1 ∈ Icc (0 : ℝ) 1 :=
    fun s _ h h' => ⟨by linarith, by linarith⟩
  have m3 : ∀ s ∈ Icc (0 : ℝ) 1, 2 / 3 ≤ s → 3 * s - 2 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  have key :
    ∀ (Q : ℝ → ℝ → ℂ → Prop),
      (∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 3 → ∀ y ∈ Icc a b, Q s y (H (3 * s, y))) →
        (∀ s ∈ Icc (0 : ℝ) 1,
            1 / 3 < s → s ≤ 2 / 3 → ∀ y ∈ Icc a b, Q s y (G (3 * s - 1, y))) →
          (∀ s ∈ Icc (0 : ℝ) 1, 2 / 3 < s → ∀ y ∈ Icc a b, Q s y (M (3 * s - 2, y))) →
            ∀ s ∈ Icc (0 : ℝ) 1,
              ∀ y ∈ Icc a b,
                Q s y
                  (if s ≤ 1 / 3 then H (3 * s, y)
                  else if s ≤ 2 / 3 then G (3 * s - 1, y) else M (3 * s - 2, y)) :=
    fun Q q1 q2 q3 s hs y hy => by
    split_ifs with h h'
    · exact q1 s hs h y hy
    · exact q2 s hs (not_le.1 h) h' y hy
    · exact q3 s hs (not_le.1 h') y hy
  have eH : ∀ y ∈ Icc a b, H (1, y) = G (0, y) := fun y hy => (a4 y hy).trans (b3 y hy).symm
  have eG : ∀ y ∈ Icc a b, G (1, y) = M (0, y) := fun y hy => (b4 y hy).trans (c3 y hy).symm
  refine
    ⟨fun q =>
      if q.1 ≤ 1 / 3 then H (3 * q.1, q.2)
      else if q.1 ≤ 2 / 3 then G (3 * q.1 - 1, q.2) else M (3 * q.1 - 2, q.2),
      ?_,
      key (fun _ _ z => z ∈ X) (fun s hs h y hy => a2 _ (m1 s hs h) y hy)
        (fun s hs h h' y hy => b2 _ (m2 s hs h.le h') y hy)
        (fun s hs h y hy => c2 _ (m3 s hs h.le) y hy),
      fun y hy => ?_, fun y hy => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · refine
      glue_on (k := fun q : ℝ × ℝ => q.1) continuous_fst
        (a1.comp (by fun_prop) fun q hq => ⟨m1 _ hq.1.1 hq.2, hq.1.2⟩) ?_ ?_
    · refine
        glue_on (k := fun q : ℝ × ℝ => q.1) (A := (Icc 0 1 ×ˢ Icc a b) ∩ {q | 1 / 3 ≤ q.1})
          continuous_fst
          (b1.comp (by fun_prop) fun q hq => ⟨m2 _ hq.1.1.1 hq.1.2 hq.2, hq.1.1.2⟩)
          (c1.comp (by fun_prop) fun q hq => ⟨m3 _ hq.1.1.1 hq.2, hq.1.1.2⟩) ?_
      rintro ⟨s, y⟩ hq (rfl : s = 2 / 3)
      have := eG y hq.1.2
      norm_num; exact this
    · rintro ⟨s, y⟩ hq (rfl : s = 1 / 3)
      have := eH y hq.2
      norm_num; exact this
  · have := a3 y hy
    simpa using this
  · have := c4 y hy
    norm_num; exact this
  · refine
      key (fun s y z => y = a → z = σ (thr s)) (fun s hs h y hy e => ?_)
        (fun s hs h h' y hy e => ?_) (fun s hs h y hy e => ?_) s hs a ia rfl
    · rw [e, a5 _ (m1 s hs h), thr_low h, ← b5 0 i0, b3 a ia, ← a4 a ia, a5 1 i1]
    · rw [e, b5 _ (m2 s hs h.le h'), thr_mid h.le h']
    · rw [e, c5 _ (m3 s hs h.le), thr_high h.le, ← b5 1 i1, b4 a ia]
  · refine
      key (fun s y z => y = b → z = τ (thr s)) (fun s hs h y hy e => ?_)
        (fun s hs h h' y hy e => ?_) (fun s hs h y hy e => ?_) s hs b ib rfl
    · rw [e, a6 _ (m1 s hs h), thr_low h, ← b6 0 i0, b3 b ib, ← a4 b ib, a6 1 i1]
    · rw [e, b6 _ (m2 s hs h.le h'), thr_mid h.le h']
    · rw [e, c6 _ (m3 s hs h.le), thr_high h.le, ← b6 1 i1, b4 b ib]

/-- two parametrizations of the same path -/
lemma repar {f : ℝ → ℂ} (hf : ContinuousOn f (Icc c d)) (hX : ∀ y ∈ Icc c d, f y ∈ X)
    {α β : ℝ → ℝ} (h1 : ContinuousOn α (Icc a b)) (h2 : ∀ y ∈ Icc a b, α y ∈ Icc c d)
    (h3 : ContinuousOn β (Icc a b)) (h4 : ∀ y ∈ Icc a b, β y ∈ Icc c d) (ea : α a = β a)
    (eb : α b = β b) :
    Sqr X a b (fun y => f (α y)) (fun y => f (β y)) (fun _ => f (α a)) fun _ => f (α b) :=
  by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc a b, (1 - s) * α y + s * β y ∈ Icc c d :=
    fun s hs y hy =>
    by
    have :=
      (convex_Icc c d) (h2 y hy) (h4 y hy) (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1
        (by ring)
    simpa using this
  refine
    ⟨fun q => f ((1 - q.1) * α q.2 + q.1 * β q.2), hf.comp ?_ fun q hq => hm _ hq.1 _ hq.2,
      fun s hs y hy => hX _ (hm s hs y hy), fun y _ => by simp, fun y _ => by simp,
      fun s _ => ?_, fun s _ => ?_⟩
  · exact
      ((continuousOn_const.sub continuousOn_fst).mul
            (h1.comp continuousOn_snd fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) =>
              hq.2)).add
        (continuousOn_fst.mul
          (h3.comp continuousOn_snd fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) =>
            hq.2))
  · change f _ = _; congr 1; rw [ea]; ring
  · change f _ = _; congr 1; rw [eb]; ring

/-- the image of a square -/
lemma map {O : Set ℂ} (h : Sqr O a b γ δ σ τ) {Q : ℂ → ℂ} (hQ : ContinuousOn Q O)
    (hX : ∀ z ∈ O, Q z ∈ X) :
    Sqr X a b (fun y => Q (γ y)) (fun y => Q (δ y)) (fun s => Q (σ s)) fun s => Q (τ s) :=
  by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h
  exact
    ⟨fun q => Q (H q), hQ.comp k1 fun q hq => k2 _ hq.1 _ hq.2, fun s hs y hy =>
      hX _ (k2 s hs y hy), fun y hy => congrArg Q (k3 y hy), fun y hy =>
      congrArg Q (k4 y hy), fun s hs => congrArg Q (k5 s hs), fun s hs =>
      congrArg Q (k6 s hs)⟩

end Sqr

/-! ## 24. Filling squares -/

/-- Every boundary of a square in `O` can be filled: `O` is simply connected. -/
def Fills (O : Set ℂ) : Prop :=
  ∀ (a b : ℝ) (γ δ σ τ : ℝ → ℂ),
    a < b →
      ContinuousOn γ (Icc a b) →
        ContinuousOn δ (Icc a b) →
          ContinuousOn σ (Icc 0 1) →
            ContinuousOn τ (Icc 0 1) →
              (∀ y ∈ Icc a b, γ y ∈ O) →
                (∀ y ∈ Icc a b, δ y ∈ O) →
                  (∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ O) →
                    (∀ s ∈ Icc (0 : ℝ) 1, τ s ∈ O) →
                      σ 0 = γ a → σ 1 = δ a → τ 0 = γ b → τ 1 = δ b → Sqr O a b γ δ σ τ

/-- the Coons patch -/
lemma fills_univ : Fills univ :=
  by
  intro a b γ δ σ τ hab h1 h2 h3 h4 _ _ _ _ e1 e2 e3 e4
  have hne : (b : ℂ) - a ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 (by linarith)
  have c1 : ContinuousOn (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Icc a b) :=
    h1.comp continuousOn_snd fun _ hq => hq.2
  have c2 : ContinuousOn (fun q : ℝ × ℝ => δ q.2) (Icc 0 1 ×ˢ Icc a b) :=
    h2.comp continuousOn_snd fun _ hq => hq.2
  have c3 : ContinuousOn (fun q : ℝ × ℝ => σ q.1) (Icc 0 1 ×ˢ Icc a b) :=
    h3.comp continuousOn_fst fun _ hq => hq.1
  have c4 : ContinuousOn (fun q : ℝ × ℝ => τ q.1) (Icc 0 1 ×ˢ Icc a b) :=
    h4.comp continuousOn_fst fun _ hq => hq.1
  have c5 : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ)) (Icc 0 1 ×ˢ Icc a b) := by fun_prop
  have c6 :
    ContinuousOn (fun q : ℝ × ℝ => ((q.2 : ℂ) - a) / (b - a)) (Icc 0 1 ×ˢ Icc a b) := by
    fun_prop
  refine
    ⟨fun q =>
      (1 - q.1) * γ q.2 + q.1 * δ q.2 +
          (1 - ((q.2 : ℂ) - a) / (b - a)) * (σ q.1 - (1 - q.1) * σ 0 - q.1 * σ 1) +
        ((q.2 : ℂ) - a) / (b - a) * (τ q.1 - (1 - q.1) * τ 0 - q.1 * τ 1),
      ?_, fun _ _ _ _ => mem_univ _, fun y _ => ?_, fun y _ => ?_, fun s _ => ?_, fun s _ =>
      ?_⟩
  · exact
      ((((continuousOn_const.sub c5).mul c1).add (c5.mul c2)).add
            ((continuousOn_const.sub c6).mul
              ((c3.sub ((continuousOn_const.sub c5).mul continuousOn_const)).sub
                (c5.mul continuousOn_const)))).add
        (c6.mul
          ((c4.sub ((continuousOn_const.sub c5).mul continuousOn_const)).sub
            (c5.mul continuousOn_const)))
  · simp
  · simp
  · simp [← e1, ← e2]
  · simp only [div_self hne, ← e3, ← e4]; ring

/-- an open strip -/
lemma fills_S (r : ℝ) : Fills (S r) := by
  intro a b γ δ σ τ hab h1 h2 h3 h4 m1 m2 m3 m4 e1 e2 e3 e4
  -- the heights of the boundary stay in a compact interval
  have key : ∀ (f : ℝ → ℂ) (u v : ℝ), u ≤ v → ContinuousOn f (Icc u v) → (∀ y ∈ Icc u v,
      f y ∈ S r) → ∃ ε > 0, ∀ y ∈ Icc u v, ε ≤ (f y).im ∧ (f y).im ≤ r - ε := by
    intro f u v huv hf hm
    obtain ⟨y₁, hy₁, k1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv)
        (continuous_im.comp_continuousOn hf)
    obtain ⟨y₂, hy₂, k2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv)
        (continuous_im.comp_continuousOn hf)
    have p1 := (hm y₁ hy₁).1
    have p2 := (hm y₂ hy₂).2
    refine ⟨min (f y₁).im (r - (f y₂).im), lt_min p1 (by linarith), fun y hy => ⟨(min_le_left _
        _).trans (k1 hy), ?_⟩⟩
    have : (f y).im ≤ (f y₂).im := k2 hy
    linarith [min_le_right (f y₁).im (r - (f y₂).im)]
  obtain ⟨ε₁, p1, q1⟩ := key γ a b hab.le h1 m1
  obtain ⟨ε₂, p2, q2⟩ := key δ a b hab.le h2 m2
  obtain ⟨ε₃, p3, q3⟩ := key σ 0 1 zero_le_one h3 m3
  obtain ⟨ε₄, p4, q4⟩ := key τ 0 1 zero_le_one h4 m4
  obtain ⟨ε, hε, l1, l2, l3, l4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min p1 p2) (lt_min p3 p4), (min_le_left _ _).trans
        (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans
        (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hεr : ε ≤ r - ε := by have := q1 a ⟨le_rfl, hab.le⟩; linarith [this.1, this.2]
  let κ : ℂ → ℂ := fun z => z.re + (max ε (min (r - ε) z.im) : ℝ) * I
  have hκ : Continuous κ := by unfold κ; fun_prop
  have hκi : ∀ z, (κ z).im = max ε (min (r - ε) z.im) := fun z => by simp [κ]
  have hκS : ∀ z, κ z ∈ S r := fun z => ⟨by rw [hκi]; exact lt_max_of_lt_left hε,
      by rw [hκi]; exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))⟩
  have hκe : ∀ z : ℂ, ε ≤ z.im → z.im ≤ r - ε → κ z = z := fun z i1 i2 => by
    apply Complex.ext
    · simp [κ]
    · rw [hκi, min_eq_right i2, max_eq_right i1]
  refine ((fills_univ a b γ δ σ τ hab h1 h2 h3 h4 (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) e1 e2 e3 e4).map (Q := κ) hκ.continuousOn
      fun z _ => hκS z).congr ?_ ?_ ?_ ?_
  · exact fun y hy => hκe _ (l1.trans (q1 y hy).1) ((q1 y hy).2.trans (by linarith))
  · exact fun y hy => hκe _ (l2.trans (q2 y hy).1) ((q2 y hy).2.trans (by linarith))
  · exact fun y hy => hκe _ (l3.trans (q3 y hy).1) ((q3 y hy).2.trans (by linarith))
  · exact fun y hy => hκe _ (l4.trans (q4 y hy).1) ((q4 y hy).2.trans (by linarith))

/-- a cell -/
lemma Cell.fills {O : Set ℂ} (h : Cell O) : Fills O :=
  by
  obtain ⟨β, h1, rfl⟩ := h
  intro a b γ δ σ τ hab c1 c2 c3 c4 m1 m2 m3 m4 e1 e2 e3 e4
  let e := h1.toOpenPartialHomeomorph β
  have hr : ∀ z ∈ range β, β (e.symm z) = z := fun z hz =>
    e.right_inv (by simpa [e] using hz)
  have hc : ContinuousOn e.symm (range β) := by simpa [e] using e.continuousOn_symm
  refine
    ((fills_univ a b (fun y => e.symm (γ y)) (fun y => e.symm (δ y)) (fun s => e.symm (σ s))
              (fun s => e.symm (τ s)) hab (hc.comp c1 m1) (hc.comp c2 m2) (hc.comp c3 m3)
              (hc.comp c4 m4) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
              (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (congrArg _ e1)
              (congrArg _ e2) (congrArg _ e3) (congrArg _ e4)).map
          (Q := β) h1.continuous.continuousOn fun z _ => mem_range_self z).congr
      (fun y hy => hr _ (m1 y hy)) (fun y hy => hr _ (m2 y hy)) (fun s hs => hr _ (m3 s hs))
      fun s hs => hr _ (m4 s hs)

/-! ## 25. From squares to homotopies of proper paths -/

/-- the vertical path below `z`, at the fraction `r` of its height -/
def vert (z : ℂ) (r : ℝ) : ℂ := z.re + (r * z.im : ℝ) * I

@[simp] lemma vert_im (z : ℂ) (r : ℝ) : (vert z r).im = r * z.im := by simp [vert]
@[simp] lemma vert_one (z : ℂ) : vert z 1 = z := by apply Complex.ext <;> simp [vert]
lemma vert_mem {r₀ r : ℝ} {z : ℂ} (hz : z ∈ S r₀) (h0 : 0 < r) (h1 : r ≤ 1) : vert z r ∈ S r₀ :=
  ⟨by rw [vert_im]; exact mul_pos h0 hz.1, by rw [vert_im]; nlinarith [hz.1, hz.2]⟩
lemma vert_add (z : ℂ) (m : ℤ) (r : ℝ) : vert (z + m) r = vert z r + m := by simp [vert]; ring

/--
The path `γ` over `[1/3, 2/3]`, prolonged to the holes by the images under `Q₁`, `Q₂` of the
vertical paths below `z` and `w`.
-/
def wrap (Q₁ Q₂ : ℂ → ℂ) (z w : ℂ) (γ : ℝ → ℂ) (u : ℝ) : ℂ :=
  if u ≤ 1 / 3 then Q₁ (vert z (3 * u))
  else if u ≤ 2 / 3 then γ u else Q₂ (vert w (3 * (1 - u)))

/-- The strip map `Q` approaches the holes `E` at the lower line. -/
def Low (Q : ℂ → ℂ) (r : ℝ) (E : Set ℂ) : Prop :=
  ∀ O, IsOpen O → E ⊆ O → ∃ ε > 0, ∀ z ∈ S r, z.im < ε → Q z ∈ O

lemma cont_vert {f : ℝ → ℂ} {g : ℝ → ℝ} {A : Set (ℝ × ℝ)} (hf : ContinuousOn f (Icc 0 1))
    (hg : Continuous g) (hA : ∀ q ∈ A, q.1 ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun q : ℝ × ℝ => vert (f q.1) (g q.2)) A :=
  by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => f q.1) A := hf.comp continuousOn_fst hA
  have h3 : ContinuousOn (fun q : ℝ × ℝ => g q.2) A := (hg.comp continuous_snd).continuousOn
  unfold vert
  exact
    (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn h1)).add
      ((continuous_ofReal.comp_continuousOn
            (h3.mul (continuous_im.comp_continuousOn h1))).mul
        continuousOn_const)

/-- the prolonged square -/
def wrapH (Q₁ Q₂ : ℂ → ℂ) (z w : ℝ → ℂ) (H : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  if q.2 ≤ 1 / 3 then Q₁ (vert (z q.1) (3 * q.2))
  else if q.2 ≤ 2 / 3 then H q else Q₂ (vert (w q.1) (3 * (1 - q.2)))

lemma wrapH_eq {Q₁ Q₂ : ℂ → ℂ} {z w : ℝ → ℂ} {H : ℝ × ℝ → ℂ} {γ : ℝ → ℂ} {s u : ℝ}
    (h2 : ∀ y ∈ Icc (1 / 3 : ℝ) (2 / 3), H (s, y) = γ y) :
    wrapH Q₁ Q₂ z w H (s, u) = wrap Q₁ Q₂ (z s) (w s) γ u :=
  by
  unfold wrapH wrap
  dsimp only
  split_ifs with h h'
  · rfl
  · exact h2 u ⟨(not_le.1 h).le, h'⟩
  · rfl

lemma wrapH_cont {Q₁ Q₂ : ℂ → ℂ} {z w : ℝ → ℂ} {H : ℝ × ℝ → ℂ} {r : ℝ}
    (k1 : ContinuousOn H (Icc 0 1 ×ˢ Icc (1 / 3) (2 / 3)))
    (k5 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 / 3) = Q₁ (z s))
    (k6 : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 2 / 3) = Q₂ (w s)) (c1 : ContinuousOn Q₁ (S r))
    (c2 : ContinuousOn Q₂ (S r)) (hz : ContinuousOn z (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1)) (hzS : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ S r)
    (hwS : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ S r) :
    ContinuousOn (wrapH Q₁ Q₂ z w H) (Icc 0 1 ×ˢ Ioo 0 1) :=
  by
  have v1 :
    ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {q | q.2 ≤ 1 / 3},
      vert (z q.1) (3 * q.2) ∈ S r :=
    fun q hq =>
    vert_mem (hzS _ hq.1.1) (by linarith [hq.1.2.1])
      (by linarith [show q.2 ≤ 1 / 3 from hq.2])
  have v2 :
    ∀ q ∈ ((Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {q | 1 / 3 ≤ q.2}) ∩ {q | 2 / 3 ≤ q.2},
      vert (w q.1) (3 * (1 - q.2)) ∈ S r :=
    fun q hq =>
    vert_mem (hwS _ hq.1.1.1) (by linarith [hq.1.1.2.2])
      (by linarith [show 2 / 3 ≤ q.2 from hq.2])
  have p1 :=
    c1.comp
      (cont_vert (A := (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {q | q.2 ≤ 1 / 3}) (g := fun u =>
        3 * u) hz (by fun_prop) fun q hq => hq.1.1)
      v1
  have p2 :=
    c2.comp
      (cont_vert (A :=
        ((Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {q | 1 / 3 ≤ q.2}) ∩ {q | 2 / 3 ≤ q.2}) (g :=
        fun u => 3 * (1 - u)) hw (by fun_prop) fun q hq => hq.1.1.1)
      v2
  have p3 :
    ContinuousOn
      (fun q : ℝ × ℝ => if q.2 ≤ 2 / 3 then H q else Q₂ (vert (w q.1) (3 * (1 - q.2))))
      ((Icc 0 1 ×ˢ Ioo 0 1) ∩ {q | 1 / 3 ≤ q.2}) :=
    by
    refine
      glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd
        (k1.mono fun q hq => ⟨hq.1.1.1, hq.1.2, hq.2⟩) p2 ?_
    rintro ⟨s, u⟩ hq (rfl : u = 2 / 3)
    rw [k6 s hq.1.1]
    change _ = Q₂ (vert (w s) (3 * (1 - 2 / 3)))
    rw [show (3 : ℝ) * (1 - 2 / 3) = 1 by norm_num, vert_one]
  refine glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd p1 p3 ?_
  rintro ⟨s, u⟩ hq (rfl : u = 1 / 3)
  change Q₁ (vert (z s) (3 * (1 / 3))) = if (1 / 3 : ℝ) ≤ 2 / 3 then H (s, 1 / 3) else _
  rw [ite_eq_left (by norm_num), k5 s hq.1, show (3 : ℝ) * (1 / 3) = 1 by norm_num,
    vert_one]

/--
**A square gives a homotopy of proper paths**: if the ends of a square move along `Q₁ ∘ z` and `Q₂
∘ w`, then the prolonged paths are homotopic.
-/
theorem Sqr.wrap {V E : Set ℂ} {Q₁ Q₂ : ℂ → ℂ} {r : ℝ} {γ δ z w : ℝ → ℂ}
    (h : Sqr (V \ E) (1 / 3) (2 / 3) γ δ (fun s => Q₁ (z s)) fun s => Q₂ (w s))
    (c1 : ContinuousOn Q₁ (S r)) (c2 : ContinuousOn Q₂ (S r)) (m1 : ∀ x ∈ S r, Q₁ x ∈ V \ E)
    (m2 : ∀ x ∈ S r, Q₂ x ∈ V \ E) (l1 : Low Q₁ r E) (l2 : Low Q₂ r E)
    (hz : ContinuousOn z (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    (hzS : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ S r) (hwS : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ S r) :
    OHomV V E (Surf.wrap Q₁ Q₂ (z 0) (w 0) γ) (Surf.wrap Q₁ Q₂ (z 1) (w 1) δ) :=
  by
  obtain ⟨H, k1, k2, k3, k4, k5, k6⟩ := h
  have key :
    ∀ (Q : ℝ → ℝ → ℂ → Prop),
      (∀ s ∈ Icc (0 : ℝ) 1,
          ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ 1 / 3 → Q s u (Q₁ (vert (z s) (3 * u)))) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), Q s u (H (s, u))) →
          (∀ s ∈ Icc (0 : ℝ) 1,
              ∀ u ∈ Ioo (0 : ℝ) 1, 2 / 3 < u → Q s u (Q₂ (vert (w s) (3 * (1 - u))))) →
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, Q s u (wrapH Q₁ Q₂ z w H (s, u)) :=
    fun Q q1 q2 q3 s hs u hu =>
    by
    change Q s u (if u ≤ 1 / 3 then _ else if u ≤ 2 / 3 then _ else _)
    split_ifs with h h'
    · exact q1 s hs u hu h
    · exact q2 s hs u ⟨(not_le.1 h).le, h'⟩
    · exact q3 s hs u hu (not_le.1 h')
  have v1 :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, u ≤ 1 / 3 → vert (z s) (3 * u) ∈ S r :=
    fun s hs u hu h => vert_mem (hzS s hs) (by linarith [hu.1]) (by linarith)
  have v2 :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, 2 / 3 ≤ u → vert (w s) (3 * (1 - u)) ∈ S r :=
    fun s hs u hu h => vert_mem (hwS s hs) (by linarith [hu.2]) (by linarith)
  have hX :=
    key (fun _ _ x => x ∈ V \ E) (fun s hs u hu h => m1 _ (v1 s hs u hu h)) k2
      fun s hs u hu h => m2 _ (v2 s hs u hu h.le)
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, (z s).im < r ∧ (w s).im < r := fun s hs =>
    ⟨(hzS s hs).2, (hwS s hs).2⟩
  have hr : 0 < r := (hzS 0 ⟨le_rfl, zero_le_one⟩).1.trans (hzS 0 ⟨le_rfl, zero_le_one⟩).2
  refine
    ⟨wrapH Q₁ Q₂ z w H,
      ⟨wrapH_cont k1 k5 k6 c1 c2 hz hw hzS hwS, fun s hs u hu => (hX s hs u hu).2,
        fun O hO hE => ?_, fun O hO hE => ?_⟩,
      fun s hs u hu => (hX s hs u hu).1, fun u _ => wrapH_eq k3, fun u _ => wrapH_eq k4⟩
  · obtain ⟨ε, h1, h2⟩ := l1 O hO hE
    refine
      ⟨min (1 / 3) (ε / (3 * r)), lt_min (by norm_num) (by positivity), fun s hs u hu hd =>
        ?_⟩
    have h3 : u < 1 / 3 := hd.trans_le (min_le_left _ _)
    have h4 : u < ε / (3 * r) := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    change (if u ≤ 1 / 3 then _ else _) ∈ O
    rw [ite_eq_left h3.le]
    refine h2 _ (v1 s hs u hu h3.le) ?_
    rw [vert_im]; nlinarith [(hS s hs).1, hu.1]
  · obtain ⟨ε, h1, h2⟩ := l2 O hO hE
    refine
      ⟨min (1 / 3) (ε / (3 * r)), lt_min (by norm_num) (by positivity), fun s hs u hu hd =>
        ?_⟩
    have h3 : 1 - u < 1 / 3 := hd.trans_le (min_le_left _ _)
    have h4 : 1 - u < ε / (3 * r) := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4
    change (if u ≤ 1 / 3 then _ else if u ≤ 2 / 3 then _ else _) ∈ O
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    refine h2 _ (v2 s hs u hu (by linarith)) ?_
    rw [vert_im]; nlinarith [(hS s hs).2, hu.2]

end MLC.Surf
