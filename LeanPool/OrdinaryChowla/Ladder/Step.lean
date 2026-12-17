/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Parameters
public import LeanPool.OrdinaryChowla.Ladder.Norm

/-! # One change of length by descending the harmonic energy -/

@[expose] public section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {a b c f : Word} {P Q : Finset ℕ} {X X' Y ξ δ k s r ε : ℝ}
variable {h h' N : ℕ}

/-- The operator used to lower from an upper block can also be applied
to a lower test, with one more decrease of the center. -/
theorem pre_lower (H : Edge P X Y h N ξ) (ha : InWindow X r a) :
    ∃ y : ℝ, 0 < y ∧ InWindow y (r + ξ) (U P a) := by
  have hx := H.center_pos
  have hy : 0 < Y := by
    obtain ⟨p, hp⟩ := H.nonempty
    have hp' := (H.prime p hp).pos
    have hmul := lt_of_lt_of_le (by positivity : 0 < (p : ℝ) * X) (H.range p hp).2
    exact pos_of_mul_pos_left hmul (by positivity)
  refine ⟨X * (X / Y), by positivity, ha.lower H.prime ?_ (by positivity) H.width⟩
  intro p hp
  obtain ⟨hl, hu⟩ := H.range p hp
  constructor
  · calc
      X = Y * (X / Y) := by field_simp
      _ ≤ (p : ℝ) * X * (X / Y) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · calc
      _ = (p : ℝ) * X * (X / Y) := by ring
      _ ≤ Y * (2 : ℝ) ^ ξ * (X / Y) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp

theorem ip_sub (f : Word) (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) :
    ip f (a - b) = ip f a - ip f b := by
  unfold ip
  rw [← (ip_summable f ha).tsum_sub (ip_summable f hb)]
  refine tsum_congr fun n => ?_
  simp [mul_sub, sub_div]

/-- The analytic assumptions at one pair of lower lengths. The common
upper length N and center Y are explicit. -/
structure Inputs (W : Waves) (f : Word) (P Q : Finset ℕ)
    (X X' Y : ℝ) (h h' N : ℕ) (δ ε : ℝ) : Prop where
  first : Edge P X Y h N (width δ)
  second : Edge Q X' Y h' N (width δ)
  separate : Disjoint P Q
  sign₁ : ∀ p ∈ P, ∀ n, f (p * n) = -f n
  sign₂ : ∀ p ∈ Q, ∀ n, f (p * n) = -f n
  small : Small δ
  h_pos : 0 < h
  h'_pos : 0 < h'
  ε_le : ε ≤ goal δ
  norm : ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ / 24
  remove : Removes W f P X h ε
  cross₁ : Removes W f Q X h ε
  cross₂ : Removes W f P X' h' ε
  raise : Raised W P X Y h N (width δ) (z δ)

/-- The uniform harmonic bound supplies the localized hypothesis
with room for the small additive error. -/
theorem NormBound.local {f : Word} (hf : NormBound f) (hd : 0 < δ)
    (W : Waves) (P : Finset ℕ) (X : ℝ) (h : ℕ) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
    InWindow X 4 a → W.Aligned h k a → Supported (U P a) 256 →
    (ip f (U P a)).re ≤ 10 * size (U P a) + δ / 24 := by
  intro a k _ _ _ _ ha
  exact ((Complex.re_le_norm _).trans (hf.le_ten ha)).trans (le_add_of_nonneg_right (by positivity))

theorem energy_drop (hd : Small δ) (ha : HasFiniteSupport a)
    (hc : HasFiniteSupport (U P c))
    (hv : δ / 30 ≤ size (U P a))
    (he : |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ goal δ) :
    size (a - U P c) ^ 2 ≤ size a ^ 2 - δ ^ 2 / 1000 := by
  have h₁ := (abs_le.mp (cross_diff_le a hc (size (U P a) ^ 2))).1
  have h₂ : 0 ≤ ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ := norm_nonneg _
  have h₃ := le_max_right 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₄ := le_max_left 0 (size (U P c) ^ 2 - size (U P a) ^ 2)
  have h₅ := abs_nonneg (size c ^ 2 - size (U P a) ^ 2)
  have h₆ := pow_le_pow_left₀ (div_nonneg hd.pos.le (by norm_num)) hv 2
  have hsub := size_sub ha hc 1
  rw [one_smul] at hsub
  linarith only [hsub, h₁, h₂, h₃, h₄, h₅, h₆, he, hd.goal_drop]

namespace Inputs

variable (D : Inputs W f P Q X X' Y h h' N δ ε)
include D

theorem lower_norm (hr : r ≤ 5 / 2) (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (ha : InWindow X r a) (hc : W.Aligned h k a) (hg : δ / 2 ≤ (ip f a).re) :
    δ / 30 ≤ size (U P a) := by
  have hx := D.first.center_pos
  have hb := D.remove hk (ha.mono hx (show r ≤ 4 by linarith)) hc
  rw [ip_mark_diff P ha.finite, ip_mark D.first.prime ha.finite D.sign₁] at hb
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1
  rw [Complex.sub_re] at h₁
  have h₂ : k * ε ≤ δ / 12 := by
    calc
      _ ≤ k * goal δ := mul_le_mul_of_nonneg_left D.ε_le (by linarith)
      _ ≤ δ / 12 := by
        linarith only [(D.small.budget_cost hk').trans D.small.loss_small, D.small.pos]
  obtain ⟨y, hy, hy'⟩ := pre_lower D.first ha
  have hr' : r + width δ ≤ 4 := by linarith [D.small.width_one]
  have hs : Supported (U P a) 256 := by
    simpa using (hy'.mono hy hr').supported hy (m := 16) (by norm_num)
  have h₃ := D.norm hk hk' (ha.mono hx (by linarith)) hc hs
  linarith [D.small.pos]

theorem new_pair (hk : 1 ≤ k) (hk' : k ≤ Real.exp (Real.sqrt (z δ)))
    (hr : r + 3 * width δ ≤ target s δ) (hs : s ≤ 2)
    (hc : InWindow Y (r + 2 * width δ) c) (hc' : W.Aligned N (2 * k) c)
    (hfail : best W f X' h' (target s δ) < goal δ) :
    (ip f (U P c)).re ≤ loss δ := by
  obtain ⟨hb, hb'⟩ := D.second.lower hc hc'
  have hle : r + 2 * width δ + width δ ≤ target s δ := by linarith
  have h₁ := matching D.first D.second D.separate D.sign₁ D.sign₂ D.cross₁ D.cross₂
    (hle.trans ((D.small.target_le hs).trans (by norm_num))) (by linarith : 1 ≤ 2 * k) hc hc'
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re] at h₂
  have h₃ := (ip_le_cost_mul_best (f := f) D.h'_pos
    (hb.mono D.second.center_pos hle) hb').trans
    (mul_le_mul_of_nonneg_left hfail.le (by linarith))
  have h₄ := mul_le_mul_of_nonneg_left D.ε_le (by linarith : 0 ≤ 6 * (2 * k))
  linarith only [h₂, h₃, h₄, D.small.budget_cost hk']

/-- Under failure at the next length, every iterate remains an admissible
test at the current length while its squared norm decreases. -/
theorem iterate (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : δ ≤ best W f X h s)
    (hfail : best W f X' h' (target s δ) < goal δ)
    (i : ℕ) (hi : i ≤ steps δ) :
    ∃ a : Word, InWindow X (radius s δ i) a ∧ W.Aligned h (cost i) a ∧
      3 * δ / 4 - i * loss δ ≤ (ip f a).re ∧ size a ^ 2 ≤ 5 - i * (δ ^ 2 / 1000) := by
  induction i with
  | zero =>
    obtain ⟨a, ha, hk, hg⟩ := exists_gt_of_lt_best
      (lt_of_lt_of_le (show 3 * δ / 4 < δ by linarith [D.small.pos]) hstart)
    have hv := size_sq_le_five
      ((ha.mono D.first.center_pos hs').supported16 D.first.center_pos) (hk.bound D.h_pos)
    exact ⟨a, by simpa [radius] using ha, by simpa [cost] using hk,
      by simpa using hg.le, by simpa using hv⟩
  | succ i ih =>
    have hi' : i ≤ steps δ := by omega
    obtain ⟨a, ha, hk, hg, hv⟩ := ih hi'
    have h₀ := cost_one i
    have h₁ := D.small.cost_le hi'
    have h₂ := hs.trans (radius_lower s δ i)
    have h₃ := (D.small.radius_le hi' s).trans (D.small.target_le hs')
    have h₄ := D.lower_norm h₃ h₀ h₁ ha hk (by linarith [D.small.total_loss hi'])
    obtain ⟨c, hc, hkc, he⟩ := D.raise h₂ (h₃.trans (by norm_num)) h₀ h₁ ha hk
    obtain ⟨hb, hkb⟩ := D.first.lower hc hkc
    have hr := D.small.radius_le hi s
    rw [radius_succ] at hr
    have hp := D.new_pair h₀ h₁ hr hs' hc hkc hfail
    have hn := energy_drop D.small ha.finite hb.finite h₄ he
    refine ⟨a - U P c, ?_, ?_, ?_, ?_⟩
    · rw [radius_succ]
      exact (ha.mono D.first.center_pos (by linarith [width_nonneg δ])).sub
        (hb.mono D.first.center_pos (by linarith))
    · rw [cost_succ]
      exact (hk.sub hkb).mono (by linarith)
    · rw [ip_sub f ha.finite hb.finite, Complex.sub_re, Nat.cast_succ]
      linarith
    · rw [Nat.cast_succ]
      linarith

/-- The gain at the new length. This uses only three mark-removal
bounds, one raising estimate, and the sign and norm assumptions. -/
theorem change (hs : 1 ≤ s) (hs' : s ≤ 2) (hstart : δ ≤ best W f X h s) :
    goal δ ≤ best W f X' h' (target s δ) := by
  by_contra! hfail
  obtain ⟨a, _, _, _, hv⟩ := D.iterate hs hs' hstart hfail (steps δ) le_rfl
  linarith [sq_nonneg (size a), D.small.steps_large]

end Inputs
end Chowla.Ladder
