/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Windows
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith

/-! # Aligned wave costs and lowering across different block sizes

A dilation by p maps a block of length h into at most m+1 blocks of
length H whenever p h ≤ m H. The estimate applies to either band of the
earlier ladder, without any divisibility condition on the two lengths.
-/

@[expose] public section
noncomputable section

/-! ## Costs on the closed convex hull of a family of waves

Operate on functions of a positive integer, extended to the naturals.
A word cut to one block is extended by zero elsewhere. Coordinatewise
convergence on such words is equivalent to convergence on the finite block.
The arguments use no metric or polynomial parameters of the nilmanifolds.
-/

section

namespace Chowla.Levels

/-- Complex sequence on the natural numbers. -/
abbrev Word := ℕ → ℂ

/-- Restrict to the interval (l,u] in the positive integers. -/
def cut (l u : ℕ) (a : Word) : Word :=
  fun n => if l < n ∧ n ≤ u then a n else 0

/-- Multiplicative restriction of a word. -/
def dilate (p : ℕ) (a : Word) : Word := fun n => a (p * n)

/-- Concrete properties required of single waves. The zero word and a
change of sign are allowed. These closure properties are pointwise. -/
structure Waves where
  /-- Admissible individual test words. -/
  atoms : Set Word
  zero : (0 : Word) ∈ atoms
  neg {a : Word} : a ∈ atoms → -a ∈ atoms
  restrict {a : Word} (l u : ℕ) : a ∈ atoms → cut l u a ∈ atoms
  dilate_mem {a : Word} {p : ℕ} : 0 < p → a ∈ atoms → dilate p a ∈ atoms
  bound {a : Word} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

theorem cut_add (l u : ℕ) (a b : Word) :
    cut l u (a + b) = cut l u a + cut l u b := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_neg (l u : ℕ) (a : Word) : cut l u (-a) = -cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_smul (l u : ℕ) (t : ℝ) (a : Word) : cut l u (t • a) = t • cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_split {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) (a : Word) :
    cut l u a = cut l m a + cut m u a := by
  funext n
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp_all

theorem continuous_cut (l u : ℕ) : Continuous (cut l u) := by
  apply continuous_pi
  intro n
  by_cases h : l < n ∧ n ≤ u
  · simpa only [cut, ite_eq_left h] using (continuous_apply n : Continuous fun a : Word => a n)
  · simp only [cut, ite_eq_right h]
    exact continuous_const

namespace Waves

variable {W : Waves} {a b : Word} {k l t : ℝ}

/-- The full closed convex hull for the pointwise topology. -/
def hull (W : Waves) : Set Word := closedConvexHull ℝ W.atoms

theorem mem_hull (ha : a ∈ W.atoms) : a ∈ W.hull := subset_closedConvexHull ha

theorem hull_zero (W : Waves) : (0 : Word) ∈ W.hull := mem_hull W.zero

/-- Continuous maps preserving convex combinations pass from atoms to their hull. -/
theorem hull_map (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hmem : ∀ x ∈ W.atoms, T x ∈ W.atoms) (ha : a ∈ W.hull) :
    T a ∈ W.hull := by
  have hsub : W.atoms ⊆ T ⁻¹' W.hull := fun x hx => mem_hull (hmem x hx)
  have hconv : Convex ℝ (T ⁻¹' W.hull) := by
    intro x hx y hy s t hs ht hst
    change T _ ∈ W.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy hs ht hst
  exact closedConvexHull_min hsub hconv (isClosed_closedConvexHull.preimage hc) ha

theorem hull_neg (ha : a ∈ W.hull) : -a ∈ W.hull :=
  hull_map (fun a => -a) continuous_neg
    (by intros; simp [smul_neg, add_comm]) (fun _ => W.neg) ha

theorem hull_cut (ha : a ∈ W.hull) (l u : ℕ) : cut l u a ∈ W.hull :=
  hull_map (cut l u) (continuous_cut l u)
    (by intros; rw [cut_add, cut_smul, cut_smul]) (fun _ => W.restrict l u) ha

theorem hull_dilate (ha : a ∈ W.hull) {p : ℕ} (hp : 0 < p) : dilate p a ∈ W.hull :=
  hull_map (dilate p) (continuous_pi fun n => continuous_apply (p * n))
    (by intros; rfl) (fun _ => W.dilate_mem hp) ha

theorem hull_bound (ha : a ∈ W.hull) (n : ℕ) : ‖a n‖ ≤ 1 := by
  let C : Set Word := {x | ‖x n‖ ≤ 1}
  have hs : W.atoms ⊆ C := fun _ hw => W.bound hw n
  have hc : IsClosed C := isClosed_le (continuous_apply n).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖x n‖ ≤ 1 at hx
    change ‖y n‖ ≤ 1 at hy
    change ‖u • x n + v • y n‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  exact closedConvexHull_min hs hv hc ha

/-- A scaled hull word, prior to choosing the alignment. -/
def Scaled (W : Waves) (k : ℝ) (a : Word) : Prop := ∃ x ∈ W.hull, a = k • x

namespace Scaled

theorem zero (W : Waves) (k : ℝ) : W.Scaled k 0 := ⟨0, W.hull_zero, (smul_zero k).symm⟩

theorem atom (ha : a ∈ W.atoms) : W.Scaled 1 a := ⟨a, mem_hull ha, (one_smul ℝ _).symm⟩

theorem neg (h : W.Scaled k a) : W.Scaled k (-a) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨-x, hull_neg hx, (smul_neg _ _).symm⟩

theorem restrict (h : W.Scaled k a) (l u : ℕ) : W.Scaled k (cut l u a) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨cut l u x, hull_cut hx _ _, cut_smul ..⟩

theorem dilate_mem (h : W.Scaled k a) {p : ℕ} (hp : 0 < p) : W.Scaled k (dilate p a) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨dilate p x, hull_dilate hx hp, rfl⟩

theorem scale (h : W.Scaled k a) (t : ℝ) : W.Scaled (t * k) (t • a) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, smul_smul ..⟩

theorem add (ha : W.Scaled k a) (hb : W.Scaled l b) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    W.Scaled (k + l) (a + b) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  by_cases hz : k + l = 0
  · have hk₀ : k = 0 := by linarith
    have hl₀ : l = 0 := by linarith
    rw [hk₀, hl₀, zero_smul, zero_smul, add_zero, add_zero]
    exact zero _ _
  have hp : 0 < k + l := lt_of_le_of_ne (add_nonneg hk hl) (Ne.symm hz)
  have hmix : k / (k + l) + l / (k + l) = 1 := by rw [← add_div, div_self hz]
  refine ⟨(k / (k + l)) • x + (l / (k + l)) • y,
    convex_closedConvexHull hx hy (div_nonneg hk hp.le) (div_nonneg hl hp.le) hmix, ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz]

theorem mono (ha : W.Scaled k a) (hk : 0 ≤ k) (hle : k ≤ l) : W.Scaled l a := by
  simpa only [add_zero, add_sub_cancel] using
    ha.add (zero W (l - k)) hk (sub_nonneg.mpr hle)

theorem bound (ha : W.Scaled k a) (hk : 0 ≤ k) (n : ℕ) : ‖a n‖ ≤ k := by
  obtain ⟨x, hx, rfl⟩ := ha
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_of_le_one_right hk (hull_bound hx n)

end Scaled
end Waves
end Chowla.Levels

end

namespace Chowla.Levels

/-- Negative weighted sum of prime restrictions for any collection of weights. -/
def lowerAverage (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) : Word :=
  ∑ p ∈ P, (w p) • (-(dilate p a))

theorem lowerAverage_apply (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) (n : ℕ) :
    lowerAverage P w a n = -(∑ p ∈ P, w p • a (p * n)) := by
  simp [lowerAverage, Finset.sum_apply, dilate, Finset.sum_neg_distrib]

theorem lowerAverage_band (P : Finset ℕ) (a : Word) :
    lowerAverage P (Band.weight P) a = Band.U P a := by
  funext n
  rw [lowerAverage_apply, Band.U_eq]

namespace Waves

/-- A word has cost K on aligned H-blocks when each block, cut out
separately, is a K-scaled convex-hull word. -/
structure Aligned (W : Waves) (H : ℕ) (K : ℝ) (a : Word) : Prop where
  nonneg : 0 ≤ K
  at_zero : a 0 = 0
  read (i : ℕ) : W.Scaled K (cut (i * H) ((i + 1) * H) a)

namespace Aligned

variable {W : Waves} {H h : ℕ} {K L : ℝ} {a b : Word}

theorem zero (W : Waves) (H : ℕ) : W.Aligned H 0 0 where
  nonneg := le_rfl
  at_zero := rfl
  read i := (Scaled.zero W 0).restrict (i * H) ((i + 1) * H)

theorem mono (ha : W.Aligned H K a) (hkl : K ≤ L) : W.Aligned H L a where
  nonneg := ha.nonneg.trans hkl
  at_zero := ha.at_zero
  read i := (ha.read i).mono ha.nonneg hkl

theorem neg (ha : W.Aligned H K a) : W.Aligned H K (-a) where
  nonneg := ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_neg]; exact (ha.read i).neg

theorem scale (ha : W.Aligned H K a) {t : ℝ} (ht : 0 ≤ t) : W.Aligned H (t * K) (t • a) where
  nonneg := mul_nonneg ht ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_smul]; exact (ha.read i).scale t

theorem add (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K + L) (a + b) where
  nonneg := add_nonneg ha.nonneg hb.nonneg
  at_zero := by simp [ha.at_zero, hb.at_zero]
  read i := by
    rw [cut_add]
    exact (ha.read i).add (hb.read i) ha.nonneg hb.nonneg

theorem sub (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K + L) (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → Word}
    (hv : ∀ i ∈ s, W.Aligned H (w i) (v i)) :
    W.Aligned H (∑ i ∈ s, w i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero W H
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- Pointwise control uses the unique aligned block at a positive integer. -/
theorem bound (ha : W.Aligned H K a) (hH : 0 < H) (n : ℕ) : ‖a n‖ ≤ K := by
  cases n with
  | zero => simpa [ha.at_zero] using ha.nonneg
  | succ n =>
    have hl : n / H * H < n + 1 := Nat.lt_succ_of_le (Nat.div_mul_le_self n H)
    have hu : n + 1 ≤ (n / H + 1) * H := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hH
    simpa only [cut, ite_eq_left (And.intro hl hu)] using
      (ha.read (n / H)).bound ha.nonneg (n + 1)

/-- Read several consecutive upper blocks as one word of the summed cost. -/
theorem cover (ha : W.Aligned H K a) (i m : ℕ) :
    W.Scaled ((m : ℝ) * K) (cut (i * H) ((i + m) * H) a) := by
  induction m with
  | zero =>
    have hz : cut (i * H) (i * H) a = 0 := by
      funext n
      simp [cut]
    rw [Nat.add_zero, hz]
    exact Scaled.zero _ _
  | succ m ih =>
    have h₁ := Nat.mul_le_mul_right H (Nat.le_add_right i m)
    have h₂ := Nat.mul_le_mul_right H (Nat.le_succ (i + m))
    rw [← Nat.add_assoc, cut_split h₁ h₂, Nat.cast_succ, add_mul, one_mul]
    exact ih.add (ha.read (i + m)) (mul_nonneg (by positivity) ha.nonneg) ha.nonneg

/-- A single dilation. Neither block length has to divide the other. -/
theorem dilation (ha : W.Aligned H K a) (hH : 0 < H) {p m : ℕ}
    (hp : 0 < p) (hsize : p * h ≤ m * H) :
    W.Aligned h (((m + 1 : ℕ) : ℝ) * K) (dilate p a) := by
  refine ⟨mul_nonneg (by positivity) ha.nonneg, ?_, ?_⟩
  · simp [dilate, ha.at_zero]
  intro i
  let j := p * (i * h) / H
  have hl : j * H ≤ p * (i * h) := Nat.div_mul_le_self _ _
  have hu : p * (i * h) < j * H + H := Nat.lt_div_mul_add hH
  have he : cut (i * h) ((i + 1) * h) (dilate p a) =
      cut (i * h) ((i + 1) * h) (dilate p (cut (j * H) ((j + (m + 1)) * H) a)) := by
    funext n
    by_cases hn : i * h < n ∧ n ≤ (i + 1) * h
    · have hlo : j * H < p * n := lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_left hn.1 hp)
      have hhi : p * n ≤ (j + (m + 1)) * H := by
        have h₁ := Nat.mul_le_mul_left p hn.2
        rw [Nat.add_mul i 1, one_mul, Nat.mul_add] at h₁
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega
      simp only [cut, dilate, ite_eq_left hn, ite_eq_left (And.intro hlo hhi)]
    · simp only [cut, ite_eq_right hn]
  rw [he]
  exact ((ha.cover j (m + 1)).dilate_mem hp).restrict _ _

/-- The bound for all convex averages of dilations in the ladder. -/
theorem lower (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ} {m : ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p * h ≤ m * H) :
    W.Aligned h (((m + 1 : ℕ) : ℝ) * K) (lowerAverage P w a) := by
  have hsum : ∑ p ∈ P, w p * (((m + 1 : ℕ) : ℝ) * K) = (((m + 1 : ℕ) : ℝ) * K) := by
    rw [← Finset.sum_mul, hm, one_mul]
  have hb (p : ℕ) (hmem : p ∈ P) :
      W.Aligned h (w p * (((m + 1 : ℕ) : ℝ) * K)) (w p • (-(dilate p a))) :=
    (ha.dilation hH (hp p hmem).1 (hp p hmem).2).neg.scale (hw p hmem)
  exact hsum ▸ sum P hb

theorem lower_three (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p * h ≤ 2 * H) :
    W.Aligned h (3 * K) (lowerAverage P w a) := by
  simpa using ha.lower hH hw hm hp

theorem lower_two (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p * h ≤ H) :
    W.Aligned h (2 * K) (lowerAverage P w a) := by
  have hp' : ∀ p ∈ P, 0 < p ∧ p * h ≤ 1 * H := by simpa using hp
  simpa using ha.lower hH hw hm hp'

end Aligned

/-- Cost at level zero has no block restriction. Level j+1 uses length H B^j. -/
def levelCost (W : Waves) (H B : ℕ) : Harmonic.Cost
  | 0, k, _ => 0 ≤ k
  | j + 1, k, a => W.Aligned (H * B ^ j) k a

theorem levelCost_rules (W : Waves) {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (hband : ∀ p ∈ P, p ≤ 2 * B) :
    Harmonic.CostRules (W.levelCost H B) P where
  mono := by
    intro j k k' a ha hk
    cases j with
    | zero => exact le_trans ha hk
    | succ j => exact Aligned.mono ha hk
  scale := by
    intro j k t a ha ht
    cases j with
    | zero => exact mul_nonneg ht ha
    | succ j => exact Aligned.scale ha ht
  sub := by
    intro j k l a b ha hb
    cases j with
    | zero => exact add_nonneg ha hb
    | succ j => exact Aligned.sub ha hb
  lower := by
    intro j k a ha
    cases j with
    | zero =>
      have hk : 0 ≤ k := Aligned.nonneg ha
      exact mul_nonneg (by norm_num) hk
    | succ j =>
      rw [← lowerAverage_band]
      have hc (p : ℕ) (hmem : p ∈ P) :
          0 < p ∧ p * (H * B ^ j) ≤ 2 * (H * B ^ (j + 1)) := by
        refine ⟨(hp p hmem).pos, ?_⟩
        apply le_trans (Nat.mul_le_mul_right (H * B ^ j) (hband p hmem))
        rw [pow_succ]
        exact le_of_eq (by ring)
      exact Aligned.lower_three ha (by positivity) (fun p _ => Band.weight_nonneg P p)
        (Band.sum_weight hp hP) hc
  unit := by
    intro a ha
    have hu : W.Aligned H 1 a := by simpa only [levelCost, pow_zero, mul_one] using ha
    exact hu.bound hH

end Waves
end Chowla.Levels
