/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootGood

/-! A common translated tuple gives a pointwise almost period outside
a small exceptional set. These errors add under composition. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral
open scoped Pointwise

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {p q : Perm ι} {v : ι → ℝ}
    {a b d e : ℝ} {S : Finset (Perm ι)} {k y B n : ℕ}

/-- The bound on coordinate displacement away from a set of controlled cardinality. -/
def Almost (v : ι → ℝ) (p : Perm ι) (a b : ℝ) : Prop :=
  ∃ E : Finset ι, (E.card : ℝ) ≤ b ∧ ∀ z ∉ E, |v (p z) - v z| ≤ a

omit [Fintype ι] in
theorem exceptions {E F : Finset ι} (p : Perm ι) (he : (E.card : ℝ) ≤ b) (hf : (F.card : ℝ) ≤ d) :
    (((E.image p.symm ∪ F).card) : ℝ) ≤ b + d := by
  have t := (card_union_le (E.image p.symm) F).trans (Nat.add_le_add_right card_image_le _)
  exact (by exact_mod_cast t : (((E.image p.symm ∪ F).card) : ℝ) ≤ (E.card : ℝ) + F.card).trans
    (add_le_add he hf)

omit [Fintype ι] in
theorem safe {z : ι} {E F : Finset ι} (h : z ∉ E.image p.symm ∪ F) :
    p z ∉ E ∧ z ∉ F := by
  rw [mem_union, not_or] at h
  exact ⟨fun hz => h.1 (mem_image.mpr ⟨_, hz, by simp⟩), h.2⟩

omit [Fintype ι] in
omit [DecidableEq ι] in
theorem Almost.mul (hp : Almost v p a b) (hq : Almost v q d e) :
    Almost v (p * q) (a + d) (b + e) := by
  classical
  obtain ⟨E, he, hp⟩ := hp
  obtain ⟨F, hf, hq⟩ := hq
  refine ⟨_, exceptions q he hf,?_⟩
  intro z hz
  obtain ⟨s, t⟩ := safe hz
  exact (abs_sub_le (v (p (q z))) (v (q z)) (v z)).trans (add_le_add (hp _ s) (hq _ t))

theorem Almost.power (h : ∀ s ∈ S, Almost v s a b) (hp : p ∈ S ^ k) :
    Almost v p (k * a) (k * b) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, mem_one] at hp
    subst p
    exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    rw [pow_succ] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hp
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (ih hx).mul (h _ hy)

omit [Fintype ι] [DecidableEq ι] in
theorem Almost.overlap (h : Almost v p a b) (ha : a < 1) {D : Finset ι}
    (large : b < D.card) (plateau : ∀ z ∈ D, v z = 1) :
    ∃ z ∈ D, 0 < v (p z) := by
  obtain ⟨E, sz, ok⟩ := h
  have less := Nat.cast_lt.mp (sz.trans_lt large)
  obtain ⟨z, hz, nz⟩ := not_subset.mp (fun h => (Nat.not_le_of_lt less) (card_le_card h))
  have d := (abs_le.mp (ok _ nz)).1
  rw [plateau _ hz] at d
  exact ⟨z, hz, by linarith⟩

variable [Fintype J] [Nonempty J] {f : J → ι → ℝ} {label : J → ι}

/-- The coordinate word obtained by applying the labelled permutation to each letter. -/
def encode (label : J → ι) (p : Perm ι) (w : Fin n → J) : Fin n → ι :=
  fun i => p (label (w i))

omit [Fintype J] [Nonempty J] [Fintype ι] [DecidableEq ι] in
theorem encode_inj (inj : Function.Injective label) (p : Perm ι) :
    Function.Injective (encode (n := n) label p) :=
  fun _ _ h => funext (fun i => inj (p.injective (congrFun h i)))

/-- The condition that matching labels yield the same permuted vector. -/
def Aligned (f : J → ι → ℝ) (label : J → ι) (p q : Perm ι) : Prop :=
  ∀ j k, p (label j) = q (label k) → shift p *ᵥ f j = shift q *ᵥ f k

omit [Fintype J] [Nonempty J] in
theorem Aligned.sum {w w' : Fin n → J} (h : Aligned f label p q)
    (eq : encode label p w = encode label q w') (z : ι) :
    ∑ i, f (w i) ((p⁻¹ * q) z) = ∑ i, f (w' i) z := by
  apply sum_congr rfl
  intro i _
  have e := congrFun (h (w i) (w' i) (congrFun eq i)) (q z)
  rw [Local.Paths.shift_apply, Local.Paths.shift_apply, Equiv.symm_apply_apply] at e
  exact e

theorem Aligned.collision (h : Aligned f label p q)
    (bp : 2 ≤ B) (yp : 0 < y)
    {w w' : Fin (samples B y) → J} (hw : w ∈ good f B y) (hw' : w' ∈ good f B y)
    (eq : encode label p w = encode label q w') :
    Almost ((uniform J).meanVec f) (p⁻¹ * q) (2 * ρ y) (2 * ((Fintype.card J : ℝ) * ρ y ^ 2)) := by
  rw [two_mul ((Fintype.card J : ℝ) * _)]
  refine ⟨_, exceptions (p⁻¹ * q) (mem_filter.mp hw).2 (mem_filter.mp hw').2,?_⟩
  intro z hz
  obtain ⟨s, t⟩ := safe hz
  have d := bad_bound s
  rw [h.sum eq] at d
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (samples_pos bp yp) : (0 : ℝ) < samples B y)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), ← abs_mul]
  conv_rhs => rw [abs_of_nonneg (Nat.cast_nonneg _)]
  rw [mul_sub, abs_le]
  constructor <;> linarith only [(abs_le.mp d).1, (abs_le.mp d).2,
    (abs_le.mp (bad_bound t)).1, (abs_le.mp (bad_bound t)).2]

end BGT.Root
