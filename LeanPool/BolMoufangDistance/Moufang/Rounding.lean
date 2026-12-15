/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Moufang.Translation

/-!
# Recovering a Moufang isomorphism from close tables
-/

@[expose] public section

namespace MoufangDistance

variable {A : Type} [Fintype A] [DecidableEq A] {f g : A → A → A}

private theorem total_left (f g : A → A → A) :
    (∑ a, errL f g a a) = tableDistance f g := rfl

private theorem total_right (f g : A → A → A) :
    (∑ a, errR f g a a) = tableDistance f g := by
  simp only [errR, hammingDist, tableDistance, Finset.card_filter]
  exact Finset.sum_comm

/-- The two weighted translation estimates, added without discarding their coefficients. -/
private theorem weighted_product (hf : IsMoufang f) (hg : IsMoufang g) (a b a' b' : A) :
    cost f g (f a b) (g a' b') ≤ errL f g a a' + 3 * errR f g a a' +
      3 * errL f g b b' + errR f g b b' := by
  have hl := product_left hf hg a b a' b'
  have hr := product_right hf hg a b a' b'
  unfold cost
  omega

private theorem product_cost (hf : IsMoufang f) (hg : IsMoufang g) (a b a' b' : A) :
    cost f g (f a b) (g a' b') ≤ 3 * (cost f g a a' + cost f g b b') := by
  have hw := weighted_product hf hg a b a' b'
  unfold cost at *
  omega

private theorem minimum_exists (x : A) : ∃ y, ∀ z, cost f g x y ≤ cost f g x z := by
  classical
  have exists_cost : ∃ n : ℕ, ∃ y, cost f g x y = n := ⟨_, x, rfl⟩
  obtain ⟨y, hy⟩ := Nat.find_spec exists_cost
  exact ⟨y, fun z => hy.trans_le (Nat.find_min' exists_cost ⟨z, rfl⟩)⟩

/-- For a fixed product x, the second coordinates of its factorizations range over
the carrier once. Averaging all these factorizations bounds the minimum cost. -/
private theorem minimum_bound (hf : IsMoufang f) (hg : IsMoufang g) (x y : A)
    (min_y : ∀ z, cost f g x y ≤ cost f g x z) :
    Fintype.card A * cost f g x y ≤ 8 * tableDistance f g := by
  classical
  choose B hB using fun a => (hf.left_bij a).2 x
  have inj : Function.Injective B := by
    intro a b eq
    apply (hf.right_bij (B b)).1
    calc f a (B b) = x := eq ▸ hB a
         _ = f b (B b) := (hB b).symm
  let e := Equiv.ofBijective B ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  have hsL : (∑ a, errL f g (B a) (B a)) = ∑ a, errL f g a a :=
    e.sum_comp (fun a => errL f g a a)
  have hsR : (∑ a, errR f g (B a) (B a)) = ∑ a, errR f g a a :=
    e.sum_comp (fun a => errR f g a a)
  calc
    Fintype.card A * cost f g x y = ∑ _ : A, cost f g x y := by simp
    _ ≤ ∑ a, (errL f g a a + 3 * errR f g a a +
            3 * errL f g (B a) (B a) + errR f g (B a) (B a)) := by
      apply Finset.sum_le_sum
      intro a _
      have bound := weighted_product hf hg a (B a) a (B a)
      rw [hB] at bound
      exact (min_y _).trans bound
    _ = 8 * tableDistance f g := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsL, hsR, total_left, total_right]
      omega

private theorem scale_separation {n a b : ℕ} (h : 2 * n ≤ a + b) :
    2 * n ^ 2 ≤ n * a + n * b := by
  calc 2 * n ^ 2 = n * (2 * n) := by rw [pow_two, Nat.mul_left_comm]
       _ ≤ n * (a + b) := Nat.mul_le_mul_left _ h
       _ = _ := Nat.mul_add _ _ _

/-- Table distance below one twenty-eighth of the square of the order forces
an isomorphism between two Moufang loops on the same finite labeled carrier. -/
theorem quadratic_bound (f g : A → A → A) (hf : IsMoufang f) (hg : IsMoufang g)
    (small : 28 * tableDistance f g < Fintype.card A ^ 2) :
    ∃ φ : A ≃ A, ∀ x y, φ (f x y) = g (φ x) (φ y) := by
  classical
  choose φ minimum using fun x => minimum_exists (f := f) (g := g) x
  have bound (x : A) := minimum_bound hf hg x (φ x) (minimum x)
  have inj : Function.Injective φ := by
    intro x y eq
    by_contra ne
    have sep := scale_separation (separate_left (g := g) hf (φ x) ne)
    rw [eq] at sep
    have hx := bound x
    rw [eq] at hx
    have hy := bound y
    omega
  refine ⟨Equiv.ofBijective φ ⟨inj, Finite.injective_iff_surjective.mp inj⟩, ?_⟩
  intro x y
  change φ (f x y) = g (φ x) (φ y)
  by_contra ne
  have sep := scale_separation (separate_right (f := f) hg (f x y) ne)
  have hp := Nat.mul_le_mul_left (Fintype.card A) (product_cost hf hg x y (φ x) (φ y))
  rw [Nat.mul_left_comm (Fintype.card A) 3, Nat.mul_add] at hp
  have hx := bound x
  have hy := bound y
  have hxy := bound (f x y)
  omega

end MoufangDistance
