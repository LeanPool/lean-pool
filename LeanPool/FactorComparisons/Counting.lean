/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Minimum

/-!
# From signatures to a count of residuals

Count positive-length and zero-length residuals by their respective signatures.
-/

public section

namespace MarkerExact
open FactorBound

private theorem split_count {ι α β γ : Type*} (f : ι → α) (g : ι → β ⊕ γ)
    (hf : (Set.range f).Finite) (hg : Function.Surjective g)
    (eq : ∀ i j, f i = f j ↔ g i = g j) :
    Nat.card (Set.range f) = Nat.card β + Nat.card γ := by
  let rep (x : Set.range f) := Classical.choose x.property
  have spec (x : Set.range f) : f (rep x) = x.val := Classical.choose_spec x.property
  let h (x : Set.range f) := g (rep x)
  have inj : Function.Injective h := by
    intro x y e
    apply Subtype.ext
    exact (spec x).symm.trans (((eq _ _).mpr e).trans (spec y))
  have surj : Function.Surjective h := by
    intro y
    obtain ⟨i, rfl⟩ := hg y
    exact ⟨Set.rangeFactorization f i, (eq _ _).mp (spec _)⟩
  have := hf.to_subtype
  have := Finite.of_surjective h surj
  have : Finite β := Finite.of_injective (Sum.inl : β → β ⊕ γ) Sum.inl_injective
  have : Finite γ := Finite.of_injective (Sum.inr : γ → β ⊕ γ) Sum.inr_injective
  exact (Nat.card_congr (Equiv.ofBijective h ⟨inj, surj⟩)).trans Nat.card_sum

/-- Separate the two length categories. The two signature maps may take values
in arbitrary types. Only the images of the maps contribute to the count. -/
theorem residual_count {k s : ℕ} {α β : Type*} (hk : 2 ≤ k)
    (signature : Query → α) (z : ℕ × ℕ → β)
    (hsplit : ∀ q r, residual k s q = residual k s r → (q.len = 0 ↔ r.len = 0))
    (hzero : ∀ q r : Query, q.len = 0 → r.len = 0 →
      (residual k s q = residual k s r ↔
        z (q.pos false, q.pos true) = z (r.pos false, r.pos true)))
    (hpos : ∀ q r : Query, 0 < q.len → 0 < r.len →
      (residual k s q = residual k s r ↔ signature q = signature r)) :
    Nat.card (Set.range (residual k s)) =
      Nat.card (Set.range (fun q : {q : Query // 0 < q.len} => signature q.val)) +
      Nat.card (Set.range z) := by
  let pos (q : {q : Query // 0 < q.len}) := signature q.val
  let g (q : Query) : (Set.range pos) ⊕ (Set.range z) :=
    if h : 0 < q.len then Sum.inl (Set.rangeFactorization pos ⟨q, h⟩)
    else Sum.inr (Set.rangeFactorization z (q.pos false, q.pos true))
  apply split_count (residual k s) g (residual_finite hk s)
  · rintro (p|w)
    · obtain ⟨q, rfl⟩ := Set.rangeFactorization_surjective p
      exact ⟨q.val, by simp [g, q.property]⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := Set.rangeFactorization_surjective w
      exact ⟨⟨fun u => if u then b else a, 0⟩, by simp [g]⟩
  intro q r
  by_cases qpos : 0 < q.len
  · by_cases rpos : 0 < r.len
    · simp only [g, qpos, rpos, dite_true, Sum.inl.injEq, Subtype.ext_iff]
      exact hpos q r qpos rpos
    · have ne : residual k s q ≠ residual k s r := by
        intro e
        have := hsplit q r e
        omega
      simp [g, qpos, rpos, ne]
  · by_cases rpos : 0 < r.len
    · have ne : residual k s q ≠ residual k s r := by
        intro e
        have := hsplit q r e
        omega
      simp [g, qpos, rpos, ne]
    · simp only [g, qpos, rpos, dite_false, Sum.inr.injEq, Subtype.ext_iff]
      exact hzero q r (by omega) (by omega)

end MarkerExact
