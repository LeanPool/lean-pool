/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.SecondRoot

/-! Selection of a small increment after padding on the right. All
volume comparisons take place in the orbit of the identity. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise


variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  {h : L.Covered K A} {S T : Finset (Perm (Window L A))} {u U B J k i n : ℕ}

theorem less_than_twice (f : ℕ → ℕ) (fp : 0 < f 0) (vol : f (B + 1) ≤ 2 ^ B * f 0) :
    ∃ i < B + 1, f (i + 1) < 2 * f i := by
  by_contra! h
  have aux (i : ℕ) (hi : i ≤ B + 1) : 2 ^ i * f 0 ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (h i hi)
  have w := (aux _ le_rfl).trans vol
  rw [pow_succ', mul_assoc] at w
  have p : 0 < 2 ^ B * f 0 := by positivity
  omega

variable [Fintype (Window L A)]

theorem pool_contains (s : Alphabet S) (t : Alphabet T) (i n : ℕ) {r : ℕ} (rp : 1 ≤ r) :
    S ⊆ Pool S T i n r := by
  intro x hx
  exact mem_mul.mpr ⟨1, one_mem_pow (spin_alpha s t i).unit, x, in_power s.unit hx rp,
    one_mul x⟩

theorem points_le (h : L.Covered K A) (S : Finset (Perm (Window L A))) :
    (points h S).card ≤ Fintype.card (Window L A) := by
  rw [card_points]
  exact card_le_univ _

/-- The pair of alphabets and projection data used at an intermediate scale. -/
structure Band (h : L.Covered K A) (S T : Finset (Perm (Window L A))) (k i n : ℕ) : Prop where
  s : Alphabet S
  t : Alphabet T
  k2 : 2 ≤ k
  np : 0 < n
  grow : (sites h (Pool S T (i + 4 * 200) (n * k ^ slabExponent + n) 200)).card <
    2 * (sites h (Pool S T i n 200)).card
  act : ∀ p ∈ Pool S T (i + 4 * 200) (n * k ^ slabExponent + n) 200, Acts h p 4 38

theorem Control.band (C : Scales u B J U) (P : Control h S T B J U) :
    ∃ i n, Band h S T (2 ^ B) i n := by
  let k := 2 ^ B
  let D := k ^ slabExponent + 1
  let f (d : ℕ) := (points h (Pool S T (800 * d) (D ^ d) 200)).card
  have init : (points h S).card ≤ f 0 :=
    card_le_card (points_mono h (pool_contains P.outer P.inner _ _ (by decide : 1 ≤ 200)))
  have pos := (card_pos.mpr ⟨_, points_one h P.outer.unit⟩).trans_le init
  have vol := (points_le h (Pool S T (800 * (B + 1)) (D ^ (B + 1)) 200)).trans
    (P.volume.trans (Nat.mul_le_mul_left _ init))
  obtain ⟨d, hd, b⟩ := less_than_twice f pos vol
  have p : 0 < D := Nat.succ_pos _
  have kp : 2 ≤ k := by simpa [k] using
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ B from C.pos)
  have eq : D ^ (d + 1) = D ^ d * k ^ slabExponent + D ^ d := by rw [pow_succ]; unfold D; ring
  refine ⟨800 * d, D ^ d, P.outer, P.inner, kp, pow_pos p _,?_,?_⟩
  · unfold f at b
    rw [eq, Nat.mul_succ, card_points, card_points] at b
    exact b
  intro x hx
  have l := (Nat.mul_le_mul_left 800 (show d + 1 ≤ B + 1 from hd)).trans C.outer
  rw [Nat.mul_succ] at l
  have r := (Nat.pow_le_pow_right p (show d + 1 ≤ B + 1 from hd)).trans C.inner
  rw [eq] at r
  exact P.act x (pool_mono P.outer P.inner l r (by omega) hx)

end BGT.Root
