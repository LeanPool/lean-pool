/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Exceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From simultaneous local lift comparisons to a global word

The witness input concerns one arbitrary bounded word. The lift input
concerns a single uniform mixture of a specified number of rotated
witnesses, tested against the original atomic family. In particular, the
exceptional sets may depend on the mixture, but not on the local waves.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N m : ℕ} {P Q : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ ε δ D : ℝ}

/-- Only the pairing inequality is needed for each original manifold. -/
def AtomicLift (W : Waves) (atoms : Set Word) (Q : Finset ℕ) (N : ℕ)
    (T : Set (Block N)) (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → ∀ A : ℝ,
      (∀ x ∈ W.atoms, (pair (front N x) (blend f)).re ≤ A) →
        ∀ x ∈ atoms, line b x (blend f) ≤ A + ε

/-- The joint pairing hypothesis on all the original manifolds. -/
def LiftPairing (W : Waves) (Q : Finset ℕ) (N : ℕ) (T : Set (Block N))
    (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ f : Fin m → Block N, (∀ i, f i ∈ rotations T) →
    ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
      ∀ p : Q, ∀ b, b ∉ E p → Compare W b (blend f) ε

theorem lift_union {ι : Type*} [Fintype ι] (atoms : ι → Set Word)
    (hcover : ∀ x ∈ W.atoms, ∃ i, x ∈ atoms i) {δ : ι → ℝ}
    (h : ∀ i, AtomicLift W (atoms i) Q N T m ε (δ i)) :
    LiftPairing W Q N T m ε (∑ i, δ i) := by
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, (fraction_union _ E).trans (sum_le_sum fun i _ => hE i), ?_⟩
  intro p b hb A hA x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i, mem_univ i, hh⟩)) A hA x hi

/-- Explicit support size for the geometric lift. -/
def sparseSize (τ : ℝ) : ℕ := ⌈4 / τ ^ 2⌉₊

theorem sparseSize_lower (hτ : 0 < τ) : 4 ≤ (sparseSize τ : ℝ) * τ ^ 2 :=
  (div_le_iff₀ (by positivity : 0 < τ ^ 2)).mp (Nat.le_ceil _)

theorem sparseSize_upper (hτ : 0 < τ) (hτ' : τ ≤ 1) : (sparseSize τ : ℝ) ≤ 5 / τ ^ 2 := by
  have h : τ ^ 2 ≤ 1 := (pow_le_pow_left₀ hτ.le hτ' 2).trans_eq (one_pow _)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 / τ ^ 2)).le.trans ?_
  rw [le_div_iff₀ (by positivity : 0 < τ ^ 2), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h]

/-- Unit-cost conclusion for arbitrary prime weights dominated by D times
the uniform weight on Q. The support P can be strictly smaller than Q. -/
theorem weighted (hN : 0 < N) (hQ : Q.Nonempty) (hsub : P ⊆ Q)
    (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hr : Relative W) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hcap : ∀ p, (Q.card : ℝ) * w p ≤ D) (hD : 0 ≤ D)
    (hτ : 0 < τ) (hm : 4 ≤ (m : ℝ) * τ ^ 2) (hε : 0 ≤ ε)
    (hsmall : ε + 2 * D * δ < τ / 2) (hT : ∀ x ∈ T, ∀ i, ‖x i‖ ≤ 1)
    (hwit : Witness W P N w T η τ) (hlift : LiftPairing W Q N T m ε δ)
    (hv : LocalRows W P N 1 v) :
    ∃ a ∈ W.hull, energy (front N a - mixture w v) ≤ η ^ 2 := by
  by_contra! h
  obtain ⟨f, hf, hsep⟩ := separate (C := mixture w v) (W := W)
    hN hτ hm (rotations_bound hT) (fun a ha =>
      hwit.residual hr hp hw hw1 hτ hv ha (h a ha))
  have hm' : (0 : ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  have hg := blend_bound (Nat.cast_pos.mp hm') (f := f)
    (fun i => rotations_bound hT _ (hf i))
  obtain ⟨E, hE, he⟩ := hlift f hf
  obtain ⟨a, ha, hpair⟩ := comparison hp hpN hw hw1 hv hg hε (trim hsub E)
    (fun p => he ⟨p.val, hsub p.property⟩)
  have hcharge := (charge_le (card_pos.mpr hQ) hpN hw hcap (trim hsub E)).trans
    (mul_le_mul_of_nonneg_left ((fraction_trim Q.card hsub E).trans hE) (by positivity))
  exact (not_lt_of_ge ((hsep a ha).trans (hpair.trans (add_le_add_right hcharge ε)))) hsmall

end Chowla.Minimax
