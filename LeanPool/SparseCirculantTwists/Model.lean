/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Model -/

@[expose] public section

noncomputable section
namespace Twist

variable {n : ℕ} [NeZero n]

/-- The extra irreflexivity check makes this a simple graph even without a side condition. -/
def circulant (T : Finset (ZMod n)) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel (fun u v => u - v ∈ T)

instance (T : Finset (ZMod n)) : DecidableRel (circulant T).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u - v ∈ T ∨ v - u ∈ T)))

/-- The phase in radians associated with the standard representative of a cyclic residue. -/
def angle (a : ZMod n) : ℝ := 2 * Real.pi * a.val / n

/-- Phase at vertex `u` for the cyclic twist of index `p`. -/
def twist (p u : ZMod n) : ℝ := angle (p * u)

/-- The usual unwrapped formula differs by a whole number of turns. -/
theorem twist_lift (p u : ZMod n) :
    2 * Real.pi * p.val * u.val / (n : ℝ) =
      twist p u + 2 * Real.pi * ((p.val * u.val / n : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : ((p * u).val : ℝ) + n * ((p.val * u.val / n : ℕ) : ℝ) =
      (p.val : ℝ) * u.val := by
    rw [ZMod.val_mul]
    exact_mod_cast Nat.mod_add_div (p.val * u.val) n
  unfold twist angle
  rw [div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn]
  linear_combination - 2 * Real.pi * h

theorem nonzero_twist {p : ZMod n} (h : p ≠ 0) :
    0 < twist p 1 ∧ twist p 1 < 2 * Real.pi ∧ twist p 0 = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp : 0 < p.val :=
    Nat.pos_of_ne_zero fun e => h (ZMod.val_injective n (by rw [e, ZMod.val_zero]))
  unfold twist angle
  rw [mul_one, mul_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div]
  refine ⟨by positivity, (div_lt_iff₀ hn).2 ?_, rfl⟩
  exact mul_lt_mul_of_pos_left (by exact_mod_cast p.val_lt) (by positivity)

/-- Kuramoto vector field with unit coupling on a finite graph. -/
def field {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, Real.sin (θ v - θ u)

lemma periodic_sub (f : ℝ → ℝ) (hf : ∀ t, f (t + 2 * Real.pi) = f t)
    (a b : ZMod n) : f (angle a - angle b) = f (angle (a - b)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rcases lt_or_ge ((a - b).val + b.val) n with h | h
  · have he := ZMod.val_add_of_lt h
    rw [sub_add_cancel] at he
    unfold angle
    rw [he, Nat.cast_add]
    congr 1
    ring
  · have he := ZMod.val_add_val_of_le h
    rw [sub_add_cancel] at he
    have he' : ((a - b).val : ℝ) + b.val = a.val + (n : ℝ) := by exact_mod_cast he
    rw [← hf (angle a - angle b)]
    congr 1
    unfold angle
    have sub_angle (A B C N T : ℝ) (hN : N ≠ 0) (hABC : C + B = A + N) :
        T * A / N - T * B / N + T = T * C / N := by
      field_simp
      linear_combination -T * hABC
    exact sub_angle _ _ _ _ _ hn he'

lemma cos_diff (p u v : ZMod n) :
    Real.cos (twist p u - twist p v) = Real.cos (twist p (u - v)) := by
  unfold twist
  rw [periodic_sub _ Real.cos_add_two_pi, mul_sub]

lemma sin_diff (p u v : ZMod n) :
    Real.sin (twist p u - twist p v) = Real.sin (twist p (u - v)) := by
  unfold twist
  rw [periodic_sub _ Real.sin_add_two_pi, mul_sub]

lemma cos_neg_jump (p a : ZMod n) :
    Real.cos (twist p (-a)) = Real.cos (twist p a) := by
  simpa [twist, angle] using (cos_diff p 0 a).symm

/-- Reflection through u pairs the sine contributions, including fixed points. -/
theorem equilibrium (T : Finset (ZMod n)) (p : ZMod n) :
    field (circulant T) (twist p) = 0 := by
  funext u
  let r := fun v : ZMod n => u + u - v
  have hr (v) : r v - u = u - v := by unfold r; abel
  have hr' (v) : u - r v = v - u := by unfold r; abel
  have hi (v) : r (r v) = v := by unfold r; abel
  have maps : ∀ v ∈ (circulant T).neighborFinset u, r v ∈ (circulant T).neighborFinset u := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    simp only [circulant, SimpleGraph.fromRel_adj] at hv ⊢
    refine ⟨fun e => hv.1 ?_, ?_⟩
    · exact sub_eq_zero.mp (by rw [← hr v, ← e, sub_self])
    · rw [hr, hr']
      exact hv.2.symm
  suffices h : field (circulant T) (twist p) u = -field (circulant T) (twist p) u by
    change _ = (0 : ℝ)
    linarith
  unfold field
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' r r maps maps (fun v _ => hi v) (fun v _ => hi v) ?_
  intro v _
  rw [sin_diff p (r v), hr, ← sin_diff, ← Real.sin_neg, neg_sub]

end Twist
