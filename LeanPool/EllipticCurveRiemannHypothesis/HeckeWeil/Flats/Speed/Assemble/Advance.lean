/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble.Representation

/-!
# Waste contributions and interface of one advance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {c : Scale} {π : c.Partition} {a b save reserve : ℕ}

open scoped Classical in
/-- The tape pairing the setting and the socket at each tick. -/
def populate (z : c.Tick → c.Setting) (x : c.Tick → c.Socket) : Tape c :=
  fun t => (z t, x t)

open scoped Classical in
/-- A bounded cheap contribution, at the fixed socket partition; the price
bound is needed for each fixing of input settings. -/
structure Saving (π : c.Partition) (a save : ℕ) (d : Tape c → ℚ) : Prop where
  bound (x : Tape c) : |d x| ≤ 2 ^ a
  price (z : c.Tick → c.Setting) :
    Paid (c.socketView π) (fun x => d (populate z x))
      ((c.fullPrice : ℝ) - save)

open scoped Classical in
lemma Saving.zero : Saving π a save (fun _ => 0) :=
  ⟨by intro; simpa only [abs_zero] using pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) a,
    fun _ => Paid.zero⟩

open scoped Classical in
lemma socket_radius (π : c.Partition) (y : Point c.k) (hy : y ∈ (c.socketView π).supp) :
    dist y 0 ≤ 1 := by
  rcases hy with ⟨_, _, h⟩
  by_contra out
  apply h
  intro _ i e
  subst y
  exfalso; apply out
  simp [Scale.slotPole, pole]
  split <;> norm_num

open scoped Classical in
lemma Saving.sum {I : Type} [Fintype I] {d : I → Tape c → ℚ}
    (h : ∀ i, Saving π a save (d i))
    (norm : Nat.clog 2 (Nat.card I) + a ≤ b)
    (gap : reserve + 8 * c.k * Nat.clog 2 (Nat.card I) ≤ save) :
    Saving π b reserve (fun x => ∑ i, d i x) := by
  refine ⟨fun x => abs_sum_bits (fun i => (h i).bound x) norm, fun z => ?_⟩
  refine (Paid.mix (fun i x => d i (populate z x)) (fun i => (h i).price z)
    0 1 zero_le_one (socket_radius π)).mono ?_
  rw [mul_one, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_le_sub_iff_left, le_sub_iff_add_le]
  exact_mod_cast gap

open scoped Classical in
/-- The number of saved bits, `E * s ^ 320`. -/
@[oom_hint] def savingBits (c : Scale) := c.E * c.s ^ ⌜320⌝
open scoped Classical in
/-- The saving gap, `E / r ^ 80`. -/
@[oom_hint] def savingGap (c : Scale) := c.E / c.r ^ ⌜80⌝

open scoped Classical in
/-- Advancing a representation. Preserves evaluation up to an additive
cheap contribution (and `Near` error). -/
def Advance (π : c.Partition) (s : Stage c) : Prop :=
  ∀ r : Rep s.src, ∃ (r' : Rep s.dst) (d : Tape c → ℚ),
    Saving π (savingBits c) (savingGap c) d ∧
    ∀ x, Near s.src.U (r.eval x) (r'.eval x + d x)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
