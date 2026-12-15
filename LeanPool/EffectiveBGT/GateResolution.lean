/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateClass

/-! Explicit number of bits for conjugation tests. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Local Local.Paths
open scoped Pointwise

open Classical in
/-- One more than the word-length bound at this stage. -/
def limit (r j : ℕ) := length r j + 1
open Classical in
/-- The precision budget for the layer tests at rank bound `r` and trial index `j`. -/
def precision (r j : ℕ) := 16 * (r + 1) * (r + j + 1)
open Classical in
/-- The number of test stages needed at the given cost and input parameter. -/
def trials (E u : ℕ) := E * (depth (2 * E) + 1) + 3 * u + 1
open Classical in
/-- The precision computed at the full trial count. -/
def bits (E u : ℕ) := precision (2 * E) (trials E u)

open Classical in
theorem limit_le (r j : ℕ) : limit r j ≤ 2 ^ (r + 3 * j + 2) := by
  have a : r + 2 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self
  have h : length r j ≤ 2 ^ (r + 3 * j + 1) := by
    rw [show r + 3 * j + 1=r + 1 + 3 * j by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ a
  rw [limit, pow_succ]
  have := length_min r j
  omega

open Classical in
theorem resolution_cost (r j : ℕ) : 9 * cost (4 ^ r * limit r j) r ≤ 2 ^ (precision r j) := by
  have t : 4 ^ r * limit r j ≤ 2 ^ (3 * r + 3 * j + 2) := by
    rw [show 3 * r + 3 * j + 2=2 * r + (r + 3 * j + 2) by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (limit_le _ _)
  have f : 2 * (4 ^ r * limit r j) + 1 ≤ 2 ^ (3 * r + 3 * j + 4) := by
    rw [show 3 * r + 3 * j + 4=3 * r + 3 * j + 2 + 2 by omega, pow_add]
    have := Nat.one_le_pow (3 * r + 3 * j + 2) 2 (by decide)
    omega
  apply (Nat.mul_le_mul (by decide : 9 ≤ 2 ^ 4) (Nat.pow_le_pow_left f r)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold precision; nlinarith)

open Classical in
theorem digit_cost (r j : ℕ) : 1 + 2 * r ≤ 2 ^ (precision r j) := by
  have a : 2 * r ≤ precision r j := by unfold precision; nlinarith
  exact (by omega : 1 + 2 * r ≤ precision r j + 1).trans Nat.lt_two_pow_self

variable {G H : Type} [Group H] {L : Local G} {K K' : Local.Budget} {D A X : Finset G}
  {R : Regular L D K} {ρ : ℝ} {P : Patch R ρ H}
  {r E j u k : ℕ} {h : L.Covered K' A}

open Classical in
theorem Patch.ready (P : Patch R ρ H) (top : Subgroup.upperCentralSeries P.W r = ⊤) (j : ℕ) :
    P.Ready r (limit r j) (2 ^ precision r j) :=
  ⟨top, resolution_cost _ _, digit_cost _ _⟩

open Classical in
theorem trial_cost {w d : ℕ} (a : w ≤ 2 ^ (E * (depth (2 * E) + 1)) * d)
    (b : k ≤ 2 ^ u) : w * k ^ 3 ≤ 2 ^ trials E u * d := by
  apply (Nat.mul_le_mul a (Nat.pow_le_pow_left b 3)).trans
  rw [← pow_mul, mul_right_comm, ← pow_add]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) (by unfold trials; omega)

end BGT.Layers

namespace BGT.Root.Rich
open Layers Finset Local Local.Paths
open scoped Pointwise
variable {G : Type} {L : Local G} {K : Local.Budget} {A X : Finset G}
  [Fintype (Window L A)] {E u k : ℕ} {h : L.Covered K A}

open Classical in
theorem logarithmic (Z : Rich h E) (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k) (lim : k ≤ 2 ^ u) :
    ∃ (H : Type) (_ : Group H) (P : Patch Z.reg (Layers.radius (2 * E)) H) (s : ℕ),
      2 ^ s ≤ 4 * k ^ 7 ∧ Subgroup.upperCentralSeries (Layers.span (P.T (2 ^ Layers.bits E u))) s
          = ⊤ := by
  let R := Z.reg
  let d := Layers.depth (2 * E)
  let a := Layers.radius (2 * E)
  obtain ⟨H, gr, P, top⟩ := Layers.build Z.profile R Z.pack
  let U := (R.inner_finite Z.profile (1 * a)).toFinset
  have un : U.Nonempty := ⟨L.e, (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mpr
    (R.unit Z.profile (by have := Layers.radius_pos (2 * E); unfold a; positivity))⟩
  have s : (U : Set G) ⊆ R.inner (1 * a) :=
    fun _ hx => (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mp hx
  have v := Z.volume (a := a) (j := d) (P := U) le_rfl
    (fun _ hx => (Set.Finite.mem_toFinset (R.inner_finite Z.profile (1 * a))).mpr
      (R.mono (by linarith [show 0 < a from Layers.radius_pos _]) hx))
  have setup := P.ready top (Layers.trials E u)
  have w : P.Within h := ⟨Z.inside⟩
  exact ⟨H, gr, P, _, w.class_bound setup cube cov card (Nat.succ_pos _) le_rfl s un
    (Layers.trial_cost v lim), setup.upper⟩

end BGT.Root.Rich
