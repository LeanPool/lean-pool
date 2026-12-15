/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkProjection

/-! Rotations of the projected space. The norm tests use the ambient
isometries on vectors in the range of the projection. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} {D : ℕ} {ε : ℝ}
variable {O : Orbit P ι N A δ}

omit [DecidableEq ι] in
theorem len_chain (u v w : ι → ℝ) : len (u - w) ≤ len (u - v) + len (v - w) := by
  simpa only [sub_add_sub_cancel] using len_add (u - v) (v - w)

namespace Slice
variable (Z : Slice O D ε) {x y z : G} {a b : ℝ}

/-- The vectors in the range of the spectral projection. -/
def Fixed (v : ι → ℝ) : Prop := Z.Q *ᵥ v = v

/-- The uniform movement bound on vectors in the range of the projection. -/
def Near (x : G) (a : ℝ) : Prop :=
  ∀ v, Z.Fixed v → len (O.U x *ᵥ v - v) ≤ a * len v

/-- The projected displacement vector of a group element. -/
def c (x : G) := Z.Q *ᵥ O.b x
/-- The Euclidean length of the projected displacement. -/
def d (x : G) := len (Z.c x)

theorem shrink (v : ι → ℝ) : len (Z.Q *ᵥ v) ≤ len v := len_proj Z.id Z.st _

theorem fixed (v : ι → ℝ) : Z.Fixed (Z.Q *ᵥ v) := by
  rw [Fixed, mulVec_mulVec, Z.id]

theorem fixed_c (x : G) : Z.Fixed (Z.c x) := Z.fixed _

theorem valid_of_fixed {v : ι → ℝ} (fix : Z.Fixed v) : O.Valid v :=
  (show Z.Q *ᵥ v = v from fix) ▸ Z.valid v

theorem near_mono (h : Z.Near x a) (le : a ≤ b) : Z.Near x b :=
  fun v hv => (h v hv).trans (mul_le_mul_of_nonneg_right le (len_nn v))

theorem near_one : Z.Near 1 0 := by
  intro v hv
  rw [(Z.valid_of_fixed hv).1, sub_self, len_zero, zero_mul]

theorem near_pair (hx : x ∈ P.dom ^ N) (hy : y ∈ P.dom ^ N)
    (test : ∀ v, Z.Fixed v → len (O.U x *ᵥ v - O.U y *ᵥ v) ≤ a * len v) :
    Z.Near (x⁻¹ * y) a := by
  intro v hv
  obtain ⟨id, act⟩ := Z.valid_of_fixed hv
  have t := act x⁻¹ (inv_power O.inv hx) x hx
  rw [inv_mul_cancel, id] at t
  rw [act _ (inv_power O.inv hx) y hy]
  calc
    _ = len (O.U x⁻¹ *ᵥ (O.U y *ᵥ v - O.U x *ᵥ v)) := by rw [mulVec_sub, ← t]
    _ ≤ _ := by rw [O.isometry, len_comm]; exact test v hv

theorem near_inv (hx : x ∈ P.dom ^ N) (h : Z.Near x a) : Z.Near x⁻¹ a := by
  rw [← mul_one x⁻¹]
  apply Z.near_pair hx (one_mem_pow O.unit)
  intro v hv
  rw [(Z.valid_of_fixed hv).1]
  exact h v hv

theorem near_mul (hx : x ∈ P.dom ^ N) (hy : y ∈ P.dom ^ N)
    (ax : Z.Near x a) (ay : Z.Near y b) : Z.Near (x * y) (a + b) := by
  intro v hv
  rw [(Z.valid_of_fixed hv).2 _ hx _ hy, add_mul, add_comm (a * len v)]
  apply (len_chain _ (O.U x *ᵥ v) _).trans
  rw [← mulVec_sub, O.isometry]
  exact add_le_add (ay v hv) (ax v hv)

/-- This argument only needs exact composition on v and Qv. -/
theorem word_comm {n : ℕ} (hn : n ≤ N) (hx : x ∈ P.dom ^ n)
    {v : ι → ℝ} (val : O.Valid v) :
    len (O.U x *ᵥ Z.Q *ᵥ v - Z.Q *ᵥ O.U x *ᵥ v) ≤ n * ε * len v := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simp [hx, (Z.valid v).1, val.1]
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨s, hs, y, hy, rfl⟩ := mem_mul.mp hx
    have sN := in_power O.unit hs O.pos
    have yn := O.pad hy (j := N) (by omega)
    rw [val.2 _ sN _ yn, (Z.valid v).2 _ sN _ yn, Nat.cast_succ, add_mul, one_mul, add_mul]
    apply (len_chain _ (O.U s *ᵥ Z.Q *ᵥ O.U y *ᵥ v) _).trans
    rw [← mulVec_sub, O.isometry]
    refine add_le_add (ih (by omega) hy) ?_
    have h := op_len Z.ep (Z.comm s hs) (O.U y *ᵥ v)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, O.isometry] at h

theorem leak {n : ℕ} (hn : n ≤ N) (hx : x ∈ P.dom ^ n) {v : ι → ℝ} (fix : Z.Fixed v) :
    len (O.U x *ᵥ v - Z.Q *ᵥ O.U x *ᵥ v) ≤ n * ε * len v := by
  have t := Z.word_comm hn hx (Z.valid_of_fixed fix)
  rwa [show Z.Q *ᵥ v = v from fix] at t

/-- The extension from projected inputs costs twice the distance to the range. -/
theorem near_off (h : Z.Near x a) (ap : 0 ≤ a) (v : ι → ℝ) :
    len (O.U x *ᵥ v - v) ≤ a * len v + 2 * len (v - Z.Q *ᵥ v) := by
  have m := (h _ (Z.fixed v)).trans (mul_le_mul_of_nonneg_left (Z.shrink v) ap)
  have d := len_chain (O.U x *ᵥ v) (O.U x *ᵥ Z.Q *ᵥ v) v
  have e := len_chain (O.U x *ᵥ Z.Q *ᵥ v) (Z.Q *ᵥ v) v
  rw [← mulVec_sub, O.isometry] at d
  rw [len_comm (Z.Q *ᵥ v)] at e
  linarith only [m, d, e]

theorem near_conj {n : ℕ} (hn : n ≤ N) (hx : x ∈ P.dom ^ N)
    (hy : y ∈ P.dom ^ n) (xy : x * y ∈ P.dom ^ N) (h : Z.Near x a) (ap : 0 ≤ a) :
    Z.Near (y⁻¹ * (x * y)) (a + 2 * n * ε) := by
  have yn := O.pad hy hn
  apply Z.near_pair yn xy
  intro v hv
  rw [(Z.valid_of_fixed hv).2 _ hx _ yn, len_comm]
  have t := Z.near_off h ap (O.U y *ᵥ v)
  rw [O.isometry] at t
  linarith only [t, Z.leak hn hy hv]

theorem second_diff {n : ℕ} (hn : n ≤ N) (hy : y ∈ P.dom ^ n)
    (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) {v : ι → ℝ} (fix : Z.Fixed v) :
    let w := O.U y *ᵥ v - v
    len (O.U x *ᵥ w - w) ≤ (a ^ 2 + 2 * n * ε) * len v := by
  have t := Z.near_off ax ap (O.U y *ᵥ v - v)
  rw [mulVec_sub Z.Q, show Z.Q *ᵥ v = v from fix, sub_sub_sub_cancel_right] at t
  dsimp only
  linarith only [t, mul_le_mul_of_nonneg_left (ay v fix) ap, Z.leak hn hy fix]

theorem near_bracket {n : ℕ} (hn : 2 * n ≤ N) (hx : x ∈ P.dom ^ n)
    (hy : y ∈ P.dom ^ n) (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) :
    Z.Near ((y * x)⁻¹ * (x * y)) (2 * a ^ 2 + 4 * n * ε) := by
  have xn := O.pad hx (j := N) (by omega)
  have yn := O.pad hy (j := N) (by omega)
  apply Z.near_pair (mem_power_le O.unit hy hx (by omega)) (mem_power_le O.unit hx hy (by omega))
  intro v hv
  let e := fun g k => O.U g *ᵥ (O.U k *ᵥ v - v) - (O.U k *ᵥ v - v)
  have eq : O.U (y * x) *ᵥ v - O.U (x * y) *ᵥ v = e y x - e x y := by
    rw [(Z.valid_of_fixed hv).2 _ yn _ xn, (Z.valid_of_fixed hv).2 _ xn _ yn]
    unfold e
    rw [mulVec_sub, mulVec_sub]
    abel
  rw [eq]
  apply (len_sub _ _).trans
  have t : len (e y x) ≤ (a ^ 2 + 2 * n * ε) * len v := Z.second_diff (by omega) hx ay ax ap hv
  have u : len (e x y) ≤ (a ^ 2 + 2 * n * ε) * len v := Z.second_diff (by omega) hy ax ay ap hv
  linarith only [t, u]

end Slice
end BGT.Walks
