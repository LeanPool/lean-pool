/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkMetric
public import LeanPool.EffectiveBGT.WalkMoments

/-! Almost harmonic displacements in a finite permutation window. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} {S : Finset G}

theorem mem_power {i j : ℕ} {x y : G} (hx : x ∈ S ^ i) (hy : y ∈ S ^ j) :
    x * y ∈ S ^ (i + j) := by rw [pow_add]; exact mul_mem_mul hx hy

theorem mem_power_le (unit : 1 ∈ S) {i j n : ℕ} {x y : G}
    (hx : x ∈ S ^ i) (hy : y ∈ S ^ j) (le : i + j ≤ n) : x * y ∈ S ^ n :=
  pow_subset_pow_right unit le (mem_power hx hy)

theorem inv_power (sym : ∀ s ∈ S, s⁻¹ ∈ S) {n : ℕ} {x : G} (h : x ∈ S ^ n) :
    x⁻¹ ∈ S ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at h
    simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    rw [pow_succ']
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp h
    rw [_root_.mul_inv_rev]
    exact mul_mem_mul (sym _ hz) (ih hy)

theorem in_power (unit : 1 ∈ S) {n : ℕ} {x : G} (h : x ∈ S) (pos : 1 ≤ n) :
    x ∈ S ^ n := pow_subset_pow_right unit pos (by rwa [pow_one])

/-- Only the displacement identity on a finite window is assumed.
The extensions of the translations need not form a representation. -/
structure Orbit (P : Law G) (ι : Type) [Fintype ι] [DecidableEq ι]
    (N : ℕ) (A δ : ℝ) where
  /-- The permutation attached to each group element. -/
  act : G → Equiv.Perm ι
  /-- The displacement vector attached to each group element. -/
  b : G → ι → ℝ
  pos : 0 < N
  unit : 1 ∈ P.dom
  inv : ∀ s ∈ P.dom, s⁻¹ ∈ P.dom
  zero : b 1 = 0
  cocycle : ∀ x ∈ P.dom ^ (4 * N), ∀ y ∈ P.dom ^ (4 * N),
    b (x * y) = b x + shift (act x) *ᵥ b y
  short : ∀ s ∈ P.dom, len (b s) ≤ A
  energy : P.avg (fun s => len (b s) ^ 2) = 1
  drift : len (P.meanVec b) ≤ δ

namespace Orbit
variable (O : Orbit P ι N A δ)

/-- The length of the displacement of a group element. -/
def q (x : G) := len (O.b x)
/-- The projection of one displacement onto the normalized direction of another. -/
def test (x z : G) := O.b x ⬝ᵥ direction (O.b z)
/-- The permutation matrix for a group element's action on the coordinates. -/
def U (x : G) := shift (O.act x)

include O

theorem ap : 0 ≤ A := (len_nn _).trans (O.short _ O.unit)
theorem dp : 0 ≤ δ := (len_nn _).trans O.drift

theorem pad {i j : ℕ} {x : G} (hx : x ∈ P.dom ^ i) (le : i ≤ j) :
    x ∈ P.dom ^ j := pow_subset_pow_right O.unit le hx

theorem base {s : G} (hs : s ∈ P.dom) : s ∈ P.dom ^ (4 * N) :=
  in_power O.unit hs (by have := O.pos; omega)

theorem isometry (x : G) (v : ι → ℝ) : len (O.U x *ᵥ v) = len v :=
  moved_len _ _

theorem add {x y : G} (hx : x ∈ P.dom ^ (4 * N)) (hy : y ∈ P.dom ^ (4 * N)) :
    O.b (x * y) = O.b x + O.U x *ᵥ O.b y := O.cocycle _ hx _ hy

theorem diff {x y : G} (hx : x ∈ P.dom ^ (4 * N)) (hy : y ∈ P.dom ^ (4 * N)) :
    O.b (x * y) - O.b x = O.U x *ᵥ O.b y := by rw [O.add hx hy, add_sub_cancel_left]

theorem act_act {x y z : G} (hx : x ∈ P.dom ^ (2 * N)) (hy : y ∈ P.dom ^ (2 * N))
    (hz : z ∈ P.dom ^ (2 * N)) :
    O.U (x * y) *ᵥ O.b z = O.U x *ᵥ (O.U y *ᵥ O.b z) := by
  have a := O.add (x := x * y) (y := z) (mem_power_le O.unit hx hy (by omega))
    (O.pad hz (by omega))
  rw [mul_assoc, O.add (O.pad hx (by omega)) (mem_power_le O.unit hy hz (by omega)),
    O.add (O.pad hx (by omega)) (O.pad hy (by omega)),
    O.add (O.pad hy (by omega)) (O.pad hz (by omega)), mulVec_add, ← add_assoc] at a
  exact (add_left_cancel a).symm

theorem q_inv {x : G} (h : x ∈ P.dom ^ (4 * N)) : O.q x⁻¹ = O.q x := by
  have t := O.diff h (inv_power O.inv h)
  rw [mul_inv_cancel, O.zero, zero_sub] at t
  unfold q
  rw [← O.isometry x (O.b x⁻¹), ← t, len_neg]

theorem q_bound {n : ℕ} (hn : n ≤ 4 * N) {x : G} (hx : x ∈ P.dom ^ n) :
    O.q x ≤ (n : ℝ) * A := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mem_one] at hx
    simp [hx, q, O.zero]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y, hy, s, hs, rfl⟩ := mem_mul.mp hx
    have le : n ≤ 4 * N := by omega
    unfold q
    rw [O.add (O.pad hy le) (O.base hs), Nat.cast_succ, add_mul, one_mul]
    exact (len_add _ _).trans (add_le_add (ih le hy)
      ((O.isometry _ _).le.trans (O.short _ hs)))

theorem reversal {x y : G} (hx : x ∈ P.dom ^ N) (hy : y ∈ P.dom ^ N) :
    O.test x (x * y) + O.test y⁻¹ (y⁻¹ * x⁻¹) = O.q (x * y) := by
  have x4 := O.pad hx (j := 4 * N) (by omega)
  have y4 := O.pad hy (j := 4 * N) (by omega)
  have xy : x * y ∈ P.dom ^ (4 * N) := mem_power_le O.unit hx hy (by omega)
  have angle {a b : G} (ha : a ∈ P.dom ^ (4 * N)) (hb : b ∈ P.dom ^ (4 * N)) :
      2 * (O.b a ⬝ᵥ O.b (a * b)) = O.q (a * b) ^ 2 + O.q a ^ 2 - O.q b ^ 2 := by
    have e := len_sub_sq (O.b (a * b)) (O.b a)
    rw [O.diff ha hb, O.isometry, dotProduct_comm] at e
    unfold q
    linarith
  have t := angle (inv_power O.inv y4) (inv_power O.inv x4)
  have rev : O.q (y⁻¹ * x⁻¹) = O.q (x * y) := by rw [← _root_.mul_inv_rev, O.q_inv xy]
  rw [rev, O.q_inv y4, O.q_inv x4] at t
  unfold test
  rw [dot_dir, dot_dir]
  change _ / O.q (x * y) + _ / O.q (y⁻¹ * x⁻¹) = _
  rw [rev, ← add_div]
  by_cases e : O.q (x * y) = 0
  · rw [e, div_zero]
  rw [div_eq_iff e]
  linarith only [angle x4 y4, t]

theorem mean_shift {x : G} (hx : x ∈ P.dom ^ (4 * N)) :
    len (P.meanVec (fun s => O.b (x * s) - O.b x)) ≤ δ := by
  have e : P.meanVec (fun s => O.b (x * s) - O.b x) = P.meanVec (fun s => O.U x *ᵥ O.b s) := by
    funext i
    exact P.congr fun s hs => congrFun (O.diff hx (O.base hs)) i
  rw [e, P.mean_mulVec, O.isometry]
  exact O.drift

theorem radial (small : 4 * ((2 * N : ℕ) : ℝ) * A * δ ≤ 1) : Radial P (2 * N) A O.q := by
  refine ⟨fun _ => len_nn _, by simp [q, O.zero], fun _ hx => O.q_inv (O.pad hx (by omega)),
    O.short, O.energy,?_,?_⟩
  · intro x hx s hs
    have h := O.pad hx (j := 4 * N) (by omega)
    unfold q
    rw [O.add h (O.base hs), len_add_sq, O.isometry,
      show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring, abs_mul, abs_of_pos (by norm_num :
          (0 : ℝ)<2)]
    have t := dot_le (O.b x) (O.U x *ᵥ O.b s)
    rw [O.isometry] at t
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left t (by norm_num)
  · intro x hx
    have h := O.pad hx (j := 4 * N) (by omega)
    have e : P.avg (fun s => O.q (x * s) ^ 2) =
        O.q x ^ 2 + 1 + 2 * (O.b x ⬝ᵥ (O.U x *ᵥ P.meanVec O.b)) := by
      unfold q
      rw [← Law.mean_mulVec, Law.dot_mean, ← O.energy, ← Law.mul, ← P.const (len (O.b x) ^ 2),
        ← P.add, ← P.add]
      apply P.congr
      intro s hs
      rw [O.add h (O.base hs), len_add_sq, O.isometry]
    rw [e]
    have t := dot_le (O.b x) (O.U x *ᵥ P.meanVec O.b)
    rw [O.isometry] at t
    have a := t.trans (mul_le_mul (O.q_bound (by omega) hx) O.drift (len_nn _)
      (mul_nonneg (by positivity) O.ap))
    obtain ⟨a, b⟩ := abs_le.mp a
    constructor <;> linarith only [a, b, small]

end Orbit
end BGT.Walks
