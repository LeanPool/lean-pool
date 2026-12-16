/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkMoments
public import LeanPool.EffectiveBGT.WalkEntropy

/-! Block concentration and the entropy cost of diffuse increments. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {P : Law G}
variable {N l : ℕ} {a A δ : ℝ} {F : G → G → ℝ} {q : G → ℝ}

namespace Law

omit [DecidableEq G] in
theorem rev_swap (sym : P.Symm) (f : G → G → ℝ) :
    P.avg (fun x => P.avg (f x)) = P.avg (fun x => P.avg fun y => f y⁻¹ x⁻¹) := by
  rw [P.swap P f]
  calc
    _ = P.avg (fun x => P.avg fun y => f y x⁻¹) :=
      (sym fun x => P.avg fun y => f y x).symm
    _ = _ := P.congr fun x _ => (sym fun y => f y x⁻¹).symm

omit [Group G] in
theorem entropy_congr (Q : Law G) (h : ∀ f, P.avg f = Q.avg f) :
    P.entropy = Q.entropy := by simp only [entropy, prob, h]

omit [Group G] [DecidableEq G] in
theorem exp_bound (f : G → ℝ) {θ m v : ℝ} (pos : 0 ≤ θ)
    (small : ∀ x ∈ P.dom, |θ * f x| ≤ 1) (mean : P.avg f ≤ m)
    (second : P.avg (fun x => f x ^ 2) ≤ v) :
    P.avg (fun x => Real.exp (θ * f x)) ≤ Real.exp (θ * m + θ ^ 2 * v) := by
  have b : P.avg (fun x => Real.exp (θ * f x)) ≤
      P.avg (fun x => 1 + θ * f x + θ ^ 2 * f x ^ 2) := by
    apply P.mono
    intro x hx
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (small x hx))).2]
  rw [P.add, P.add, P.const, P.mul, P.mul] at b
  linarith only [b, Real.add_one_le_exp (θ * m + θ ^ 2 * v),
    mul_le_mul_of_nonneg_left mean pos, mul_le_mul_of_nonneg_left second (sq_nonneg θ)]

end Law

/-- The test at z of the displacement x. The reversal identity is the
cosine rule in the application. -/
structure Blocks (P : Law G) (N l : ℕ) (A δ a : ℝ) (q : G → ℝ) (F : G → G → ℝ) : Prop where
  start : ∀ z, F 1 z = 0
  rev : ∀ x ∈ P.dom ^ N, ∀ y ∈ P.dom ^ N,
    F x (x * y) + F y⁻¹ (y⁻¹ * x⁻¹) = q (x * y)
  size : ∀ x ∈ P.dom ^ N, ∀ z ∈ P.dom ^ (2 * N), ∀ y ∈ P.dom ^ l,
    |F (x * y) z - F x z| ≤ (l : ℝ) * A
  mean : ∀ x ∈ P.dom ^ N, ∀ z ∈ P.dom ^ (2 * N),
    (P.walk l).avg (fun y => F (x * y) z - F x z) ≤ (l : ℝ) * δ
  second : ∀ x ∈ P.dom ^ N, ∀ z ∈ P.dom ^ (2 * N),
    (P.walk l).avg (fun y => (F (x * y) z - F x z) ^ 2) ≤ (l : ℝ) * a

namespace Blocks
variable (h : Blocks P N l A δ a q F) (unit : 1 ∈ P.dom)
include h unit

theorem mgf {θ : ℝ} (hp : 0 ≤ θ) (tiny : θ * ((l : ℝ) * A) ≤ 1)
    {z : G} (hz : z ∈ P.dom ^ (2 * N)) (j : ℕ) (hj : j * l ≤ N) :
    (P.walk (j * l)).avg (fun x => Real.exp (θ * F x z)) ≤
      Real.exp ((j * l : ℕ) * (θ * δ + θ ^ 2 * a)) := by
  induction j with
  | zero => simp [h.start]
  | succ j ih =>
    rw [Nat.succ_mul] at hj ⊢
    rw [P.walk_add, Nat.cast_add, add_mul, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le)
    rw [← Law.rmul]
    apply Law.mono
    intro x hx
    rw [P.walk_dom] at hx
    have bx := pow_subset_pow_right unit (show j * l ≤ N by omega) hx
    let f := fun y => F (x * y) z - F x z
    have small : ∀ y ∈ (P.walk l).dom, |θ * f y| ≤ 1 := by
      rw [P.walk_dom]
      intro y hy
      rw [abs_mul, abs_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left (h.size x bx z hz y hy) hp).trans tiny
    have t := Law.exp_bound f hp small (h.mean x bx z hz) (h.second x bx z hz)
    rw [show θ * ((l : ℝ) * δ) + θ ^ 2 * (l * a) = (l : ℝ) * (θ * δ + θ ^ 2 * a) by ring] at t
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t (Real.exp_pos _).le)
    rw [← Law.mul]
    apply Law.mono
    intro y _
    rw [← Real.exp_add, show θ * F x z + θ * f y = θ * F (x * y) z by unfold f; ring]

theorem correlation (sym : P.Symm) (n : ℕ) (hn : n ≤ N) :
    2 * (P.walk n).avg (fun x => (P.walk n).avg fun y => F x (x * y)) =
      (P.walk (n * 2)).avg q := by
  rw [two_mul, Nat.mul_two, P.walk_add]
  conv_lhs =>
    rhs
    rw [Law.rev_swap (P.walk_symm sym n) (fun x y => F x (x * y))]
  rw [← Law.add]
  apply Law.congr
  intro x hx
  rw [← Law.add]
  apply Law.congr
  intro y hy
  rw [P.walk_dom] at hx hy
  exact h.rev x (pow_subset_pow_right unit hn hx) y (pow_subset_pow_right unit hn hy)

/-- If every projection has small second moment at the block scale,
entropy must increase on doubling at much larger times. -/
theorem gain (sym : P.Symm) (rad : Radial P (2 * N) A q)
    {u : ℝ} (up : 0 < u) (small : 512 ^ 2 * u * a ≤ 1)
    {j n : ℕ} (eq : n = j * l) (np : 0 < (n : ℝ)) (hn : n ≤ N)
    (big : A ^ 2 ≤ (n : ℝ)) (tiny : 512 * u * ((l : ℝ) * A) ≤ Real.sqrt n)
    (drift : 512 * Real.sqrt n * δ ≤ 1) :
    u + (P.walk n).entropy < (P.walk (n * 2)).entropy := by
  let r := Real.sqrt (n : ℝ)
  let θ := 512 * u / r
  have rp : 0 < r := Real.sqrt_pos.mpr np
  have tp : 0 < θ := by unfold θ; positivity
  have er : r ^ 2 = (n : ℝ) := Real.sq_sqrt np.le
  have et : θ * r = 512 * u := div_mul_cancel₀ _ rp.ne'
  have mult : θ * ((l : ℝ) * A) ≤ 1 := by
    unfold θ
    rw [div_mul_eq_mul_div, div_le_one rp]
    exact tiny
  let D := P.walk n
  let c := (n : ℝ) * (θ * δ + θ ^ 2 * a)
  have bd : c ≤ 2 * u := by
    have b : c = u * (512 * r * δ) + u * (512 ^ 2 * u * a) := by
      unfold c
      rw [← er]
      linear_combination (r * δ + (r * θ + 512 * u) * a) * et
    rw [b]
    linarith only [mul_le_mul_of_nonneg_left drift up.le,
      mul_le_mul_of_nonneg_left small up.le]
  have test : ∀ z ∈ (D.times D).dom,
      D.avg (fun x => Real.exp (θ * F x z)) ≤ Real.exp c := by
    intro z hz
    change z ∈ (P.walk n).dom * (P.walk n).dom at hz
    rw [P.walk_dom, ← pow_add] at hz
    have zbig := pow_subset_pow_right unit (show n + n ≤ 2 * N by omega) hz
    unfold D c
    rw [eq]
    exact h.mgf unit tp.le mult zbig j (eq ▸ hn)
  have info := D.information (fun x z => θ * F x z) c test
  simp only [Law.mul] at info
  have ent : (D.times D).entropy = (P.walk (n * 2)).entropy := by
    apply Law.entropy_congr
    intro f
    rw [Nat.mul_two, P.walk_add]
    rfl
  rw [ent] at info
  have low : r / 64 ≤ (P.walk (n * 2)).avg q := by
    have nb : (n : ℝ) ≤ ((n * 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt nb) (by norm_num : (0 : ℝ) ≤ 64)).trans
      (rad.first unit _ (by omega) (np.trans_le nb) (big.trans nb))
  rw [← h.correlation unit sym n hn] at low
  change r / 64 ≤ 2 * D.avg (fun x => D.avg fun y => F x (x * y)) at low
  change u + D.entropy < _
  linarith only [info, bd, et, mul_le_mul_of_nonneg_left low tp.le, up]

end Blocks
end BGT.Walks
